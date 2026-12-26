//! Internal, checked fork/join ownership transitions.
//!
//! The modeled pthread binding connects these transitions to checked C calls.
//! A successful creation reserves a verified, terminating worker's task once,
//! havocs only its checked mutable footprint, and withholds its outputs until
//! join. The opaque completion right lives in a persistent, linear registry;
//! an integer or a resource with a convenient name cannot manufacture it.
//!
//! The initial profile supports explicit external-memory ownership and stable views with
//! no escaping borrows, allocation, exceptions, cancellation, or detachment.
//! Join assumes success only for this context's live, unique, terminating child.

use crate::kernel::BindingName;
use crate::kernel::{CompareRelation, MachineIntegerType, StoredConditionTerm, StoredMachineTerm};
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use crate::persistent::PersistentMap;

#[cfg(test)]
use super::Proposition;
use super::borrows::{BorrowBinding, BorrowLedger, StableViewTransferPlan};
use super::functions::suspend_verified_worker;
use super::{
    Address, AddressBase, ExecutionBudget, ExecutionEnvironment, ExecutionResult, ExecutionState,
    MemoryRange, ProgramValue, PureFactContext, ResourceContext, ResourceFact, RuntimeError,
    SymbolicMemory, VerifiedFunctionRule, VerifiedFunctionTerminationRule,
};

pub(super) use super::ThreadHandleId as ThreadHandle;

/// An explicit runtime assumption, scoped by `join` to a live child of this
/// parent with matching termination evidence. It grants no right by itself.
#[derive(Clone, Copy, Debug)]
pub(super) enum JoinRuntimeAssumption {
    ValidJoinSucceeds,
}

/// Constructed only by the shared verified-call engine, before synchronous
/// recovery. The worker's output delta is separate from the caller's frame.
#[derive(Clone, Debug)]
pub(super) struct WorkerCompletion {
    entry_partition: Option<super::functions::ReturnedEntryPartition>,
    plan: StableViewTransferPlan,
    outputs: ResourceContext,
    memory: SymbolicMemory,
    /// The point the worker's post state stood at, which `memory` is the
    /// memory of: the creator continues from it on success.
    point: crate::kernel::ProgramPoint,
    effects: Vec<MemoryRange>,
    facts: crate::kernel::ExecutionFacts,
    mutex_ledger: Option<super::mutexes::MutexLedger>,
    /// The worker post state's mints. Its protected instances in
    /// `mutex_ledger` hold model fields those mints drew, so the creator
    /// that installs the ledger adopts the log with it.
    mint_log: crate::kernel::MintLog,
    creation: Option<WorkerCreation>,
}

/// Creation ledger transport. Create applies the worker's
/// checked contract under its call identity, exactly as a sequential call
/// does before it returns, and gives the parent that ledger back without
/// returning the worker's resources. Join performs the sequential return:
/// the worker's outputs move back to the parent and the call must retain
/// nothing. Join itself authorizes no population transition.
#[derive(Clone, Debug)]
pub(super) struct WorkerCreation {
    pub(super) parent_after_create: super::population_authority::storage_creation::CreationEvents,
    pub(super) worker: super::population_authority::storage_creation::CreationEvents,
    pub(super) definitions: Vec<super::CompositeResourceDefinition>,
    pub(super) deferred: Vec<DeferredMemberExchange>,
}

/// A locked worker's declared member change. Its authority stays in the
/// mutex escrow while the worker is outstanding, and the worker may lock at
/// any time before it finishes, so create records nothing. Join is the first
/// point at which the change is known to have happened; it lends the
/// escrowed authority to the worker's call identity, applies the change, and
/// takes the authority back, exactly as a sequential locked call returns.
/// Until then the parent cannot observe that population's total.
#[derive(Clone, Debug)]
pub(super) struct DeferredMemberExchange {
    pub(super) block: AddressBase,
    pub(super) description: super::ResourceDescription,
    pub(super) produce: bool,
    pub(super) quantity: crate::kernel::StoredMachineTerm,
    pub(super) exclusive: bool,
}

impl WorkerCompletion {
    pub(super) fn checked(
        plan: StableViewTransferPlan,
        outputs: ResourceContext,
        post_state: &ExecutionState,
        effects: Vec<MemoryRange>,
        facts: crate::kernel::ExecutionFacts,
        mutex_ledger: Option<super::mutexes::MutexLedger>,
        creation: Option<WorkerCreation>,
    ) -> Self {
        Self {
            entry_partition: None,
            plan,
            outputs,
            memory: post_state.memory().clone(),
            point: post_state.program_point(),
            effects,
            facts,
            mutex_ledger,
            mint_log: post_state.mint_log().clone(),
            creation,
        }
    }
    pub(super) fn with_entry_partition(
        mut self,
        partition: Option<super::functions::ReturnedEntryPartition>,
    ) -> Self {
        self.entry_partition = partition;
        self
    }
}

#[derive(Clone, Debug)]
struct CompletionRight {
    completion: WorkerCompletion,
}

#[derive(Clone)]
pub(super) struct PendingThreadCreate {
    storage: Arc<PendingThreadCreateStorage>,
}

/// Checked operations on the authority common to both create outcomes.
/// Failure already contains these operations in the visible C state; success
/// applies them to the worker's checked post-create memory in source order.
#[derive(Clone, Debug)]
pub(super) enum PendingThreadMemoryDelta {
    Declare {
        block: AddressBase,
        bytes: u32,
    },
    Store {
        pointer: Address,
        value: ProgramValue,
    },
}

/// Only the authority changed by create is guarded. The visible C state keeps
/// the caller's current locals and memory, including disjoint intervening
/// stores; selecting an outcome never restores a captured parent state.
struct PendingCreateAuthority {
    resources: ResourceContext,
    borrow_ledger: Option<BorrowLedger>,
    thread_ledger: Option<ThreadLedger>,
    mutex_ledger: Option<super::mutexes::MutexLedger>,
    mutex_input_reservations: Option<super::mutexes::MutexInputReservations>,
    opaque_mutex_acquisitions: Option<super::mutexes::OpaqueMutexAcquisitions>,
    named_authorities: Option<Arc<super::named_authority::NamedAuthorities>>,
    creation: Option<super::population_authority::storage_creation::CreationEvents>,
}

impl PendingCreateAuthority {
    fn from_state(state: &ExecutionState) -> Self {
        Self {
            resources: state.resources.clone(),
            borrow_ledger: state.borrow_ledger.clone(),
            thread_ledger: state.thread_ledger.clone(),
            mutex_ledger: state.mutex_ledger.clone(),
            mutex_input_reservations: state.mutex_input_reservations.clone(),
            opaque_mutex_acquisitions: state.opaque_mutex_acquisitions.clone(),
            named_authorities: state.named_authorities.clone(),
            creation: state.population_effects.creation.clone(),
        }
    }

    fn install(&self, state: &mut ExecutionState) {
        state.resources = self.resources.clone();
        state.borrow_ledger = self.borrow_ledger.clone();
        state.thread_ledger = self.thread_ledger.clone();
        state.mutex_ledger = self.mutex_ledger.clone();
        state.mutex_input_reservations = self.mutex_input_reservations.clone();
        state.opaque_mutex_acquisitions = self.opaque_mutex_acquisitions.clone();
        state.named_authorities = self.named_authorities.clone();
        Arc::make_mut(&mut state.population_effects).creation = self.creation.clone();
    }
}

struct PendingThreadCreateStorage {
    identity: u64,
    /// The source call's step result number, shared by its status paths.
    call: Option<u32>,
    status: StoredMachineTerm,
    handle_slot: Address,
    handle_value: super::KernelTerm,
    success_memory: SymbolicMemory,
    /// Where the success memory was made: the point a created thread's
    /// outcome continues from when the status is decided to be success.
    success_point: crate::kernel::ProgramPoint,
    success: PendingCreateAuthority,
    failure: PendingCreateAuthority,
    deltas: PersistentMap<u64, PendingThreadMemoryDelta>,
    next_delta: u64,
}

impl PendingThreadCreate {
    fn fresh_identity() -> u64 {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    }

    pub(super) fn protects_local(&self, state: &ExecutionState, name: &BindingName) -> bool {
        state
            .locals
            .slots
            .get(&self.storage.handle_slot)
            .is_some_and(|output| output == name)
    }

    pub(super) fn has_local_handle_slot(&self, state: &ExecutionState) -> bool {
        state.locals.slots.contains_key(&self.storage.handle_slot)
    }

    pub(super) fn new(
        status: impl Into<StoredMachineTerm>,
        handle_slot: Address,
        handle_value: super::KernelTerm,
        success: &ExecutionState,
        failure: &ExecutionState,
        call: Option<u32>,
    ) -> Self {
        debug_assert!(success.pending_thread_create.is_none());
        debug_assert!(failure.pending_thread_create.is_none());
        Self {
            storage: Arc::new(PendingThreadCreateStorage {
                identity: Self::fresh_identity(),
                call,
                status: status.into(),
                handle_slot,
                handle_value,
                success_memory: success.memory().clone(),
                success_point: success.program_point(),
                success: PendingCreateAuthority::from_state(success),
                failure: PendingCreateAuthority::from_state(failure),
                deltas: PersistentMap::default(),
                next_delta: 0,
            }),
        }
    }

    pub(super) fn with_delta(&self, delta: PendingThreadMemoryDelta) -> Self {
        let storage = &self.storage;
        Self {
            storage: Arc::new(PendingThreadCreateStorage {
                identity: Self::fresh_identity(),
                call: storage.call,
                status: storage.status.clone(),
                handle_slot: storage.handle_slot.clone(),
                handle_value: storage.handle_value.clone(),
                success_memory: storage.success_memory.clone(),
                success_point: storage.success_point.clone(),
                success: PendingCreateAuthority {
                    resources: storage.success.resources.clone(),
                    borrow_ledger: storage.success.borrow_ledger.clone(),
                    thread_ledger: storage.success.thread_ledger.clone(),
                    mutex_ledger: storage.success.mutex_ledger.clone(),
                    mutex_input_reservations: storage.success.mutex_input_reservations.clone(),
                    opaque_mutex_acquisitions: storage.success.opaque_mutex_acquisitions.clone(),
                    named_authorities: storage.success.named_authorities.clone(),
                    creation: storage.success.creation.clone(),
                },
                failure: PendingCreateAuthority {
                    resources: storage.failure.resources.clone(),
                    borrow_ledger: storage.failure.borrow_ledger.clone(),
                    thread_ledger: storage.failure.thread_ledger.clone(),
                    mutex_ledger: storage.failure.mutex_ledger.clone(),
                    mutex_input_reservations: storage.failure.mutex_input_reservations.clone(),
                    opaque_mutex_acquisitions: storage.failure.opaque_mutex_acquisitions.clone(),
                    named_authorities: storage.failure.named_authorities.clone(),
                    creation: storage.failure.creation.clone(),
                },
                deltas: storage.deltas.with_inserted(storage.next_delta, delta),
                next_delta: storage.next_delta + 1,
            }),
        }
    }

    pub(super) fn map_terms(
        &self,
        status: impl FnOnce(&StoredMachineTerm) -> StoredMachineTerm,
        resources: impl Fn(&ResourceContext) -> ResourceContext,
        pointer: impl Fn(&Address) -> Address,
        value: impl Fn(&ProgramValue) -> ProgramValue,
        memory: impl Fn(&SymbolicMemory) -> SymbolicMemory,
    ) -> Self {
        let storage = &self.storage;
        let success_memory = memory(&storage.success_memory);
        let map_authority = |authority: &PendingCreateAuthority| PendingCreateAuthority {
            resources: resources(&authority.resources),
            borrow_ledger: authority.borrow_ledger.clone(),
            thread_ledger: authority.thread_ledger.clone(),
            mutex_ledger: authority.mutex_ledger.clone(),
            mutex_input_reservations: authority.mutex_input_reservations.clone(),
            opaque_mutex_acquisitions: authority.opaque_mutex_acquisitions.clone(),
            named_authorities: authority.named_authorities.clone(),
            creation: authority.creation.clone(),
        };
        let mut deltas = PersistentMap::default();
        for (index, delta) in &storage.deltas {
            let mapped = match delta {
                PendingThreadMemoryDelta::Declare { block, bytes } => {
                    PendingThreadMemoryDelta::Declare {
                        block: block.clone(),
                        bytes: *bytes,
                    }
                }
                PendingThreadMemoryDelta::Store {
                    pointer: address,
                    value: stored,
                } => PendingThreadMemoryDelta::Store {
                    pointer: pointer(address),
                    value: value(stored),
                },
            };
            deltas = deltas.with_inserted(*index, mapped);
        }
        Self {
            storage: Arc::new(PendingThreadCreateStorage {
                identity: Self::fresh_identity(),
                call: storage.call,
                status: status(&storage.status),
                handle_slot: pointer(&storage.handle_slot),
                handle_value: storage.handle_value.clone(),
                success_memory: success_memory.clone(),
                success_point: storage
                    .success_point
                    .with_renamed_memory(crate::kernel::intern_memory(success_memory)),
                success: map_authority(&storage.success),
                failure: map_authority(&storage.failure),
                deltas,
                next_delta: storage.next_delta,
            }),
        }
    }

    pub(super) fn resolve(
        &self,
        visible: &ExecutionState,
        assumptions: &PureFactContext,
    ) -> Option<ExecutionState> {
        let format = MachineIntegerType::Int32;
        let zero = super::KernelTerm::machine_word(format, 0);
        let condition = StoredConditionTerm::written_machine_comparison(
            format,
            CompareRelation::Equal,
            [
                self.storage.status.operand_view(),
                super::MachineOperandView::Shared(&zero),
            ],
        );
        let success = assumptions.decide_boolean_operand(condition.producer_view())?;
        let mut selected = visible.clone();
        selected.pending_thread_create = None;
        // Both recorded authorities stand at the create. A local declared
        // since then owns its storage under either outcome.
        let declared = self.storage.deltas.iter().filter_map(|(_, delta)| {
            crate::instrumentation::record_deterministic_work(1);
            match delta {
                PendingThreadMemoryDelta::Declare { block, bytes }
                    if visible.memory().has_block(block) =>
                {
                    Some(ResourceFact::own_memory(MemoryRange::object(
                        Address::new(block.clone(), super::AddressOffset::constant(0)),
                        crate::kernel::LayoutSize::Bytes(*bytes),
                    )))
                }
                _ => None,
            }
        });
        if success {
            self.storage.success.install(&mut selected);
            selected.resources = selected.resources.unchecked_with_facts(declared);
            let mut memory = self.storage.success_memory.clone();
            for (_, delta) in &self.storage.deltas {
                crate::instrumentation::record_deterministic_work(1);
                memory = match delta {
                    PendingThreadMemoryDelta::Declare { block, bytes } => {
                        memory.with_block(block.clone(), *bytes)
                    }
                    PendingThreadMemoryDelta::Store { pointer, value } => memory
                        .store_invalidating_with_context(
                            pointer.clone(),
                            value.clone(),
                            assumptions,
                        ),
                };
            }
            // The success memory is the create's other outcome: continue from
            // the point it was made at, through the steps replayed since.
            // The visible path made every mint this one holds, the worker's
            // among them; a bare point state carries none, so keep its log.
            let mints = selected.mint_log().clone();
            selected.set_memory_continuing(
                &ExecutionState::at_point(&self.storage.success_point),
                memory,
            );
            selected.carry_mint_log(&mints);
            // The visible path's locals have not been through the worker's
            // writes, which the success memory holds.
            if let Some(ledger) = &self.storage.success.thread_ledger {
                let handle = super::MachineOperandView::Shared(&self.storage.handle_value)
                    .thread_handle()?;
                let kept = selected.resources().clone();
                super::functions::refresh_locals_after_forgetting(
                    &mut selected,
                    &ledger.right(handle)?.completion.effects,
                    &kept,
                    assumptions,
                );
            }
            super::pthread::refresh_local_holding_handle(
                &mut selected,
                &self.storage.handle_slot,
                assumptions,
            );
            if let Some(name) = selected
                .locals
                .slots
                .get(&self.storage.handle_slot)
                .cloned()
            {
                let binding = selected.locals.binding(&name).cloned();
                if let Some(
                    super::LocalBinding::Object {
                        program_type,
                        volatile,
                        pointee_volatile,
                        constant,
                        pointee_constant,
                        ..
                    }
                    | super::LocalBinding::UninitializedObject {
                        program_type,
                        volatile,
                        pointee_volatile,
                        constant,
                        pointee_constant,
                        ..
                    },
                ) = binding
                {
                    selected.locals.set_retained_typed_with_all_qualifiers(
                        name,
                        super::ExecutionValue::Shared(self.storage.handle_value.clone()),
                        program_type,
                        volatile,
                        pointee_volatile,
                        constant,
                        pointee_constant,
                    );
                }
            }
        } else {
            self.storage.failure.install(&mut selected);
            selected.resources = selected.resources.unchecked_with_facts(declared);
        }
        Some(selected)
    }
}

impl ExecutionState {
    pub fn pending_pthread_create_call(&self) -> Option<u32> {
        self.pending_thread_create.as_ref()?.storage.call
    }

    /// The successful branch can name the worker's exact observation view
    /// with the caller's locals and the create's checked parent partition.
    /// The worker's completion facts and outputs remain behind its join right.
    pub fn resolved_pthread_create_effect(&self, resolved: &Self, entry: &Self) -> Option<Self> {
        if resolved.pending_thread_create.is_some() {
            return None;
        }
        let pending = &self.pending_thread_create.as_ref()?.storage;
        let handle = super::MachineOperandView::Shared(&pending.handle_value).thread_handle()?;
        let completion = &resolved.thread_ledger.as_ref()?.right(handle)?.completion;
        let mut effect = entry.clone();
        pending.success.install(&mut effect);
        effect.keep_memory_of(&Self::at_point(&completion.point));
        Some(effect)
    }
}

impl std::fmt::Debug for PendingThreadCreate {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("PendingThreadCreate")
            .field("identity", &self.storage.identity)
            .field("status", &self.storage.status)
            .field("intervening_steps", &self.storage.next_delta)
            .finish()
    }
}

impl PartialEq for PendingThreadCreate {
    fn eq(&self, other: &Self) -> bool {
        self.storage.identity == other.storage.identity
    }
}
impl Eq for PendingThreadCreate {}
impl Hash for PendingThreadCreate {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.storage.identity.hash(state);
    }
}
impl PartialOrd for PendingThreadCreate {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for PendingThreadCreate {
    fn cmp(&self, other: &Self) -> Ordering {
        self.storage.identity.cmp(&other.storage.identity)
    }
}

/// Path-local completion authority stored with ordinary C execution state.
/// Clones share the root; an insertion or removal touches only one map path.
/// Like the borrow ledger, equality uses a fresh state identity so ordinary
/// state comparisons never walk unrelated live children.
#[derive(Clone)]
pub(super) struct ThreadLedger {
    storage: Arc<ThreadLedgerStorage>,
}

/// Issued only after the ledger's current-parent receipt and the worker's
/// constructed return evidence establish this particular framed output.
pub(in crate::kernel) struct FramedWorkerOutputs(());

#[derive(Clone)]
struct ParentOwnershipPartition {
    revision: Arc<()>,
    registry: Arc<()>,
}
impl ParentOwnershipPartition {
    fn of(resources: &ResourceContext) -> Self {
        let (revision, registry) = resources.ownership_frame_revision();
        Self { revision, registry }
    }
    fn matches(&self, resources: &ResourceContext) -> bool {
        let (revision, registry) = resources.ownership_frame_revision();
        Arc::ptr_eq(&self.revision, &revision) && Arc::ptr_eq(&self.registry, &registry)
    }
}

#[derive(Clone)]
struct ThreadLedgerStorage {
    state: u64,
    rights: PersistentMap<ThreadHandle, Arc<CompletionRight>>,
    borrow_trace: Option<ThreadBorrowTrace>,
    local_views: PersistentMap<ResourceFact, BorrowBinding>,
    mutex_workers: PersistentMap<Address, usize>,
    parent_partition: Option<ParentOwnershipPartition>,
}

/// The checked borrow root before the first outstanding create and the root
/// reached by subsequent checked creates and joins on this path. This is
/// retained beside the linear rights, so contract certification can check a
/// view-bearing parent after every child has joined without reconstructing
/// unrelated ledger history.
#[derive(Clone)]
struct ThreadBorrowTrace {
    origin: BorrowLedger,
    current: BorrowLedger,
    participant: super::borrows::BorrowParticipantId,
}

impl ThreadLedger {
    fn fresh_state() -> u64 {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    }

    pub(super) fn new() -> Self {
        Self {
            storage: Arc::new(ThreadLedgerStorage {
                state: Self::fresh_state(),
                rights: PersistentMap::default(),
                borrow_trace: None,
                local_views: PersistentMap::default(),
                mutex_workers: PersistentMap::default(),
                parent_partition: None,
            }),
        }
    }

    fn preserves_parent_partition(&self, resources: &ResourceContext) -> bool {
        self.storage
            .parent_partition
            .as_ref()
            .is_some_and(|partition| partition.matches(resources))
    }
    fn with_parent_partition(mut self, resources: &ResourceContext, established: bool) -> Self {
        let storage = Arc::make_mut(&mut self.storage);
        storage.state = Self::fresh_state();
        storage.parent_partition = established.then(|| ParentOwnershipPartition::of(resources));
        self
    }

    fn right(&self, handle: ThreadHandle) -> Option<&Arc<CompletionRight>> {
        self.storage.rights.get(&handle)
    }

    /// Whether an outstanding worker returns this exact authority at join.
    /// Used only to explain a refused observation; work is linear in the
    /// live workers of this path.
    pub(super) fn lends_population_authority(
        &self,
        description: &super::ResourceDescription,
    ) -> bool {
        self.storage.rights.iter().any(|(_, right)| {
            crate::instrumentation::record_deterministic_work(1);
            right.completion.creation.is_some()
                && right.completion.outputs.facts().iter().any(|fact| {
                    matches!(
                        fact,
                        ResourceFact::Own(super::Resource::PopulationAuthority(lent), _)
                            if lent == description
                    )
                })
        })
    }

    /// Whether an outstanding locked worker will change this population at
    /// its join. Work is linear in the live workers of this path.
    pub(super) fn defers_population_change(
        &self,
        description: &super::ResourceDescription,
    ) -> bool {
        self.storage.rights.iter().any(|(_, right)| {
            crate::instrumentation::record_deterministic_work(1);
            right.completion.creation.as_ref().is_some_and(|creation| {
                creation.deferred.iter().any(|deferred| {
                    deferred.description.family() == description.family()
                        && deferred.description.arguments() == description.arguments()
                })
            })
        })
    }

    pub(super) fn has_mutex_workers(&self, mutex: &Address) -> bool {
        self.storage.mutex_workers.contains_key(mutex)
    }

    pub(super) fn has_live_rights(&self) -> bool {
        !self.storage.rights.is_empty()
    }

    /// Whether two path states hold the same live completion rights. Creating
    /// and joining a worker between them leaves the rights equal although
    /// the ledgers differ. Work is the rights the two do not share.
    pub(super) fn same_live_rights(left: Option<&Self>, right: Option<&Self>) -> bool {
        match (left, right) {
            (Some(left), Some(right)) => left
                .storage
                .rights
                .changed_entries(&right.storage.rights)
                .next()
                .is_none(),
            (Some(only), None) | (None, Some(only)) => !only.has_live_rights(),
            (None, None) => true,
        }
    }

    pub(super) fn local_view_binding(&self, fact: &ResourceFact) -> Option<&BorrowBinding> {
        self.storage.local_views.get(fact)
    }

    #[cfg(test)]
    pub(super) fn witnesses_borrow_recovery(
        &self,
        origin: &BorrowLedger,
        current: &BorrowLedger,
        participant: super::borrows::BorrowParticipantId,
    ) -> bool {
        self.storage.rights.is_empty()
            && self.storage.local_views.is_empty()
            && self.storage.mutex_workers.is_empty()
            && self.storage.borrow_trace.as_ref().is_some_and(|trace| {
                trace.origin == *origin
                    && trace.current == *current
                    && trace.participant == participant
            })
    }

    fn advanced_borrow_trace(
        &self,
        before: &BorrowLedger,
        after: &BorrowLedger,
        participant: super::borrows::BorrowParticipantId,
    ) -> Option<ThreadBorrowTrace> {
        match self.storage.borrow_trace.as_ref() {
            Some(trace) if trace.current == *before && trace.participant == participant => {
                Some(ThreadBorrowTrace {
                    origin: trace.origin.clone(),
                    current: after.clone(),
                    participant,
                })
            }
            _ if self.storage.rights.is_empty() => Some(ThreadBorrowTrace {
                origin: before.clone(),
                current: after.clone(),
                participant,
            }),
            _ => None,
        }
    }

    fn with_right(
        &self,
        handle: ThreadHandle,
        right: CompletionRight,
        before: &BorrowLedger,
        after: &BorrowLedger,
        participant: super::borrows::BorrowParticipantId,
    ) -> Self {
        let mut local_views = self.storage.local_views.clone();
        let mut mutex_workers = self.storage.mutex_workers.clone();
        for usage in &right.completion.plan.mutex_uses {
            let fact = usage.required_resource();
            let super::Resource::MutexUse(identity) = fact.resource() else {
                unreachable!()
            };
            let count = mutex_workers.get(&identity.mutex).copied().unwrap_or(0);
            mutex_workers = mutex_workers.with_inserted(identity.mutex.clone(), count + 1);
        }
        for (fact, binding) in right.completion.plan.suspended_local_parents() {
            local_views = local_views.with_inserted(fact.clone(), binding.clone());
        }
        Self {
            storage: Arc::new(ThreadLedgerStorage {
                state: Self::fresh_state(),
                rights: self.storage.rights.with_inserted(handle, Arc::new(right)),
                borrow_trace: self.advanced_borrow_trace(before, after, participant),
                local_views,
                mutex_workers,
                parent_partition: self.storage.parent_partition.clone(),
            }),
        }
    }

    fn without_right(
        &self,
        handle: ThreadHandle,
        before: &BorrowLedger,
        after: &BorrowLedger,
        participant: super::borrows::BorrowParticipantId,
        local_updates: &BTreeMap<ResourceFact, Option<BorrowBinding>>,
    ) -> Self {
        let mut local_views = self.storage.local_views.clone();
        let mut mutex_workers = self.storage.mutex_workers.clone();
        if let Some(right) = self.right(handle) {
            for usage in &right.completion.plan.mutex_uses {
                let fact = usage.required_resource();
                let super::Resource::MutexUse(identity) = fact.resource() else {
                    unreachable!()
                };
                let count = *mutex_workers
                    .get(&identity.mutex)
                    .expect("registered mutex worker");
                mutex_workers = if count == 1 {
                    mutex_workers.without_key(&identity.mutex)
                } else {
                    mutex_workers.with_inserted(identity.mutex.clone(), count - 1)
                };
            }
        }
        for (fact, binding) in local_updates {
            local_views = match binding {
                Some(binding) => local_views.with_inserted(fact.clone(), binding.clone()),
                None => local_views.without_key(fact),
            };
        }
        Self {
            storage: Arc::new(ThreadLedgerStorage {
                state: Self::fresh_state(),
                rights: self.storage.rights.without_key(&handle),
                borrow_trace: self.advanced_borrow_trace(before, after, participant),
                local_views,
                mutex_workers,
                parent_partition: self.storage.parent_partition.clone(),
            }),
        }
    }
}

impl ThreadHandle {
    pub(super) fn machine_root(self) -> super::KernelTerm {
        super::KernelTerm::thread_handle(self)
    }

    pub(super) fn resolve_value(
        value: &super::ExecutionValue,
        assumptions: &PureFactContext,
    ) -> Option<Self> {
        if let Some((crate::kernel::MachineIntegerType::UInt64, operand)) = value.machine()
            && let Some(id) = crate::kernel::MachineOperandView::Shared(operand).thread_handle()
        {
            return Some(id);
        }
        // The graph selects exact reads before looking up an alias. Keep that
        // preparation at the lookup boundary for an indirectly forwarded word.
        Self::resolve_program_value(&value.native(), assumptions)
    }

    pub(super) fn resolve_program_value(
        value: &ProgramValue,
        assumptions: &PureFactContext,
    ) -> Option<Self> {
        let (crate::kernel::MachineIntegerType::UInt64, word) =
            value.numeric_value().written_integer_operand()?
        else {
            return None;
        };
        word.thread_handle()
            .or_else(|| assumptions.equality_graph.thread_handle_for_word(word))
    }

    #[cfg(test)]
    pub(super) fn from_program_value(value: &ProgramValue) -> Option<Self> {
        let (crate::kernel::MachineIntegerType::UInt64, word) =
            value.numeric_value().written_integer_operand()?
        else {
            return None;
        };
        word.thread_handle()
    }
}

#[cfg(test)]
mod handle_tests {
    use super::*;
    use crate::kernel::test_terms as t;

    #[test]
    fn handle_is_a_shared_opaque_word_without_numeric_or_join_authority() {
        use super::super::{
            KernelTermExport, KernelTermImport, KernelTermNode, MachineIntegerType,
        };
        let _session = super::super::VerificationSession::enter();
        let id = ThreadHandle(42);
        let shared = id.machine_root();
        let exports = KernelTermExport::machine_export_count();
        let observed = super::super::SharedMachineIntegerTerm::from_shared(
            MachineIntegerType::UInt64,
            shared.clone(),
        )
        .unwrap();
        assert!(
            matches!(observed.operand_view(), super::super::MachineOperandView::Shared(root) if root == &shared)
        );
        assert_eq!(observed.operand_view().thread_handle(), Some(id));
        assert!(matches!(shared.node(), KernelTermNode::ThreadHandle(actual) if *actual == id));
        assert!(shared.children().is_empty());
        assert!(!shared.has_cached_machine_leaf());
        assert!(shared.machine_constant_reading().is_none());
        assert!(observed.operand_view().written_literal().is_none());
        let stored = super::super::StoredProgramValue::from(super::super::ExecutionValue::from(
            shared.clone(),
        ));
        assert!(!stored.retained().has_written_machine_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!shared.has_cached_native_argument());
        assert!(
            super::super::shared_machine_syntax_variables(&shared, || true)
                .unwrap()
                .is_empty()
        );
        assert!(shared.is_shared_machine_operand());
        let argument = stored.pure_call_argument();
        let super::super::PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(
            held,
        )) = &argument
        else {
            panic!("typed thread handle");
        };
        assert_eq!(held, &observed);
        assert_eq!(KernelTermImport::default().argument(&argument), shared);
        assert!(!held.has_boxed_operand());
        assert!(!stored.retained().has_written_machine_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        // Only the explicit program output should fill the owner's cache.
        let output = stored.old_form();
        let ProgramValue::UInt64(word) = output else {
            panic!("uint64 handle")
        };
        assert!(
            super::super::MachineOperandView::Shared(word.operand_root()).thread_handle()
                == Some(id)
        );
        assert!(stored.retained().has_written_machine_output());
        assert!(held.has_boxed_operand());
        assert!(!shared.has_cached_native_argument());
        let warm = stored.pure_call_argument();
        assert_eq!(warm.machine_input(), Some(held));
        assert_eq!(KernelTermImport::default().argument(&warm), shared);
        assert!(std::ptr::eq(output, stored.old_form()));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        for number in [0, 42, 43] {
            let equality = t::conditions::uint64_equal(shared.clone(), t::uint64_literal(number));
            assert_eq!(
                PureFactContext::new().decide_boolean_operand(equality.producer_view()),
                None
            );
            let stated = PureFactContext::new()
                .assume_proposition(Proposition::condition_is(equality.clone(), true));
            assert_eq!(
                stated.decide_boolean_operand(equality.producer_view()),
                Some(true)
            );
            assert_eq!(
                ThreadHandle::from_program_value(&ProgramValue::UInt64(
                    crate::kernel::RetainedUInt64::literal(number)
                )),
                None
            );
        }
        let old_encoding = t::uint64_value(t::word_call(
            MachineIntegerType::UInt64,
            format!("\0click.pthread.handle:{}", id.0),
            vec![],
        ));
        assert_eq!(ThreadHandle::from_program_value(&old_encoding), None);
    }

    #[test]
    fn forwarded_handle_resolution_uses_equality_and_preserves_forks() {
        use super::super::Variable;
        let _session = super::super::VerificationSession::enter();
        let alias = t::uint64_var(Variable(1008891));
        let value = t::uint64_value(alias.clone());
        let equality = |handle| {
            Proposition::condition_is(
                t::conditions::uint64_equal(
                    alias.clone(),
                    crate::kernel::KernelTerm::thread_handle(handle),
                ),
                true,
            )
        };
        let empty = PureFactContext::new();
        assert_eq!(ThreadHandle::resolve_program_value(&value, &empty), None);
        let first = empty
            .clone()
            .assume_proposition(equality(ThreadHandle(1008892)));
        assert_eq!(
            ThreadHandle::resolve_program_value(&value, &first),
            Some(ThreadHandle(1008892))
        );
        assert_eq!(ThreadHandle::resolve_program_value(&value, &empty), None);
        let sibling = empty
            .clone()
            .assume_proposition(equality(ThreadHandle(1008893)));
        assert_eq!(
            ThreadHandle::resolve_program_value(&value, &sibling),
            Some(ThreadHandle(1008893))
        );
        assert_eq!(
            ThreadHandle::resolve_program_value(&value, &first),
            Some(ThreadHandle(1008892))
        );
        let ambiguous = first
            .clone()
            .assume_proposition(equality(ThreadHandle(1008893)));
        assert_eq!(
            ThreadHandle::resolve_program_value(&value, &ambiguous),
            None
        );
    }

    #[test]
    fn handle_identity_survives_symbolic_variable_substitution() {
        let handle = ThreadHandle(42);
        let value = crate::kernel::ExecutionValue::Shared(handle.machine_root()).into_native();
        let substituted = super::super::reasoning::substitute_bitvector_variable_in_program_value(
            &value,
            super::super::Variable(42),
            &crate::kernel::test_terms::int32_var(super::super::Variable(43)),
        );
        assert_eq!(substituted, value);
        assert_eq!(ThreadHandle::from_program_value(&substituted), Some(handle));
        assert_ne!(
            substituted,
            crate::kernel::ExecutionValue::Shared(ThreadHandle(43).machine_root()).into_native()
        );
    }
}

impl std::fmt::Debug for ThreadLedger {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("ThreadLedger")
            .field("state", &self.storage.state)
            .field("live_rights", &self.storage.rights.len())
            .finish()
    }
}

impl PartialEq for ThreadLedger {
    fn eq(&self, other: &Self) -> bool {
        self.storage.state == other.storage.state
    }
}

impl Eq for ThreadLedger {}

impl Hash for ThreadLedger {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.storage.state.hash(state);
    }
}

impl PartialOrd for ThreadLedger {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ThreadLedger {
    fn cmp(&self, other: &Self) -> Ordering {
        self.storage.state.cmp(&other.storage.state)
    }
}

/// A checked task application before the runtime chooses whether creation
/// succeeded. Both outcomes are available only after the worker contract and
/// exact termination evidence have been validated against this parent.
pub(super) struct PreparedThreadCreate<'a> {
    parent: &'a ThreadContext,
    completion: WorkerCompletion,
    obligations: Vec<super::ProofObligation>,
    retained_names: Option<Arc<super::named_authority::NamedAuthorities>>,
}

impl PreparedThreadCreate<'_> {
    pub(super) fn take_obligations(&mut self) -> Vec<super::ProofObligation> {
        std::mem::take(&mut self.obligations)
    }

    pub(super) fn failure(&self) -> ThreadContext {
        self.parent.clone()
    }

    pub(super) fn success(self) -> (ThreadContext, ThreadHandle) {
        assert!(
            self.obligations.is_empty(),
            "thread create obligations must be returned to its caller"
        );
        static NEXT_HANDLE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
        let handle = ThreadHandle(NEXT_HANDLE.fetch_add(1, std::sync::atomic::Ordering::Relaxed));
        let mut next = self.parent.clone();
        next.parent = next
            .parent
            .with_resource_context(
                self.completion
                    .plan
                    .caller_resources_after_requirements
                    .clone(),
            )
            .with_borrow_ledger(Some(self.completion.plan.ledger.clone()))
            .with_borrow_bindings(
                self.completion
                    .plan
                    .caller_view_bindings_after_requirements()
                    .clone(),
            )
            // The worker's memory came from its post state: continue that
            // state's path rather than jump to its memory.
            .with_memory_continuing(
                &ExecutionState::at_point(&self.completion.point),
                self.completion.memory.clone(),
            );
        // The worker's steps are its own path's, spelled in its terms; what
        // it wrote of this thread's memory is recorded here, in this
        // thread's terms, for every region through the create.
        let parent_memory = crate::kernel::intern_memory(self.parent.parent.memory().clone());
        next.parent
            .record_point_writes(crate::kernel::program_point::PointWrites::unconditional(
                Arc::new(crate::kernel::RecordedWrites {
                    ranges: self
                        .completion
                        .effects
                        .iter()
                        .map(|range| (range.clone(), parent_memory.clone()))
                        .collect(),
                    ..Default::default()
                }),
            ));
        if let Some(creation) = &self.completion.creation {
            Arc::make_mut(&mut next.parent.population_effects).creation =
                Some(creation.parent_after_create.clone());
        }
        next.parent.mutex_ledger = self.completion.mutex_ledger.clone();
        next.parent.carry_mint_log(&self.completion.mint_log);
        next.parent.named_authorities = self.retained_names;
        let before_borrows = self.parent.parent.borrow_ledger().expect("parent ledger");
        let after_borrows = next.parent.borrow_ledger().expect("spawn ledger").clone();
        let participant = next
            .parent
            .borrow_participant()
            .expect("parent participant");
        let ledger = next.parent.thread_ledger.as_ref().expect("thread ledger");
        let preserved_partition = ledger.storage.rights.is_empty()
            || ledger.preserves_parent_partition(self.parent.parent.resources());
        next.parent.thread_ledger = Some(
            ledger
                .with_right(
                    handle,
                    CompletionRight {
                        completion: self.completion,
                    },
                    before_borrows,
                    &after_borrows,
                    participant,
                )
                .with_parent_partition(next.parent.resources(), preserved_partition),
        );
        (next, handle)
    }
}

#[cfg(test)]
fn test_entry_evidence(assumptions: &PureFactContext, proposition: &Proposition) -> bool {
    use super::Resource;

    // The unit-test driver has no Surface proof script. Apply the
    // separation-conjunction law to its explicit borrow footprint and use
    // ordinary atomic checks for the leaves.
    fn separates(assumptions: &PureFactContext, left: &Resource, right: &Resource) -> bool {
        match right {
            Resource::Star(parts) => {
                separates(assumptions, left, &parts.0) && separates(assumptions, left, &parts.1)
            }
            _ => assumptions.proves_resource_separate(left, right),
        }
    }

    assumptions.proves_atomic_without_search(proposition)
        || matches!(
            proposition,
            Proposition::ResourceSeparate { left, right } if separates(assumptions, left, right)
        )
}

/// One parent path. Clones share immutable roots, just like ordinary C state;
/// a successful join consumes its entry in the successor path's registry.
#[derive(Clone)]
pub(super) struct ThreadContext {
    parent: ExecutionState,
}

impl ThreadContext {
    pub(super) fn new(mut parent: ExecutionState) -> Result<Self, RuntimeError> {
        if parent
            .mutex_ledger
            .as_ref()
            .is_some_and(super::mutexes::MutexLedger::has_locked_guard)
        {
            return Err(RuntimeError::UnsupportedConcurrentMutex);
        }
        match (parent.borrow_ledger(), parent.borrow_participant()) {
            (None, None) => {
                let ledger = BorrowLedger::new();
                let participant = ledger.fresh_participant().map_err(|_| {
                    RuntimeError::FunctionContract("invalid parent participant".to_string())
                })?;
                parent = parent
                    .with_borrow_ledger(Some(ledger))
                    .with_borrow_participant(Some(participant));
            }
            (Some(ledger), Some(participant)) if ledger.contains_participant(participant) => {}
            _ => {
                return Err(RuntimeError::FunctionContract(
                    "inconsistent parent borrow context".to_string(),
                ));
            }
        }
        if parent.thread_ledger.is_none() {
            parent.thread_ledger = Some(ThreadLedger::new());
        }
        Ok(Self { parent })
    }

    pub(super) fn parent(&self) -> &ExecutionState {
        &self.parent
    }

    pub(super) fn prepare_create<'a>(
        &'a self,
        worker: &VerifiedFunctionRule,
        termination: Option<&VerifiedFunctionTerminationRule>,
        argument: ProgramValue,
        assumptions: &PureFactContext,
        environment: &ExecutionEnvironment,
        budget: &mut ExecutionBudget,
    ) -> ExecutionResult<Result<PreparedThreadCreate<'a>, super::RuntimeError>> {
        if termination.is_none_or(|termination| termination.function != worker.function) {
            return Ok(Err(super::RuntimeError::FunctionContract(
                "spawn requires termination evidence for the exact worker".into(),
            )));
        }
        let (completion, obligations) = match suspend_verified_worker(
            &self.parent,
            worker,
            argument,
            assumptions,
            environment,
            budget,
        )? {
            Ok(completion) => completion,
            Err(error) => return Ok(Err(error)),
        };
        if completion.plan.caller_participant()
            != self
                .parent
                .borrow_participant()
                .expect("parent participant")
        {
            return Ok(Err(super::RuntimeError::FunctionContract(
                "worker partition belongs to a different parent".into(),
            )));
        }
        if !self.parent.keeps_open_members(
            self.parent.resources(),
            &completion.plan.caller_resources_after_requirements,
            assumptions,
        ) {
            return Ok(Err(super::RuntimeError::FunctionContract(
                super::population_access::OPEN_MEMBER_REFUSAL.into(),
            )));
        }
        if completion
            .plan
            .recheck_entry(self.parent.borrow_ledger().expect("parent ledger"))
            .is_err()
        {
            return Ok(Err(super::RuntimeError::FunctionContract(
                "invalid worker entry evidence".into(),
            )));
        }
        let retained_names = if let Some(named) = &self.parent.named_authorities {
            let target = self
                .parent
                .clone()
                .with_resource_context(completion.plan.caller_resources_after_requirements.clone());
            let updates: Vec<_> = completion
                .plan
                .mutex_uses
                .iter()
                .filter_map(|usage| usage.retained_authority_update(self.parent.resources()))
                .collect();
            match named.apply_checked_mutex_updates(&updates, &target) {
                Ok(names) => Some(Arc::new(names)),
                Err(_) => {
                    return Ok(Err(super::RuntimeError::FunctionContract(
                        "retained mutex authority cannot transport its proof name".into(),
                    )));
                }
            }
        } else {
            None
        };
        Ok(Ok(PreparedThreadCreate {
            parent: self,
            completion,
            obligations,
            retained_names,
        }))
    }

    #[cfg(test)]
    pub(super) fn spawn(
        &self,
        worker: &VerifiedFunctionRule,
        termination: Option<&VerifiedFunctionTerminationRule>,
        argument: ProgramValue,
        assumptions: &PureFactContext,
        environment: &ExecutionEnvironment,
        budget: &mut ExecutionBudget,
    ) -> ExecutionResult<Result<(Self, ThreadHandle), String>> {
        Ok(self
            .prepare_create(
                worker,
                termination,
                argument,
                assumptions,
                environment,
                budget,
            )?
            .map_err(|error| super::api::describe_certification_runtime_error(&error))
            .and_then(|mut prepared| {
                if prepared
                    .take_obligations()
                    .iter()
                    .all(|obligation| test_entry_evidence(assumptions, obligation.proposition()))
                {
                    Ok(prepared.success())
                } else {
                    Err("worker create requires entry evidence".to_string())
                }
            }))
    }

    pub(super) fn join(
        &self,
        handle: ThreadHandle,
        _runtime: JoinRuntimeAssumption,
        assumptions: &PureFactContext,
    ) -> Result<(Self, crate::kernel::ExecutionFacts), &'static str> {
        let right = self
            .parent
            .thread_ledger
            .as_ref()
            .and_then(|ledger| ledger.right(handle))
            .ok_or("no live completion right for this handle")?;
        let completion = &right.completion;
        let ledger = self.parent.borrow_ledger().expect("parent ledger");
        if self.parent.borrow_participant() != Some(completion.plan.caller_participant()) {
            return Err("completion right belongs to a different parent");
        }
        let outputs = completion
            .plan
            .without_returned_mutex_uses(completion.outputs.clone(), assumptions)
            .map_err(|_| "worker did not return its mutex use")?;
        // The parent receipt advances only through checked create/join
        // construction. A public ownership mutation invalidates it; private
        // scalar bookkeeping and writes do not change the owned partition.
        let framed = completion
            .entry_partition
            .is_some_and(|partition| partition.is_framed_transfer())
            && self
                .parent
                .thread_ledger
                .as_ref()
                .expect("thread ledger")
                .preserves_parent_partition(self.parent.resources());
        let resources = if framed {
            self.parent
                .resources()
                .clone()
                .compose_framed_worker_outputs(&outputs, assumptions, FramedWorkerOutputs(()))
        } else {
            self.parent
                .resources()
                .clone()
                .compose_checked_outputs(&outputs, assumptions)
        }
        .map_err(|_| "worker outputs conflict with the current parent frame")?;
        let local_bindings = completion
            .plan
            .suspended_local_parents()
            .keys()
            .filter_map(|fact| {
                self.parent
                    .thread_ledger
                    .as_ref()?
                    .local_view_binding(fact)
                    .map(|binding| (fact.clone(), binding.clone()))
            })
            .collect();
        let recovery = completion
            .plan
            .clone()
            .recover_suspended_views_with_entry_partition(
                ledger.clone(),
                resources,
                self.parent.borrow_bindings(),
                local_bindings,
                if framed {
                    completion.entry_partition
                } else {
                    None
                },
                assumptions,
            )
            .map_err(|_| "worker borrows cannot be recovered in the current parent context")?;
        let after_borrows = recovery.ledger.clone();
        let mut next = self.clone();
        if let Some(creation) = &completion.creation {
            let current = self
                .parent
                .population_effects
                .creation
                .as_ref()
                .ok_or("worker join lost the parent's creation history")?;
            let mut worker_events = current.return_to(&creation.worker);
            for deferred in &creation.deferred {
                let lent = worker_events
                    .transfer_call_fact(current, &creation.worker, &deferred.description, true)
                    .map_err(|_| "a locked worker's population authority is not in its mutex")?;
                let (changed, _) = if deferred.exclusive {
                    lent.checked_exclusive_member_exchange_quantity(
                        &deferred.block,
                        &deferred.description,
                        deferred.produce,
                        deferred.quantity.operand_view(),
                        assumptions,
                    )
                } else {
                    lent.checked_member_exchange_quantity(
                        &deferred.block,
                        &deferred.description,
                        deferred.produce,
                        deferred.quantity.operand_view(),
                        assumptions,
                    )
                }
                .map_err(|_| "a locked worker's member change is refused at join")?;
                worker_events = changed
                    .transfer_call_fact(&creation.worker, current, &deferred.description, true)
                    .map_err(|_| "a locked worker did not return its population authority")?;
            }
            let mut worker = self.parent.clone();
            Arc::make_mut(&mut worker.population_effects).creation = Some(worker_events);
            let mut from = self.parent.clone();
            Arc::make_mut(&mut from.population_effects).creation = Some(creation.worker.clone());
            let returned = super::functions::transfer_population_call_facts(
                worker,
                &from,
                &self.parent,
                &self
                    .parent
                    .clone()
                    .with_resource_context(recovery.resources.clone()),
                outputs.facts().iter(),
                &creation.definitions,
                assumptions,
            )
            .map_err(|_| "worker outputs cannot return through the population ledger")?;
            let finished = returned
                .population_effects
                .creation
                .as_ref()
                .expect("returned worker ledger")
                .finish_call(current)
                .map_err(|_| "worker retained population ownership at join")?;
            Arc::make_mut(&mut next.parent.population_effects).creation = Some(finished);
        }
        next.parent = next
            .parent
            .with_resource_context(recovery.resources)
            .with_borrow_ledger(Some(recovery.ledger))
            .with_borrow_bindings(recovery.view_bindings);
        if let Some(named) = &next.parent.named_authorities {
            next.parent.named_authorities = Some(Arc::new(
                named
                    .apply_checked_mutex_updates(&recovery.mutex_authority_updates, &next.parent)
                    .map_err(|_| "returned mutex authority cannot transport its proof name")?,
            ));
        }
        next.parent.thread_ledger = Some(
            next.parent
                .thread_ledger
                .as_ref()
                .expect("thread ledger")
                .without_right(
                    handle,
                    ledger,
                    &after_borrows,
                    completion.plan.caller_participant(),
                    &recovery.local_view_updates,
                )
                .with_parent_partition(next.parent.resources(), framed),
        );
        Ok((next, completion.facts.clone()))
    }
}

#[cfg(test)]
mod ownership_partition_tests {
    use super::*;
    use crate::kernel::AddressOffset;

    #[test]
    fn worker_partition_receipt_survives_private_slots_but_not_public_ownership_or_registry_changes()
     {
        crate::kernel::set_never_address_taken_locals(std::collections::BTreeSet::from([
            "worker_private".into(),
        ]));
        let own = |block| {
            ResourceFact::own_memory(super::super::MemoryRange::new(
                Address::new(block, AddressOffset::constant(0)),
                &crate::kernel::KernelTerm::int32_literal(0),
                &crate::kernel::KernelTerm::int32_literal(4),
            ))
        };
        let original =
            ResourceContext::new().unchecked_with_fact(own(AddressBase::Heap(8_991_810)));
        let ledger = ThreadLedger::new().with_parent_partition(&original, true);
        let private = original
            .clone()
            .unchecked_with_fact(own(AddressBase::Concrete("local:worker_private".into())));
        assert!(ledger.preserves_parent_partition(&private));
        let public = private
            .clone()
            .unchecked_with_fact(own(AddressBase::Heap(8_991_811)));
        assert!(!ledger.preserves_parent_partition(&public));
        crate::kernel::set_never_address_taken_locals(std::collections::BTreeSet::new());
        assert!(!ledger.preserves_parent_partition(&private));
    }
}
