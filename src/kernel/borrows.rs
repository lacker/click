//! Shared-borrow authority for views and synchronous borrowed-memory call receipts.
//!
//! A [`BorrowLedger`] is immutable. Every update returns opaque checked
//! evidence tied to the exact predecessor state identity. The ledger deliberately
//! exposes the same participant and dependency transitions to ordinary calls,
//! named contracts and language frontends; memory authority stays in the
//! resource partition.

mod active_footprint;
mod exclusive_calls;
pub(crate) mod mutex_calls;

mod return_backing;
use crate::kernel::constant_u32;
use exclusive_calls::{ExclusiveCallBinding, ExclusiveCallId, ExclusiveCallRecord};
use return_backing::PermittedDescriptions;

#[cfg(test)]
use super::Variable;
use super::functions::CheckedResourceFact;
#[cfg(test)]
use super::primitives::memory_ranges_proven_overlapping;
use super::primitives::{
    Address, AddressBase, MemorySplitOrigins, OwnedMemberKey, ResourceMemoryIntervalNode,
    memory_interval_ancestors, memory_interval_nodes, memory_range_covers,
    memory_range_is_proven_empty,
};
use super::{
    ExecutionState, MemoryRange, OldMachineTerm, Proposition, PureFactContext, Resource,
    ResourceContext, ResourceDescription, ResourceFact, ResourceOccurrenceId, ResourceStateSource,
    ResourceTransferRole,
};
use crate::persistent::{PersistentMap, PersistentSet};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::hash::{Hash, Hasher};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(crate) struct BorrowParticipantId {
    arena: u64,
    ordinal: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(crate) struct BorrowScopeId {
    arena: u64,
    ordinal: u64,
}

#[cfg(test)]
impl BorrowScopeId {
    pub(crate) fn for_test(arena: u64, ordinal: u64) -> Self {
        Self { arena, ordinal }
    }

    pub(crate) fn arena_for_test(self) -> u64 {
        self.arena
    }

    pub(crate) fn ordinal_for_test(self) -> u64 {
        self.ordinal
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(crate) struct BorrowId {
    arena: u64,
    ordinal: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(crate) struct BorrowShareId {
    arena: u64,
    ordinal: u64,
}

/// A restriction a folded borrowing composite places on the scope of the
/// borrow it packages: while the hold exists the scope cannot end, so the
/// owner behind the borrow cannot be recovered and written while the composite
/// still describes it. A hold mints no share, scope, or recovery right, but
/// changes whether the scope may end and therefore changes the ledger identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(crate) struct BorrowHoldId {
    arena: u64,
    ordinal: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct StableViewDescription {
    borrow: BorrowId,
    support: ResourceOccurrenceId,
    viewed: ResourceFact,
}

impl StableViewDescription {
    #[cfg(test)]
    pub(crate) fn viewed(&self) -> &ResourceFact {
        &self.viewed
    }

    #[cfg(test)]
    pub(crate) fn support(&self) -> ResourceOccurrenceId {
        self.support
    }
}

/// Identity and possession of one live borrow share. This establishes a lifetime
/// dependency only: it grants no resource description, memory access, escrow
/// ownership, or close/recovery right. Every use rechecks the current ledger.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
struct BorrowAuthorityBinding {
    borrow: BorrowId,
    scope: BorrowScopeId,
    share: BorrowShareId,
    support: ResourceOccurrenceId,
}

/// An opaque use permission for one initialized mutex. Unlike a view binding,
/// it carries no readable resource description. Possession is checked against
/// the current ledger whenever it is used.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(crate) struct MutexUseBinding(BorrowAuthorityBinding);

#[cfg(test)]
mod mutex_helper_binding_tests;

/// Exact root assumed at a modular boundary, retained for the preserving
/// return check. This receipt grants no close or recovery right.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct MutexUseContractInput {
    holder: BorrowParticipantId,
    pub(crate) usage: MutexUseBinding,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct MutexUseBorrow {
    scope: BorrowScopeId,
    borrow: BorrowId,
    pub(crate) usage: MutexUseBinding,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum ReborrowBinding {
    View(BorrowBinding),
    MutexUse(MutexUseBinding),
}

impl ReborrowBinding {
    fn authority(&self) -> BorrowAuthorityBinding {
        match self {
            Self::View(binding) => binding.authority(),
            Self::MutexUse(binding) => binding.0,
        }
    }
}

/// Exact binding from a resource occurrence to the live borrow/share that
/// authorizes reading it. This is carried by checked state, never inferred by
/// searching the ambient ledger or resource frame.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(crate) struct BorrowBinding {
    pub(crate) borrow: BorrowId,
    pub(crate) scope: BorrowScopeId,
    pub(crate) share: BorrowShareId,
    pub(crate) support: ResourceOccurrenceId,
    pub(crate) viewed: ResourceFact,
    /// Present on the binding of a folded borrowing composite (and on the
    /// body piece it restores when unfolded): the occurrence keeps this
    /// borrow's scope open until the hold is released.
    pub(crate) hold: Option<BorrowHoldId>,
}

impl ExecutionState {
    /// Give up one directly held view. Its hold stays live until the last
    /// occurrence that depends on it is removed.
    pub(crate) fn release_produced_view(
        &self,
        view: &ResourceFact,
        assumptions: &PureFactContext,
    ) -> Result<Self, String> {
        #[cfg(test)]
        let _fast = crate::kernel::search::FastOperationScope::enter("release produced view");
        let _checking = crate::instrumentation::CheckingWorkScope::new("release produced view", 1);
        let occurrence = self
            .resources()
            .principal_view_for_release(view, assumptions)
            .ok_or_else(|| "the operand must name one directly held view".to_string())?;
        let binding = self
            .resources()
            .borrow_dependency(occurrence)
            .ok_or_else(|| {
                "release_view requires a produced view that holds a borrow".to_string()
            })?;
        let hold = binding.hold.ok_or_else(|| {
            "release_view requires a produced view that holds a borrow".to_string()
        })?;
        let (Some(ledger), Some(holder)) = (self.borrow_ledger(), self.borrow_participant()) else {
            return Err("the view has no active borrow".into());
        };
        let mut resources = self
            .resources()
            .clone()
            .without_exact_representation_for_occurrence(occurrence)
            .ok_or_else(|| "the produced view is no longer held".to_string())?;
        if BorrowBindings::from_state(resources.borrow_dependency_state())
            .hold_occurrence_count(hold)
            != 0
        {
            if ledger.storage.data.holds.get(&hold) != Some(&(binding.scope, holder)) {
                return Err("the view has no active borrow hold".into());
            }
            return Ok(self.clone().with_resource_context(resources));
        }
        let (mut ledger, _) = ledger
            .release_with_transition(hold, holder)
            .map_err(|error| error.to_string())?;
        if ledger.scope_can_end(binding.scope, holder) {
            let end = ledger
                .end(binding.scope, holder)
                .map_err(|error| error.to_string())?;
            ledger = ledger.apply(&end).map_err(|error| error.to_string())?;
            if ledger.borrow_is_recoverable_by(binding.borrow, holder) {
                let (recover, escrow, support) = ledger
                    .recover(binding.borrow, holder)
                    .map_err(|error| error.to_string())?;
                ledger = ledger.apply(&recover).map_err(|error| error.to_string())?;
                let member =
                    RecoveredEscrow::from_borrow(&ledger, binding.borrow, escrow, support, None);
                resources = resources
                    .restore_checked_escrow(&member, assumptions)
                    .map_err(|error| format!("cannot restore the borrowed resource: {error:?}"))?;
            }
        }
        Ok(self
            .clone()
            .with_resource_context(resources)
            .with_borrow_ledger(Some(ledger)))
    }

    /// Select the checked occurrence used to fold a viewed child. A single
    /// indexed bound occurrence carries authority even beside equal observations.
    pub(crate) fn fold_view_dependency(
        &self,
        resource: &ResourceFact,
        assumptions: &PureFactContext,
    ) -> Result<Option<(Option<ResourceOccurrenceId>, BorrowBinding)>, String> {
        if !self.borrow_bindings_are_consistent() {
            return Err("resource and borrow binding sidecars disagree".into());
        }
        let bindings = self.borrow_bindings();
        let resources = self.resources();
        let mut exact_principals = resources.exact_principal_view_occurrences(resource);
        let selected = match exact_principals.next() {
            Some(occurrence)
                if exact_principals.next().is_none() && bindings.get(&occurrence).is_some() =>
            {
                Some(occurrence)
            }
            Some(_) => None,
            None => bindings.select_bound_view(resource, resources, assumptions),
        };
        let Some(occurrence) = selected else {
            return self
                .unique_borrowed_resource_dependency(resource)
                .map(|binding| binding.map(|binding| (None, binding)));
        };
        let binding = bindings
            .get(&occurrence)
            .expect("the selected view is bound");
        let (ledger, holder) = self
            .borrow_ledger()
            .zip(self.borrow_participant())
            .ok_or("selected viewed resource has no active borrow ledger or holder")?;
        ledger
            .validate_view_binding(binding.clone(), holder)
            .map_err(|error| format!("selected viewed resource borrow is not live: {error}"))?;
        Ok(Some((Some(occurrence), binding.clone())))
    }

    /// The exact written representation may have several occurrences. A
    /// projection may use it only if they agree on the dependency bundle.
    pub(crate) fn unique_borrowed_resource_dependency(
        &self,
        resource: &ResourceFact,
    ) -> Result<Option<BorrowBinding>, String> {
        if !self.borrow_bindings_are_consistent() {
            return Err("resource and borrow binding sidecars disagree".into());
        }
        let mut selected = None;
        let mut saw_unbound = false;
        let mut saw_bound = false;
        for occurrence in self.resources().occurrences_for_fact(resource) {
            let Some(binding) = self.resources().borrow_dependency(occurrence) else {
                saw_unbound = true;
                continue;
            };
            saw_bound = true;
            if selected
                .as_ref()
                .is_some_and(|existing| existing != binding)
            {
                return Err(
                    "equal viewed resource occurrences carry different borrow dependencies".into(),
                );
            }
            selected = Some(binding.clone());
        }
        if saw_bound && saw_unbound {
            return Err(
                "equal viewed resource occurrences mix bound and unbound authorities".into(),
            );
        }
        if let Some(binding) = &selected {
            let ledger = self.borrow_ledger().ok_or_else(|| {
                "selected viewed resource has no active borrow ledger".to_string()
            })?;
            let holder = self.borrow_participant().ok_or_else(|| {
                "selected viewed resource has no active borrow holder".to_string()
            })?;
            ledger
                .validate_view_binding(binding.clone(), holder)
                .map_err(|error| format!("selected viewed resource borrow is not live: {error}"))?;
        }
        Ok(selected)
    }
}

impl BorrowBinding {
    fn authority(&self) -> BorrowAuthorityBinding {
        BorrowAuthorityBinding {
            borrow: self.borrow,
            scope: self.scope,
            share: self.share,
            support: self.support,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub(crate) struct BorrowBindings {
    state: Arc<BorrowBindingsState>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum BoundViewKey {
    Memory(Address),
    Other(OwnedMemberKey),
}

impl BoundViewKey {
    fn of(fact: &ResourceFact) -> Self {
        match fact.memory_range() {
            Some(range) => Self::Memory(range.base().clone()),
            None => Self::Other(OwnedMemberKey::of(fact).expect("non-memory resource")),
        }
    }
}

#[derive(Debug, Default)]
pub(crate) struct BorrowBindingsState {
    pub(crate) identity: u64,
    pub(crate) map: PersistentMap<ResourceOccurrenceId, BorrowBinding>,
    changes: imbl::Vector<(u64, ResourceOccurrenceId)>,
    by_view: PersistentMap<ResourceFact, PersistentSet<ResourceOccurrenceId>>,
    // A join can re-key a view, so exact inheritance looks up the whole
    // authority by value. Keep all its occurrences so removing one leaves
    // the others available.
    by_binding: PersistentMap<BorrowBinding, PersistentSet<ResourceOccurrenceId>>,
    by_key: PersistentMap<BoundViewKey, PersistentSet<ResourceOccurrenceId>>,
    by_hold: PersistentMap<BorrowHoldId, PersistentSet<ResourceOccurrenceId>>,
}

impl BorrowBindingsState {
    pub(crate) fn updated(
        &self,
        map: PersistentMap<ResourceOccurrenceId, BorrowBinding>,
        changed: impl IntoIterator<Item = ResourceOccurrenceId>,
    ) -> Arc<Self> {
        let mut changes = self.changes.clone();
        let identity = next_borrow_binding_identity();
        let mut by_view = self.by_view.clone();
        let mut by_binding = self.by_binding.clone();
        let mut by_key = self.by_key.clone();
        let mut by_hold = self.by_hold.clone();
        for occurrence in changed {
            changes.push_back((identity, occurrence));
            if let Some(old) = self.map.get(&occurrence) {
                remove_bound_occurrence(&mut by_view, &old.viewed, occurrence);
                remove_bound_occurrence(&mut by_binding, old, occurrence);
                remove_bound_occurrence(&mut by_key, &BoundViewKey::of(&old.viewed), occurrence);
                if let Some(hold) = old.hold {
                    remove_bound_occurrence(&mut by_hold, &hold, occurrence);
                }
            }
            if let Some(new) = map.get(&occurrence) {
                insert_bound_occurrence(&mut by_view, new.viewed.clone(), occurrence);
                insert_bound_occurrence(&mut by_binding, new.clone(), occurrence);
                insert_bound_occurrence(&mut by_key, BoundViewKey::of(&new.viewed), occurrence);
                if let Some(hold) = new.hold {
                    insert_bound_occurrence(&mut by_hold, hold, occurrence);
                }
            }
        }
        Arc::new(Self {
            identity,
            map,
            changes,
            by_view,
            by_binding,
            by_key,
            by_hold,
        })
    }

    /// Bindings are a persistent branch-local journal. A shared prefix lets
    /// producer admission index metadata-only changes without scanning views.
    pub(crate) fn changed_occurrences_since(&self, prior: &Self) -> Vec<ResourceOccurrenceId> {
        if self.identity == prior.identity {
            return Vec::new();
        }
        // A source's history can branch. Reading both suffixes is necessary:
        // the current branch may restore an occurrence the other removed.
        let mut common = self.changes.len().min(prior.changes.len());
        while common > 0 && self.changes.get(common - 1) != prior.changes.get(common - 1) {
            crate::instrumentation::record_deterministic_work(1);
            common -= 1;
        }
        (common..self.changes.len())
            .map(|index| &self.changes[index])
            .chain((common..prior.changes.len()).map(|index| &prior.changes[index]))
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
            .map(|(_, occurrence)| *occurrence)
            .collect()
    }
}

fn insert_bound_occurrence<K: Ord>(
    index: &mut PersistentMap<K, PersistentSet<ResourceOccurrenceId>>,
    key: K,
    occurrence: ResourceOccurrenceId,
) {
    let bucket = index
        .get(&key)
        .cloned()
        .unwrap_or_default()
        .with_value(occurrence);
    *index = index.with_inserted(key, bucket);
}

fn remove_bound_occurrence<K: Ord + Clone>(
    index: &mut PersistentMap<K, PersistentSet<ResourceOccurrenceId>>,
    key: &K,
    occurrence: ResourceOccurrenceId,
) {
    if let Some(bucket) = index.get(key) {
        let bucket = bucket.without_value(&occurrence);
        *index = if bucket.is_empty() {
            index.without_key(key)
        } else {
            index.with_inserted(key.clone(), bucket)
        };
    }
}

pub(crate) fn next_borrow_binding_identity() -> u64 {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

impl PartialEq for BorrowBindings {
    fn eq(&self, other: &Self) -> bool {
        (self.state.map.is_empty() && other.state.map.is_empty())
            || self.state.identity == other.state.identity
    }
}

impl Eq for BorrowBindings {}

impl Hash for BorrowBindings {
    fn hash<H: Hasher>(&self, state: &mut H) {
        if self.state.map.is_empty() {
            0_u64.hash(state);
        } else {
            self.state.identity.hash(state);
        }
    }
}

impl Ord for BorrowBindings {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.state.map.is_empty(), other.state.map.is_empty()) {
            (true, true) => Ordering::Equal,
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => self.state.identity.cmp(&other.state.identity),
        }
    }
}

impl PartialOrd for BorrowBindings {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Authority selected from an already checked caller view occurrence. The
/// private constructor retains its producer-issued borrow binding; using it at
/// return checks liveness/holder status, not the old permission proof again.
pub(crate) struct ReturnedViewAuthority(BorrowBinding);

impl BorrowBindings {
    pub(crate) fn is_empty(&self) -> bool {
        self.state.map.is_empty()
    }

    pub(crate) fn from_state(state: Arc<BorrowBindingsState>) -> Self {
        Self { state }
    }

    pub(crate) fn state(&self) -> Arc<BorrowBindingsState> {
        self.state.clone()
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = (&ResourceOccurrenceId, &BorrowBinding)> {
        self.state.map.iter()
    }

    pub(crate) fn get(&self, occurrence: &ResourceOccurrenceId) -> Option<&BorrowBinding> {
        self.state.map.get(occurrence)
    }

    pub(crate) fn hold_occurrence_count(&self, hold: BorrowHoldId) -> usize {
        crate::instrumentation::record_deterministic_work(1);
        self.state.by_hold.get(&hold).map_or(0, PersistentSet::len)
    }

    pub(crate) fn contains_binding(&self, binding: &BorrowBinding) -> bool {
        crate::instrumentation::record_deterministic_work(1);
        self.state.by_binding.contains_key(binding)
    }

    /// Nominate one bound occurrence, never enumerate observations or retry
    /// another binding after a failed coverage/liveness check. Exact bindings
    /// take priority; nonexact queries use a singleton resource bucket (or a
    /// singleton binding map for a checked alias).
    fn bound_view_candidate(&self, required: &ResourceFact) -> Option<ResourceOccurrenceId> {
        if self.state.map.is_empty() {
            return None;
        }
        if let Some(exact) = self.state.by_view.get(required) {
            return (exact.len() == 1).then(|| *exact.iter().next().unwrap());
        }
        if let Some(bucket) = self.state.by_key.get(&BoundViewKey::of(required)) {
            return (bucket.len() == 1).then(|| *bucket.iter().next().unwrap());
        }
        (self.state.map.len() == 1).then(|| *self.state.map.iter().next().unwrap().0)
    }

    fn select_bound_view(
        &self,
        required: &ResourceFact,
        resources: &ResourceContext,
        assumptions: &PureFactContext,
    ) -> Option<ResourceOccurrenceId> {
        if self.state.map.is_empty() {
            return None;
        }
        let Some(occurrence) = self.bound_view_candidate(required) else {
            // Loop construction can retain metadata for earlier occurrences
            // beside a fresh live view. With no metadata nominee, select one
            // live view through the resource index and read its binding.
            // This is not a retry after a failed candidate check.
            let occurrence = resources.indexed_view_witness(required, assumptions)?;
            return self.get(&occurrence).map(|_| occurrence);
        };
        let held = resources.view_fact_for_occurrence(occurrence)?;
        // Binding metadata alone cannot turn an owned composite or an absent
        // occurrence into a view. Check only the nominated held occurrence.
        bound_view_covers_requirement(held, None, required, assumptions).then_some(occurrence)
    }

    pub(crate) fn select_returned_view_authority(
        &self,
        required: &ResourceFact,
        resources: &ResourceContext,
        assumptions: &PureFactContext,
    ) -> Option<ReturnedViewAuthority> {
        let occurrence = self.select_bound_view(required, resources, assumptions)?;
        self.get(&occurrence).cloned().map(ReturnedViewAuthority)
    }

    /// Attach inherited authority to the occurrences just constructed by a
    /// resource producer. Neither context is enumerated to rediscover them.
    pub(crate) fn attach_to_inserted_views(
        &self,
        source: &ResourceContext,
        mut destination: ResourceContext,
        inserted: &[(ResourceFact, ResourceOccurrenceId)],
        assumptions: &PureFactContext,
    ) -> ResourceContext {
        if self.state.map.is_empty() {
            return destination;
        }
        for (fact, occurrence) in inserted {
            crate::instrumentation::record_deterministic_work(1);
            if fact.is_view()
                && let Some(source_occurrence) = self.select_bound_view(fact, source, assumptions)
                && let Some(binding) = self.get(&source_occurrence)
            {
                destination = destination.with_borrow_dependency(*occurrence, binding.clone());
            }
        }
        destination
    }

    pub(crate) fn with_inserted(
        &self,
        occurrence: ResourceOccurrenceId,
        binding: BorrowBinding,
    ) -> Self {
        if self.state.map.get(&occurrence) == Some(&binding) {
            return self.clone();
        }
        Self {
            state: self.state.updated(
                self.state.map.with_inserted(occurrence, binding),
                [occurrence],
            ),
        }
    }

    pub(crate) fn without(&self, occurrence: ResourceOccurrenceId) -> Self {
        if !self.state.map.contains_key(&occurrence) {
            return self.clone();
        }
        Self {
            state: self
                .state
                .updated(self.state.map.without_key(&occurrence), [occurrence]),
        }
    }
}

/// The dyadic index nodes under which a borrow *stores* its memory range, or
/// `None` for a range the ledger keeps per block and compares by proven
/// overlap. Queries still use their own concrete interval nodes; every query
/// alias also checks its block's per-block ranges. A range based
/// on a pointer read from memory is kept that way even at constant bounds:
/// its constant displacement says nothing about where it lies relative to
/// another block, so an unproved separation from it is not a conflict, as for
/// any symbolic view (docs/internals/stable-views.md, "Footprints").
fn ledger_interval_nodes(range: &MemoryRange) -> Option<Vec<ResourceMemoryIntervalNode>> {
    if matches!(
        range.base().base,
        AddressBase::Load(_) | AddressBase::SliceData(_)
    ) {
        return None;
    }
    memory_interval_nodes(range)
}

fn update_active_memory_index(
    index: &PersistentMap<ResourceMemoryIntervalNode, PersistentSet<BorrowId>>,
    range: &MemoryRange,
    borrow: BorrowId,
    insert: bool,
) -> Result<PersistentMap<ResourceMemoryIntervalNode, PersistentSet<BorrowId>>, BorrowRefusal> {
    let nodes = ledger_interval_nodes(range).ok_or(BorrowRefusal::UnsupportedPartition)?;
    let mut index = index.clone();
    for node in nodes {
        let key_set = index.get(&node).cloned().unwrap_or_default();
        let key_set = if insert {
            key_set.with_value(borrow)
        } else {
            key_set.without_value(&borrow)
        };
        index = if key_set.is_empty() {
            index.without_key(&node)
        } else {
            index.with_inserted(node, key_set)
        };
    }
    Ok(index)
}

fn update_active_memory_subtree(
    subtree: &PersistentMap<ResourceMemoryIntervalNode, PersistentSet<BorrowId>>,
    range: &MemoryRange,
    borrow: BorrowId,
    insert: bool,
) -> Result<PersistentMap<ResourceMemoryIntervalNode, PersistentSet<BorrowId>>, BorrowRefusal> {
    let nodes = ledger_interval_nodes(range).ok_or(BorrowRefusal::UnsupportedPartition)?;
    let mut subtree = subtree.clone();
    for node in nodes {
        for ancestor in memory_interval_ancestors(&node) {
            let key_set = subtree.get(&ancestor).cloned().unwrap_or_default();
            let key_set = if insert {
                key_set.with_value(borrow)
            } else {
                key_set.without_value(&borrow)
            };
            subtree = if key_set.is_empty() {
                subtree.without_key(&ancestor)
            } else {
                subtree.with_inserted(ancestor, key_set)
            };
        }
    }
    Ok(subtree)
}

fn symbolic_memory_ranges(ranges: &[MemoryRange]) -> Vec<MemoryRange> {
    ranges
        .iter()
        .filter(|range| ledger_interval_nodes(range).is_none())
        .cloned()
        .collect()
}

fn with_unindexed_memory(
    map: &PersistentMap<AddressBase, PersistentMap<BorrowId, Vec<MemoryRange>>>,
    borrow: BorrowId,
    ranges: &[MemoryRange],
) -> PersistentMap<AddressBase, PersistentMap<BorrowId, Vec<MemoryRange>>> {
    let mut map = map.clone();
    let mut by_block: BTreeMap<AddressBase, Vec<MemoryRange>> = BTreeMap::new();
    for range in ranges {
        by_block
            .entry(range.base().base.clone())
            .or_default()
            .push(range.clone());
    }
    for (block, ranges) in by_block {
        let bucket = map.get(&block).cloned().unwrap_or_default();
        map = map.with_inserted(block, bucket.with_inserted(borrow, ranges));
    }
    map
}

fn without_unindexed_memory(
    map: &PersistentMap<AddressBase, PersistentMap<BorrowId, Vec<MemoryRange>>>,
    borrow: BorrowId,
    ranges: &[MemoryRange],
) -> PersistentMap<AddressBase, PersistentMap<BorrowId, Vec<MemoryRange>>> {
    let mut map = map.clone();
    for range in ranges {
        let block = &range.base().base;
        let Some(bucket) = map.get(block) else {
            continue;
        };
        let bucket = bucket.without_key(&borrow);
        map = if bucket.is_empty() {
            map.without_key(block)
        } else {
            map.with_inserted(block.clone(), bucket)
        };
    }
    map
}

/// Whether a range names no storage at all, which is the one shape the write
/// barrier may skip without looking at a single borrow.
///
/// A backwards range is how a range says it is empty, and both endpoints are
/// read as the signed `int32` values they are. Read through
/// `OldMachineTerm::as_const`, a start of `-1` arrives as `4294967295` and
/// every range beginning below its base — `r[-1..3]` under a callee's
/// `mutable r[s..e]` called at `-1, 3` — claimed to be empty and took the
/// barrier's exit: no interval lookup, no symbolic comparison, no refusal,
/// for a range naming four real elements.
///
/// Undecided is not empty. A symbolic endpoint answers `false` here and goes
/// on to the barrier proper, which is where a range the index cannot hold is
/// refused rather than waved through.
fn memory_range_is_empty(range: &MemoryRange) -> bool {
    matches!(
        (
            range.signed_constant_start(),
            range.signed_constant_end(),
        ),
        (Some(start), Some(end)) if start >= end
    )
}

#[cfg(test)]
fn memory_range_aliases(range: &MemoryRange, assumptions: &PureFactContext) -> Vec<MemoryRange> {
    crate::kernel::search::ProofSearch::<BorrowLedger>::borrow_aliases(range, assumptions)
}

/// Whether a query range provably touches a protected range, compared
/// bytewise so that differing element widths cannot hide an overlap.
///
/// The polarity is deliberate and matches the rest of the resource algebra:
/// two symbolic ranges are separate unless they are proven to overlap. A
/// write reaches this check only with owned authority for its range, and
/// under stable-view semantics every caller must establish its owned and
/// viewed inputs as a partition before a call, so an owner-authorized write
/// inside the body is separate from every contract input view by the same
/// contract meaning that keeps two owners separate. The check therefore
/// refuses the writes that no partition can license: a store through the
/// viewed pointer itself, through a pointer assumed equal to it, or into a
/// concretely overlapping offset of the same object.
#[cfg(test)]
pub(crate) fn protected_range_proven_overlapping(
    query: &MemoryRange,
    protected: &MemoryRange,
    assumptions: &PureFactContext,
) -> bool {
    let queries = memory_range_aliases(query, assumptions);
    let protected_ranges = memory_range_aliases(protected, assumptions);
    // Exact aliases can settle the whole comparison without initializing any
    // arithmetic search over unrelated facts, including when they are adjacent.
    let mut separated = false;
    for (query_index, query) in queries.iter().enumerate() {
        for (protected_index, protected) in protected_ranges.iter().enumerate() {
            // The original range comparison is charged by the borrow query;
            // each additional alias is extra work for this check.
            if query_index != 0 || protected_index != 0 {
                crate::instrumentation::record_deterministic_work(1);
            }
            match protected_ranges_constant_overlap(query, protected) {
                Some(true) => return true,
                Some(false) => separated = true,
                None => {}
            }
        }
    }
    if separated {
        return false;
    }
    queries.iter().any(|query| {
        protected_ranges.iter().any(|protected| {
            // A wide range has no 32-bit byte footprint. Its overlap is
            // decided on its own 64-bit bounds, and an explicit separation
            // vetoes it last, as in the byte comparison.
            if query.kind() == crate::kernel::RangeIndexKind::UInt64
                || protected.kind() == crate::kernel::RangeIndexKind::UInt64
            {
                return super::primitives::wide_memory_ranges_proven_overlapping(
                    query,
                    protected,
                    assumptions,
                ) && !assumptions
                    .memory_ranges_proven_disjoint_by_explicit_separation_for_memory_resolution(
                        query, protected,
                    );
            }
            let (query, protected) = (query.byte_normalized(), protected.byte_normalized());
            memory_ranges_proven_overlapping(&query, &protected, assumptions)
                || memory_ranges_proven_overlapping(&protected, &query, assumptions)
        })
    })
}

pub(super) fn protected_ranges_constant_overlap(
    query: &MemoryRange,
    protected: &MemoryRange,
) -> Option<bool> {
    // Compare concrete intervals in exact byte arithmetic. Negative offsets
    // and large widths must not wrap through a 32-bit byte-count term.
    let byte_bounds = |range: &MemoryRange| {
        let width = i64::from(range.element_width());
        let start = range.signed_constant_start()?;
        let end = range.signed_constant_end()?;
        (start < end).then_some(())?;
        Some((start.checked_mul(width)?, end.checked_mul(width)?))
    };
    let (query_start, query_end) = byte_bounds(query)?;
    let (protected_start, protected_end) = byte_bounds(protected)?;
    let delta = protected
        .base()
        .exact_element_delta_from_base(query.base(), 1, None)?;
    if !delta.is_constant() {
        return None;
    }
    let start = protected_start.checked_add(delta.constant)?;
    let end = protected_end.checked_add(delta.constant)?;
    Some(query_start < end && start < query_end)
}

/// Check the new relationship between one selected borrow permission and one
/// returned piece. A whole permitted memory view can back smaller pieces even
/// when bounded normalization keeps their descriptions separate.
pub(crate) fn returned_permission_covers(
    permission: &ResourceFact,
    required: &ResourceFact,
    assumptions: &PureFactContext,
) -> bool {
    if !permission.is_view() || !required.is_view() {
        return false;
    }
    if permission == required {
        return true;
    }
    if permission.memory_range().is_some() && required.memory_range().is_some() {
        return ResourceContext::new_with_equalities(assumptions)
            .unchecked_with_fact(permission.clone())
            .satisfies_fact(required, assumptions);
    }
    crate::kernel::memory_history::resources_directly_match(
        permission.resource(),
        required.resource(),
        assumptions,
    )
}

/// Whether an active borrow protects memory: any byte-backed borrow, and any
/// borrow of a composite head, whose body is memory whether or not the
/// one-level frontier enumerated any of it. The fail-closed barriers
/// (unknown loop write sets, branch joins) consult this count.
fn borrow_protects_memory<'a>(
    memory_backing: &[MemoryRange],
    mut permitted: impl Iterator<Item = &'a ResourceFact>,
) -> bool {
    !memory_backing.is_empty()
        || permitted.any(|fact| matches!(fact.resource(), Resource::Composite { .. }))
}

/// The authority a reborrow inherits from its parent borrow. One description,
/// `viewed`, authorized the transition, so the child borrow permits that
/// description alone and protects only the parent backing that lies within
/// it (docs/internals/stable-views.md):
///
/// - a memory view narrows to the viewed range itself, which the parent
///   already protects through a backing piece or through the escrowed head
///   the projection that exposed it was checked against;
/// - the head the parent's backing was checked against - always its first
///   permitted description - keeps that checked one-level frontier;
/// - any other description, in particular a projected nested composite
///   child, brings no byte backing of its own. Its bytes stay protected by
///   the parent entry, which remains live for the whole child scope because
///   the reborrow pins the parent's share.
///
/// The child therefore never protects bytes outside the parent's footprint,
/// and its own barrier registrations are the ones its end removes.
fn reborrowed_authority(
    parent: &BorrowRecord,
    viewed: &ResourceFact,
) -> (Vec<ResourceFact>, Vec<MemoryRange>) {
    let memory_backing = if let Some(range) = viewed.memory_range() {
        vec![range.clone()]
    } else if parent.permitted.first() == Some(viewed) {
        parent.memory_backing.clone()
    } else {
        Vec::new()
    };
    (vec![viewed.clone()], memory_backing)
}

/// A read derived from ownership in the current context. This is useful for
/// checking the owner's own computation, but it is not transferable borrow
/// authority and contains no borrow identity.
#[cfg_attr(not(test), allow(dead_code))]
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct OwnedResourceObservation {
    support: ResourceOccurrenceId,
    viewed: ResourceFact,
}

impl OwnedResourceObservation {
    #[cfg(test)]
    pub(crate) fn new(support: ResourceOccurrenceId, owned: &ResourceFact) -> Option<Self> {
        owned.is_own().then(|| Self {
            support,
            viewed: ResourceFact::View(owned.resource().clone()),
        })
    }

    #[cfg(test)]
    pub(crate) fn support(&self) -> ResourceOccurrenceId {
        self.support
    }

    #[cfg(test)]
    pub(crate) fn viewed(&self) -> &ResourceFact {
        &self.viewed
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct BorrowScopeRecord {
    borrow: BorrowId,
    root: BorrowShareId,
    /// The participant allowed to end this scope. A borrowed contract input
    /// has no local close right: its lender lives outside the modular proof.
    close_right: Option<BorrowParticipantId>,
    active: bool,
    parent: Option<BorrowScopeId>,
    parent_share: Option<BorrowShareId>,
    dependencies: crate::persistent::PersistentSet<BorrowScopeId>,
    /// Holds placed by folded borrowing composites; `End` refuses while any
    /// remain.
    holds: crate::persistent::PersistentSet<BorrowHoldId>,
}

fn origin_kind(origin: &BorrowOrigin) -> BorrowOriginKind {
    match origin {
        BorrowOrigin::Escrowed(_) => BorrowOriginKind::LentOwner,
        BorrowOrigin::Reborrowed => BorrowOriginKind::Reborrow,
        BorrowOrigin::BorrowedContractInput => BorrowOriginKind::ContractInputView,
        BorrowOrigin::LocalStorage(_) => BorrowOriginKind::LocalStorage,
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum BorrowOrigin {
    /// Ownership was placed in this ledger's escrow and may be recovered by
    /// exactly this participant after the scope closes.
    Escrowed(BorrowParticipantId),
    /// A checked child scope pins an already-live parent share.
    Reborrowed,
    /// Modular verification began with a caller-supplied shared borrow. The
    /// caller and its ownership escrow are deliberately outside this ledger.
    BorrowedContractInput,
    /// A live local object backs a read borrow without manufacturing an owned
    /// resource. Closing it restores implicit access, not an escrowed fact.
    LocalStorage(BorrowParticipantId),
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct BorrowRecord {
    scope: BorrowScopeId,
    /// Direct anchor to the escrowed or caller-assumed mutex identity. Child scopes carry
    /// this identity, never an owner copy or a walk through ancestor scopes.
    mutex_root: Option<BorrowId>,
    /// Identity promised by a modular input; this is never recoverable escrow.
    assumed_mutex: Option<ResourceFact>,
    assumed_mutex_protected: Option<ResourceDescription>,
    support: ResourceOccurrenceId,
    escrow: Option<ResourceFact>,
    /// Checked finite ownership frontier retained at lend time. Recovery
    /// carries this recipe rather than expanding the escrow description.
    restoration_frontier: Arc<Vec<ResourceFact>>,
    /// Every checked viewed projection authorized by this borrow.  A composite
    /// borrow keeps its folded head plus all primitive body views here so a
    /// child binding cannot be minted from the head alone.
    permitted: PermittedDescriptions,
    origin: BorrowOrigin,
    recovered: bool,
    /// Primitive body pieces whose memory remains protected while a
    /// composite head is lent.  The head is retained as the restoration
    /// recipe, while this checked list supplies the actual write footprint.
    memory_backing: Vec<MemoryRange>,
}

impl BorrowRecord {
    fn mutex_identity_description(&self) -> Option<&ResourceFact> {
        match self.origin {
            BorrowOrigin::Escrowed(_) if self.assumed_mutex.is_none() => self
                .escrow
                .as_ref()
                .filter(|owner| is_mutex_lifetime_owner(owner)),
            BorrowOrigin::BorrowedContractInput if self.escrow.is_none() => {
                self.assumed_mutex.as_ref().filter(|owner| {
                    matches!(owner,
                    ResourceFact::Own(Resource::MutexLive(identity), quantity)
                    if identity.epoch.is_some() && quantity.as_const() == Some(1))
                })
            }
            _ => None,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct BorrowShareRecord {
    scope: BorrowScopeId,
    parent: Option<BorrowShareId>,
    children: Option<(BorrowShareId, BorrowShareId)>,
    holder: Option<BorrowParticipantId>,
    pinned_by: Option<BorrowScopeId>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct BorrowLedgerData {
    arena: u64,
    exclusive_calls: PersistentMap<ExclusiveCallId, ExclusiveCallRecord>,
    exclusive_holders: PersistentMap<BorrowParticipantId, ExclusiveCallId>,
    next_scope: u64,
    next_borrow: u64,
    next_share: u64,
    next_hold: u64,
    /// Every live hold, with the scope it restricts and the participant that
    /// placed it and may release it.
    holds: PersistentMap<BorrowHoldId, (BorrowScopeId, BorrowParticipantId)>,
    scopes: PersistentMap<BorrowScopeId, BorrowScopeRecord>,
    borrows: PersistentMap<BorrowId, BorrowRecord>,
    shares: PersistentMap<BorrowShareId, BorrowShareRecord>,
    active_memory_index: PersistentMap<ResourceMemoryIntervalNode, PersistentSet<BorrowId>>,
    active_memory_subtree: PersistentMap<ResourceMemoryIntervalNode, PersistentSet<BorrowId>>,
    /// Counted from the same live ranges as the interval index. A symbolic
    /// external argument can only skip that index when every indexed borrow
    /// protects fresh function-local storage.
    active_nonlocal_indexed_ranges: usize,
    active_memory_borrows: usize,
    active_footprint: active_footprint::ActiveFootprint,
    /// Whole automatic objects pinned by live backing, with one diagnostic
    /// range per borrow and object. Bounds cannot release the object's lifetime.
    automatic_storage_borrows: PersistentMap<AddressBase, PersistentMap<BorrowId, MemoryRange>>,
    /// Exact coordinate origins, including symbolic pointers. Constant byte
    /// intervals support cache retention without searching the symbolic borrows.
    cache_memory_index: CacheProtectionIndex,
    cache_memory_subtree: CacheProtectionIndex,
    /// Protected ranges whose bounds are not concrete, keyed by the block
    /// they lie in. Contract input views over parameter memory live here: a
    /// parameter pointer has a symbolic offset in the shared external block,
    /// so the dyadic index cannot hold it. A write query consults only the
    /// entries in its own block, and the entries are bounded by the active
    /// borrows with symbolic footprints, which a modular proof creates only
    /// from its contract's explicit view clauses and its own calls.
    unindexed_memory: PersistentMap<AddressBase, PersistentMap<BorrowId, Vec<MemoryRange>>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct BorrowLedgerStorage {
    state: BorrowLedgerStateId,
    data: BorrowLedgerData,
}

type CacheProtectionIndex =
    PersistentMap<(Address, ResourceMemoryIntervalNode), PersistentSet<BorrowId>>;

fn cache_protection_nodes(
    range: &MemoryRange,
) -> Option<(Address, Vec<ResourceMemoryIntervalNode>)> {
    cache_nodes_at(super::primitives::constant_memory_coordinates(range)?)
}

fn cache_nodes_at(
    (origin, start, end): (Address, i128, i128),
) -> Option<(Address, Vec<ResourceMemoryIntervalNode>)> {
    let nodes = super::primitives::memory_interval_nodes_for_coordinates(
        &origin.base,
        i64::try_from(start).ok()?,
        i64::try_from(end).ok()?,
    )?;
    Some((origin, nodes))
}

fn update_cache_protection_bucket(
    index: &mut CacheProtectionIndex,
    key: (Address, ResourceMemoryIntervalNode),
    borrow: BorrowId,
    insert: bool,
) {
    let bucket = index.get(&key).cloned().unwrap_or_default();
    let bucket = if insert {
        bucket.with_value(borrow)
    } else {
        bucket.without_value(&borrow)
    };
    *index = if bucket.is_empty() {
        index.without_key(&key)
    } else {
        index.with_inserted(key, bucket)
    };
}

fn update_cache_protection(
    data: &mut BorrowLedgerData,
    range: &MemoryRange,
    borrow: BorrowId,
    insert: bool,
) {
    // Charge one explicit backing-range update, as with the write-barrier
    // interval index. Its fixed 32-bit decomposition is bounded independently
    // of the ledger and does not enumerate the range's cells.
    crate::instrumentation::record_deterministic_work(1);
    let Some((origin, nodes)) = cache_protection_nodes(range) else {
        return;
    };
    for node in nodes {
        for ancestor in memory_interval_ancestors(&node) {
            update_cache_protection_bucket(
                &mut data.cache_memory_subtree,
                (origin.clone(), ancestor),
                borrow,
                insert,
            );
        }
        update_cache_protection_bucket(
            &mut data.cache_memory_index,
            (origin.clone(), node),
            borrow,
            insert,
        );
    }
}

fn automatic_borrow_blocks(range: &MemoryRange) -> impl Iterator<Item = &AddressBase> {
    let base = &range.base().base;
    let origin = &range.access_provenance().0.base;
    std::iter::once(base)
        .chain((origin != base).then_some(origin))
        .filter(|block| block.is_local_block() || matches!(block, AddressBase::Temporary(_)))
}

fn update_automatic_storage_borrows(
    index: &mut PersistentMap<AddressBase, PersistentMap<BorrowId, MemoryRange>>,
    range: &MemoryRange,
    borrow: BorrowId,
    insert: bool,
) {
    if range.has_identical_bound_terms() || memory_range_is_empty(range) {
        return;
    }
    for block in automatic_borrow_blocks(range) {
        let bucket = index.get(block).cloned().unwrap_or_default();
        let bucket = if insert {
            bucket.with_inserted(borrow, range.clone())
        } else {
            bucket.without_key(&borrow)
        };
        *index = if bucket.is_empty() {
            index.without_key(block)
        } else {
            index.with_inserted(block.clone(), bucket)
        };
    }
}

fn update_indexed_memory_range(
    data: &mut BorrowLedgerData,
    range: &MemoryRange,
    borrow: BorrowId,
    insert: bool,
) -> Result<(), BorrowRefusal> {
    update_automatic_storage_borrows(&mut data.automatic_storage_borrows, range, borrow, insert);
    update_cache_protection(data, range, borrow, insert);
    if ledger_interval_nodes(range).is_none() {
        return Ok(());
    }
    let index = update_active_memory_index(&data.active_memory_index, range, borrow, insert)?;
    let subtree = update_active_memory_subtree(&data.active_memory_subtree, range, borrow, insert)?;
    let nonlocal = if range.base().base.is_local_block() {
        data.active_nonlocal_indexed_ranges
    } else if insert {
        data.active_nonlocal_indexed_ranges
            .checked_add(1)
            .ok_or(BorrowRefusal::IdentitySpaceExhausted)?
    } else {
        data.active_nonlocal_indexed_ranges
            .checked_sub(1)
            .ok_or(BorrowRefusal::InvalidEvidence)?
    };
    data.active_memory_index = index;
    data.active_memory_subtree = subtree;
    data.active_nonlocal_indexed_ranges = nonlocal;
    Ok(())
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
struct BorrowLedgerStateId(u64);

impl BorrowLedgerStateId {
    fn fresh() -> Self {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
        Self(NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
    }
}

#[derive(Clone)]
pub(crate) struct BorrowLedger {
    storage: Arc<BorrowLedgerStorage>,
}

impl std::fmt::Debug for BorrowLedger {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("BorrowLedger")
            .field("state", &self.storage.state)
            .field("arena", &self.storage.data.arena)
            .finish_non_exhaustive()
    }
}

impl PartialEq for BorrowLedger {
    fn eq(&self, other: &Self) -> bool {
        self.storage.state == other.storage.state
    }
}

impl Eq for BorrowLedger {}

impl Hash for BorrowLedger {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.storage.state.hash(state);
    }
}

impl PartialOrd for BorrowLedger {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for BorrowLedger {
    fn cmp(&self, other: &Self) -> Ordering {
        self.storage.state.cmp(&other.storage.state)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum BorrowRefusalCategory {
    ProvenOverlap,
    SeparationUnproved,
    WrongHolder,
    WrongArena,
    WrongScope,
    ActiveDependency,
    StalePredecessor,
    Recovery,
    Lifetime,
    Unsupported,
    Missing,
    InvalidEvidence,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum BorrowRefusalOperation {
    Validate,
    Plan,
    Entry,
    Recovery,
    Transition,
    MemoryAccess,
}

/// Where the authority a borrow protects came from. A refusal names it so the
/// reader knows which declaration to look at: a contract's own `views`
/// clause, live local storage, an owner lent for a call, or a nested reborrow.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum BorrowOriginKind {
    LocalStorage,
    ContractInputView,
    LentOwner,
    Reborrow,
}

/// One bounded local subject for a refusal. A diagnostic may retain either
/// the selected resource fact or its concrete memory range, the one other
/// fact the refusal is a conflict with, and the small identity needed to
/// explain a borrow transition. It never retains a ledger, resource frame, or
/// transition history.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct BorrowRefusalSubject {
    resource: Option<ResourceFact>,
    /// Boxed for the same reason as `conflicting`: a refusal that names a
    /// range and a fact must stay within the bounded payload size.
    range: Option<Box<MemoryRange>>,
    /// The fact on the other side of a conflict: the resource a live borrow
    /// protects for a refused access, or the owned entry that already
    /// supports a contract input view at entry. Boxed so that naming both
    /// sides keeps the diagnostic within its bounded payload size.
    conflicting: Option<Box<ResourceFact>>,
    origin: Option<BorrowOriginKind>,
    borrow: Option<(u64, u64)>,
    scope: Option<(u64, u64)>,
    share: Option<(u64, u64)>,
    support: Option<(u64, u64)>,
}

impl BorrowRefusalSubject {
    fn none() -> Self {
        Self {
            resource: None,
            range: None,
            conflicting: None,
            origin: None,
            borrow: None,
            scope: None,
            share: None,
            support: None,
        }
    }

    /// The attempted range, the protected resource it overlaps, and the borrow
    /// that protects it: the D13 shape for a refused write, free, or
    /// reallocation.
    pub(crate) fn for_memory_conflict(
        attempted: MemoryRange,
        protected: ResourceFact,
        borrow: BorrowId,
        origin: BorrowOriginKind,
    ) -> Self {
        Self {
            range: Some(Box::new(attempted)),
            conflicting: Some(Box::new(protected)),
            origin: Some(origin),
            borrow: Some((borrow.arena, borrow.ordinal)),
            ..Self::none()
        }
    }

    pub(crate) fn for_conflicting_resources(
        resource: ResourceFact,
        conflicting: ResourceFact,
    ) -> Self {
        Self {
            resource: Some(resource),
            conflicting: Some(Box::new(conflicting)),
            ..Self::none()
        }
    }

    pub(crate) fn for_write_and_view(write: MemoryRange, viewed: MemoryRange) -> Self {
        Self {
            range: Some(Box::new(write)),
            conflicting: Some(Box::new(ResourceFact::view_memory(viewed))),
            ..Self::none()
        }
    }

    /// A contract input view and the owned entry in the same contract that
    /// already supports it.
    pub(crate) fn for_supported_view(
        viewed: ResourceFact,
        owner: ResourceFact,
        support: ResourceOccurrenceId,
    ) -> Self {
        Self {
            resource: Some(viewed),
            conflicting: Some(Box::new(owner)),
            support: Some((support.arena(), support.ordinal())),
            ..Self::none()
        }
    }

    fn resource(resource: ResourceFact) -> Self {
        Self {
            resource: Some(resource),
            ..Self::none()
        }
    }

    pub(crate) fn for_resource(resource: ResourceFact) -> Self {
        Self::resource(resource)
    }
    #[cfg(test)]
    pub(crate) fn for_range(range: MemoryRange) -> Self {
        Self {
            range: Some(Box::new(range)),
            ..Self::none()
        }
    }

    pub(crate) fn with_support_id(support: ResourceOccurrenceId) -> Self {
        Self {
            support: Some((support.arena(), support.ordinal())),
            ..Self::none()
        }
    }

    pub fn resource_fact(&self) -> Option<&ResourceFact> {
        self.resource.as_ref()
    }

    pub fn memory_range(&self) -> Option<&MemoryRange> {
        self.range.as_deref()
    }

    pub fn conflicting_resource_fact(&self) -> Option<&ResourceFact> {
        self.conflicting.as_deref()
    }

    pub fn origin(&self) -> Option<BorrowOriginKind> {
        self.origin
    }

    pub fn borrow_id(&self) -> Option<(u64, u64)> {
        self.borrow
    }

    pub fn scope_id(&self) -> Option<(u64, u64)> {
        self.scope
    }

    pub fn share_id(&self) -> Option<(u64, u64)> {
        self.share
    }

    pub fn support_id(&self) -> Option<(u64, u64)> {
        self.support
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum BorrowOverlapStatus {
    NotApplicable,
    ProvenOverlap,
    SeparationUnproved,
}

/// Compact, bounded semantic payload for a rejected borrow operation. It is
/// deliberately retains at most one selected subject; callers must never
/// format a ledger or resource frame to explain a refusal.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct BorrowRefusalDiagnostic {
    pub(crate) refusal: BorrowRefusal,
    pub(crate) category: BorrowRefusalCategory,
    pub(crate) operation: BorrowRefusalOperation,
    pub(crate) subject: BorrowRefusalSubject,
    pub(crate) overlap: BorrowOverlapStatus,
    pub(crate) source_clause: Option<u32>,
    pub(crate) source_step: Option<u32>,
}

impl BorrowRefusalDiagnostic {
    pub fn category(&self) -> BorrowRefusalCategory {
        self.category
    }

    pub fn operation(&self) -> BorrowRefusalOperation {
        self.operation
    }

    pub fn overlap(&self) -> BorrowOverlapStatus {
        self.overlap
    }

    pub fn subject(&self) -> BorrowRefusalSubject {
        self.subject.clone()
    }

    /// The source clause and step are populated by callers that have source
    /// origin at the point where the kernel refusal is surfaced. They are
    /// intentionally numeric and optional so diagnostics cannot retain source
    /// text or an unbounded proof trace.
    pub fn source_clause(&self) -> Option<u32> {
        self.source_clause
    }

    pub fn source_step(&self) -> Option<u32> {
        self.source_step
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(crate) enum BorrowRefusal {
    NotOwnership,
    WrongArena,
    MissingBorrow,
    MissingScope,
    MissingShare,
    WrongHolder,
    WrongScope,
    ScopeEnded,
    ScopeStillActive,
    ShareStillSplit,
    NotSiblings,
    AlreadyRecovered,
    StalePredecessor,
    InvalidEvidence,
    UnsupportedResource,
    UnsupportedPartition,
    ActiveDependency,
    MissingBacking,
    MissingBorrowBinding,
    IdentitySpaceExhausted,
}

/// A refusal's reason as a sentence fragment, for a kernel message that has
/// no subject to name. A refusal with one goes through
/// [`BorrowRefusal::diagnostic_with_subject`] and the surface renderer instead.
impl std::fmt::Display for BorrowRefusal {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(match self {
            Self::NotOwnership => "the lent resource is not an ownership fact",
            Self::WrongArena => "the borrow evidence belongs to a different authority arena",
            Self::MissingBorrow => "the borrow is not recorded in the ledger",
            Self::MissingScope => "the borrow scope is not recorded in the ledger",
            Self::MissingShare => "the borrow share is not recorded in the ledger",
            Self::WrongHolder => "the borrow evidence names the wrong participant",
            Self::WrongScope => "the borrow evidence names the wrong scope",
            Self::ScopeEnded => "the borrow scope has already ended",
            Self::ScopeStillActive => "the borrow scope is still active",
            Self::ShareStillSplit => "the borrow share is still split",
            Self::NotSiblings => "the borrow shares are not siblings",
            Self::AlreadyRecovered => "the borrow was already recovered",
            Self::StalePredecessor => "the borrow evidence uses a stale predecessor state",
            Self::InvalidEvidence => "the borrow evidence is invalid",
            Self::UnsupportedResource => "this resource shape is outside stable-view support",
            Self::UnsupportedPartition => {
                "the verifier could not prove the access separate from the live borrowed footprint"
            }
            Self::ActiveDependency => "the access overlaps a live borrowed footprint",
            Self::MissingBacking => "the required borrow backing is missing",
            Self::MissingBorrowBinding => "the required borrow binding is missing",
            Self::IdentitySpaceExhausted => "the borrow identity space is exhausted",
        })
    }
}

impl BorrowRefusal {
    pub(crate) fn diagnostic(self, operation: BorrowRefusalOperation) -> BorrowRefusalDiagnostic {
        self.diagnostic_with_subject(operation, BorrowRefusalSubject::none())
    }

    pub(crate) fn diagnostic_with_subject(
        self,
        operation: BorrowRefusalOperation,
        selected_subject: BorrowRefusalSubject,
    ) -> BorrowRefusalDiagnostic {
        let (category, default_subject, overlap) = match self {
            Self::ActiveDependency => (
                BorrowRefusalCategory::ActiveDependency,
                BorrowRefusalSubject::none(),
                BorrowOverlapStatus::ProvenOverlap,
            ),
            Self::UnsupportedPartition => (
                BorrowRefusalCategory::SeparationUnproved,
                BorrowRefusalSubject::none(),
                BorrowOverlapStatus::SeparationUnproved,
            ),
            Self::WrongHolder => (
                BorrowRefusalCategory::WrongHolder,
                BorrowRefusalSubject::none(),
                BorrowOverlapStatus::NotApplicable,
            ),
            Self::WrongArena => (
                BorrowRefusalCategory::WrongArena,
                BorrowRefusalSubject::none(),
                BorrowOverlapStatus::NotApplicable,
            ),
            Self::WrongScope | Self::MissingScope => (
                BorrowRefusalCategory::WrongScope,
                BorrowRefusalSubject::none(),
                BorrowOverlapStatus::NotApplicable,
            ),
            Self::StalePredecessor => (
                BorrowRefusalCategory::StalePredecessor,
                BorrowRefusalSubject::none(),
                BorrowOverlapStatus::NotApplicable,
            ),
            Self::AlreadyRecovered | Self::ShareStillSplit => (
                BorrowRefusalCategory::Recovery,
                BorrowRefusalSubject::none(),
                BorrowOverlapStatus::NotApplicable,
            ),
            Self::ScopeEnded | Self::ScopeStillActive => (
                BorrowRefusalCategory::Lifetime,
                BorrowRefusalSubject::none(),
                BorrowOverlapStatus::NotApplicable,
            ),
            Self::UnsupportedResource | Self::IdentitySpaceExhausted => (
                BorrowRefusalCategory::Unsupported,
                BorrowRefusalSubject::none(),
                BorrowOverlapStatus::NotApplicable,
            ),
            Self::MissingBorrow
            | Self::MissingShare
            | Self::MissingBacking
            | Self::MissingBorrowBinding => (
                BorrowRefusalCategory::Missing,
                BorrowRefusalSubject::none(),
                BorrowOverlapStatus::NotApplicable,
            ),
            Self::InvalidEvidence | Self::NotOwnership | Self::NotSiblings => {
                let category = match operation {
                    BorrowRefusalOperation::Recovery => BorrowRefusalCategory::Recovery,
                    _ => BorrowRefusalCategory::InvalidEvidence,
                };
                (
                    category,
                    BorrowRefusalSubject::none(),
                    BorrowOverlapStatus::NotApplicable,
                )
            }
        };
        BorrowRefusalDiagnostic {
            refusal: self,
            category,
            operation,
            subject: if selected_subject.resource.is_some()
                || selected_subject.range.is_some()
                || selected_subject.conflicting.is_some()
                || selected_subject.borrow.is_some()
                || selected_subject.scope.is_some()
                || selected_subject.share.is_some()
                || selected_subject.support.is_some()
            {
                selected_subject
            } else {
                default_subject
            },
            overlap,
            source_clause: None,
            source_step: None,
        }
    }

    pub(crate) fn proven_overlap_diagnostic(
        self,
        operation: BorrowRefusalOperation,
        subject: BorrowRefusalSubject,
    ) -> BorrowRefusalDiagnostic {
        let mut diagnostic = self.diagnostic_with_subject(operation, subject);
        diagnostic.category = BorrowRefusalCategory::ProvenOverlap;
        diagnostic.overlap = BorrowOverlapStatus::ProvenOverlap;
        diagnostic
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum BorrowTransitionEvidence {
    OpenExclusiveCall(ExclusiveCallBinding),
    ReturnExclusiveCall {
        binding: ExclusiveCallBinding,
        holder: BorrowParticipantId,
    },
    Lend {
        lender: BorrowParticipantId,
        borrower: BorrowParticipantId,
        support: ResourceOccurrenceId,
        escrow: ResourceFact,
        scope: BorrowScopeId,
        borrow: BorrowId,
        root: BorrowShareId,
    },
    LendComposite {
        lender: BorrowParticipantId,
        borrower: BorrowParticipantId,
        support: ResourceOccurrenceId,
        support_fact: ResourceFact,
        escrow: ResourceFact,
        backing: Vec<ResourceFact>,
        adapted: Vec<ResourceFact>,
        scope: BorrowScopeId,
        borrow: BorrowId,
        root: BorrowShareId,
    },
    BorrowedMutexUseRoot {
        holder: BorrowParticipantId,
        support: ResourceOccurrenceId,
        mutex: super::Address,
        protected: Option<ResourceDescription>,
        initialization: super::mutexes::MutexInitializationId,
        scope: BorrowScopeId,
        borrow: BorrowId,
        root: BorrowShareId,
    },
    BorrowedRoot {
        local: Option<(BorrowParticipantId, LocalViewBacking)>,
        holder: BorrowParticipantId,
        support: ResourceOccurrenceId,
        viewed: ResourceFact,
        backing: Vec<ResourceFact>,
        scope: BorrowScopeId,
        borrow: BorrowId,
        root: BorrowShareId,
    },
    Reborrow {
        parent: ReborrowBinding,
        lender: BorrowParticipantId,
        borrower: BorrowParticipantId,
        scope: BorrowScopeId,
        borrow: BorrowId,
        root: BorrowShareId,
    },
    Split {
        share: BorrowShareId,
        holder: BorrowParticipantId,
        left_holder: BorrowParticipantId,
        right_holder: BorrowParticipantId,
        left: BorrowShareId,
        right: BorrowShareId,
    },
    Transfer {
        share: BorrowShareId,
        from: BorrowParticipantId,
        to: BorrowParticipantId,
    },
    Join {
        left: BorrowShareId,
        right: BorrowShareId,
        holder: BorrowParticipantId,
    },
    Hold {
        binding: BorrowAuthorityBinding,
        holder: BorrowParticipantId,
        hold: BorrowHoldId,
    },
    Release {
        hold: BorrowHoldId,
        scope: BorrowScopeId,
        holder: BorrowParticipantId,
    },
    End {
        scope: BorrowScopeId,
        holder: BorrowParticipantId,
    },
    Recover {
        borrow: BorrowId,
        holder: BorrowParticipantId,
    },
}

/// Kernel-issued evidence for one exact ledger transition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedBorrowTransition {
    before_state: BorrowLedgerStateId,
    after_state: BorrowLedgerStateId,
    checked_after_state: BorrowLedgerStateId,
    evidence: BorrowTransitionEvidence,
    /// A structural seal over the bounded operation payload. A second opaque
    /// copy avoids probabilistic hashing and avoids comparing whole ledgers.
    checked_evidence: BorrowTransitionEvidence,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct BorrowOpening {
    pub(crate) scope: BorrowScopeId,
    pub(crate) borrow: BorrowId,
    pub(crate) root_share: BorrowShareId,
    pub(crate) description: StableViewDescription,
    pub(crate) transition: CheckedBorrowTransition,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PlannedStableView {
    pub(crate) requirement: CheckedResourceFact,
    pub(crate) support: ResourceOccurrenceId,
    pub(crate) borrow: BorrowId,
    pub(crate) scope: BorrowScopeId,
    pub(crate) share: BorrowShareId,
    pub(crate) description: StableViewDescription,
}

/// A definition-checked primitive frontier for one folded composite head.
/// Construction is intentionally restricted to the kernel's expansion
/// boundary; the ledger never accepts an untyped list of alleged backing
/// resources.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CompositeBorrowBacking {
    support: ResourceOccurrenceId,
    head: ResourceFact,
    pieces: Vec<ResourceFact>,
    /// Extra viewed composite descriptions this borrow permits beside its own
    /// head: the owned-interface-to-viewed-implementation adapter, where the
    /// caller escrows `head` and the callee's clause names a different
    /// composite whose checked frontier `pieces` already covers.
    adapted: Vec<ResourceFact>,
    /// What recovery hands back instead of `head`. Empty for an ordinary
    /// lend, where the escrowed head is the restoration recipe; the exact
    /// owned facts the planner consumed when the head itself was
    /// materialized for the call.
    restored: Vec<ResourceFact>,
}

/// Definition-checked primitive footprint for an externally supplied folded
/// view. The surface initializer is the only producer; the transition stores
/// the checked pieces so later rechecks need no definition lookup. Recursive
/// children are deliberately excluded until the ledger has an opaque
/// capability that protects their complete footprint.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct BorrowedContractInputBacking {
    support: ResourceOccurrenceId,
    head: ResourceFact,
    pieces: Vec<ResourceFact>,
}

/// A definition-checked one-level expansion of one viewed composite: the
/// head a borrow already permits, and the only children a projection of that
/// head may add to it. Construction is restricted to the kernel's expansion
/// boundary, exactly like the two backings above, so `project` re-checks the
/// containment premise itself instead of trusting the caller's child list
/// (D2 law 10).
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CompositeProjectionEvidence {
    head: ResourceFact,
    children: Vec<ResourceFact>,
}

impl CompositeProjectionEvidence {
    pub(crate) fn from_checked_expansion(
        head: ResourceFact,
        children: Vec<ResourceFact>,
    ) -> Option<Self> {
        // A projection is read-only authority derived from a viewed
        // composite, so the head is a composite view and every admissible
        // child is a view. An exclusive instance cannot be viewed (D12).
        (head.is_view()
            && matches!(head.resource(), Resource::Composite { .. })
            && children
                .iter()
                .all(|child| child.is_view() && !matches!(child.resource(), Resource::Instance(_))))
        .then_some(Self { head, children })
    }

    fn contains_child(&self, child: &ResourceFact) -> bool {
        // Evidence-local structural entailment has no ambient premises.
        let assumptions = &PureFactContext::default();
        self.children.iter().any(|piece| {
            piece == child
                || ResourceContext::new_with_equalities(assumptions)
                    .unchecked_with_fact(piece.clone())
                    .satisfies_fact(child, assumptions)
        })
    }
}

impl BorrowedContractInputBacking {
    pub(crate) fn from_checked_expansion(
        support: ResourceOccurrenceId,
        head: ResourceFact,
        pieces: Vec<ResourceFact>,
    ) -> Option<Self> {
        // A nested composite child is a read-only description under the
        // same borrow with no byte backing of its own: the head's escrow, or
        // the contract's partition at a root, protects everything under it.
        // An exclusive instance cannot be viewed (D12).
        (head.is_view()
            && matches!(head.resource(), Resource::Composite { .. })
            && pieces
                .iter()
                .all(|piece| piece.is_view() && !matches!(piece.resource(), Resource::Instance(_))))
        .then_some(Self {
            support,
            head,
            pieces,
        })
    }
}

impl CompositeBorrowBacking {
    /// The ordinary same-composite lend: the caller owns the very composite
    /// the callee views, so the escrowed head is also the only description
    /// the borrow permits and the exact restoration recipe.
    #[cfg(test)]
    pub(crate) fn from_checked_expansion(
        support: ResourceOccurrenceId,
        head: ResourceFact,
        pieces: Vec<ResourceFact>,
    ) -> Option<Self> {
        Self::from_checked_adapter(support, head, pieces, Vec::new(), Vec::new())
    }

    /// The adapter form (docs/internals/stable-views.md). `adapted` are the viewed
    /// composite descriptions this borrow permits beside its own head, and
    /// `restored` are the owned facts recovery hands back in place of the
    /// head. Both are empty for an ordinary same-composite lend, which is
    /// what the test-only `CompositeBorrowBacking::from_checked_expansion`
    /// builds.
    pub(crate) fn from_checked_adapter(
        support: ResourceOccurrenceId,
        head: ResourceFact,
        pieces: Vec<ResourceFact>,
        adapted: Vec<ResourceFact>,
        restored: Vec<ResourceFact>,
    ) -> Option<Self> {
        // A nested composite child stays folded inside the escrowed head; it
        // enters the borrow as a permitted description with no byte backing.
        // So does a viewed piece of a borrowing composite: the head packages
        // a description its hold keeps stable, and there is no owner here to
        // escrow for it. An exclusive instance cannot be viewed (D12).
        (head.is_own()
            && matches!(head.resource(), Resource::Composite { .. })
            && pieces
                .iter()
                .all(|piece| !matches!(piece.resource(), Resource::Instance(_)))
            // An adapted description is read-only authority over the same
            // escrow, so it is a composite view; it never names an exclusive
            // instance (D12) and never carries ownership.
            && adapted.iter().all(|description| {
                description.is_view() && matches!(description.resource(), Resource::Composite { .. })
            })
            // A restoration is what the caller gets back, so it is owned
            // authority. An instance is not restorable this way.
            && restored.iter().all(|fact| {
                fact.is_own() && !matches!(fact.resource(), Resource::Instance(_))
            }))
        .then_some(Self {
            support,
            head,
            pieces,
            adapted,
            restored,
        })
    }
}

/// Checked backing for a view of live automatic storage. Retain the memory
/// state whose allocation bounds and lifetime were checked. The borrow ledger
/// enforces the lifetime restriction; fields are private to this module.
#[derive(Clone, Debug, Eq, PartialEq)]
struct LocalViewBacking {
    memory: super::SymbolicMemory,
    viewed: ResourceFact,
    block: AddressBase,
}

impl LocalViewBacking {
    fn check(
        memory: &super::SymbolicMemory,
        viewed: &ResourceFact,
        assumptions: &PureFactContext,
    ) -> Option<Self> {
        let range = viewed.memory_range()?;
        if !viewed.is_view()
            || !range.base().base.is_local_block()
            || !memory.has_block(&range.base().base)
            || memory.is_ended_local_address(range.base())
        {
            return None;
        }
        let bytes = memory.block_size(&range.base().base)?.clone();
        let entire = MemoryRange::new_with_element_width(
            range.base().with_offset(super::AddressOffset::constant(0)),
            0.into(),
            bytes,
            1,
        );
        if !memory_range_is_proven_empty(range, assumptions)
            && ((range.typed_carrier
                && !assumptions.access_provenance_matches_range(
                    range.access_provenance(),
                    range,
                    &entire,
                ))
                || !memory_range_covers(&entire, range, assumptions))
        {
            return None;
        }
        Some(Self {
            memory: memory.clone(),
            viewed: viewed.clone(),
            block: range.base().base.clone(),
        })
    }

    fn check_admission(
        &self,
        ledger: &BorrowLedger,
        assumptions: &PureFactContext,
    ) -> Result<(), StableViewPlanError> {
        #[cfg(test)]
        let _fast = crate::kernel::search::FastOperationScope::enter("local borrow admission");
        crate::instrumentation::record_deterministic_work(1);
        let range = self.viewed.memory_range().expect("checked local view");
        let Some(goal) = ledger.memory_access_requirement(range) else {
            return Ok(());
        };
        let data = &ledger.storage.data;
        let origin = Address::new(self.block.clone(), super::AddressOffset::constant(0));
        let has_possible_symbolic_overlap =
            data.automatic_storage_borrows.contains_key(&self.block)
                && !data.unindexed_memory.is_empty();
        if !has_possible_symbolic_overlap
            && !assumptions
                .equality_graph
                .admitted
                .pointer_alias_endpoints_by_object
                .contains_key(&origin)
        {
            match ledger.first_active_memory_overlap(range) {
                Ok(None) => return Ok(()),
                Ok(Some(_)) => return Err(BorrowRefusal::ActiveDependency.into()),
                Err(BorrowRefusal::UnsupportedPartition) => {}
                Err(error) => return Err(error.into()),
            }
        }
        if assumptions.proves_exact(&goal) {
            Ok(())
        } else {
            Err(StableViewPlanError::UnestablishedLocalSeparation(Box::new(
                goal,
            )))
        }
    }
}

/// One body-independent partition of a call's resource requirements.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct StableViewTransferPlan {
    pub(crate) caller_resources_after_requirements: ResourceContext,
    pub(crate) callee_resources: ResourceContext,
    pub(crate) transferred_ownership: Vec<CheckedResourceFact>,
    exclusive_call: Option<ExclusiveCallBinding>,
    /// Caller spellings for transferred ownership. A partial memory borrow
    /// retains its supplier's carrier on only the requested slice; it never
    /// returns the supplier's larger footprint.
    pub(crate) canonical_transferred_ownership: Vec<Option<ResourceFact>>,
    /// Selected single source for each transferred ownership clause, in the
    /// same order. Joins and mutex-use transitions have no single source.
    pub(crate) transferred_ownership_sources: Vec<Option<ResourceOccurrenceId>>,
    pub(crate) stable_views: Vec<PlannedStableView>,
    pub(crate) memory_effects: Vec<MemoryRange>,
    /// The owned occurrence each reserved requirement in
    /// `transferred_ownership` was taken out of. This is the reservation support the
    /// call-site effect check reads: a valid resource context is a partition,
    /// so an effect reserved from one owned occurrence and a view lent from a
    /// different one are bytewise disjoint by construction, and only an
    /// effect and a view drawn from the same occurrence still need an
    /// arithmetic separation proof (step 4, D8). A composite requirement is
    /// recorded here too, since the effects projected from it are the bytes
    /// of that one occurrence.
    pub(crate) reserved_ownership_supports: Vec<(ResourceFact, ResourceOccurrenceId)>,
    pub(crate) ledger: BorrowLedger,
    pub(crate) entry_transitions: Vec<CheckedBorrowTransition>,
    pub(crate) mutex_uses: Vec<mutex_calls::MutexUseCallTransfer>,
    pub(crate) mutex_use_requirements: BTreeMap<ResourceFact, ResourceFact>,
    callee_view_bindings: BorrowBindings,
    parent_view_bindings: BorrowBindings,
    parent_ledger: BorrowLedger,
    caller: BorrowParticipantId,
    callee: BorrowParticipantId,
    borrow_roots: Vec<(
        BorrowScopeId,
        BorrowId,
        BorrowShareId,
        ResourceOccurrenceId,
        bool,
    )>,
    /// The owned facts this plan escrowed and will hand back at recovery.
    /// A lend empties them out of the caller residual, so a check that reads
    /// the residual alone would not see what the caller still holds across
    /// the call.
    escrowed_owners: Vec<ResourceFact>,
    /// The hold bindings of escrowed borrowing composites, by selected occurrence.
    /// The head leaves the caller residual for the call, but its hold stays
    /// in the ledger, and recovery hands the binding back to the restored
    /// head (step 7).
    escrowed_holds: BTreeMap<ResourceOccurrenceId, BorrowBinding>,
    /// Owned requirements whose caller occurrence carried a hold binding: the
    /// composite went to the callee together with its borrow. Recovery
    /// re-binds it if the callee returned it and releases the hold if the
    /// callee consumed it (step 7).
    pub(crate) transferred_holds: Vec<TransferredHold>,
    /// For a view lent as a child of the caller's own binding: that parent
    /// binding, which an escaping borrow holds after the child ends.
    pub(crate) rebound_parents: BTreeMap<BorrowId, BorrowBinding>,
    /// Reborrows whose parent share was split for a suspended worker.
    suspended_split_reborrows: BTreeMap<BorrowId, (ResourceOccurrenceId, BorrowShareId)>,
    /// Implicit stack roots retained by the parent while modeled workers read.
    suspended_local_parents: BTreeMap<ResourceFact, BorrowBinding>,
    suspended_local_reborrows: BTreeMap<BorrowId, (ResourceFact, BorrowShareId)>,
    /// For an adapter lend whose escrowed head was materialized for the call
    /// out of owned facts the caller already held: exactly those facts, which
    /// recovery hands back in place of the head (docs/internals/stable-views.md). The
    /// escrow stays the head in the ledger, so the borrow still protects the
    /// whole frontier; only what the caller gets back differs.
    adapter_restorations: BTreeMap<BorrowId, Vec<RecoveredEscrow>>,
    protected_escrows: BTreeMap<ResourceOccurrenceId, RecoveredEscrow>,
}

/// Ownership emitted by a checked ledger recovery, retaining the actual
/// occurrence and its existing hold. Only the borrow producer can issue it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct RecoveredEscrow {
    fact: ResourceFact,
    occurrence: ResourceOccurrenceId,
    // Retained adapter ancestry, not a premise for recovery to rediscover.
    #[allow(dead_code)]
    source: ResourceOccurrenceId,
    binding: Option<BorrowBinding>,
    frontier: Arc<Vec<ResourceFact>>,
}

impl RecoveredEscrow {
    fn root(
        fact: ResourceFact,
        source: ResourceOccurrenceId,
        binding: Option<BorrowBinding>,
    ) -> Self {
        Self {
            frontier: Arc::new(vec![fact.clone()]),
            fact,
            occurrence: source,
            source,
            binding,
        }
    }

    fn from_borrow(
        ledger: &BorrowLedger,
        borrow: BorrowId,
        fact: ResourceFact,
        source: ResourceOccurrenceId,
        binding: Option<BorrowBinding>,
    ) -> Self {
        Self {
            frontier: ledger
                .storage
                .data
                .borrows
                .get(&borrow)
                .expect("checked borrow recovery")
                .restoration_frontier
                .clone(),
            fact,
            occurrence: source,
            source,
            binding,
        }
    }

    fn materialized(source: ResourceOccurrenceId, facts: &[ResourceFact]) -> Vec<Self> {
        let (_, emitted) =
            ResourceContext::new().unchecked_with_facts_and_occurrences(facts.iter().cloned());
        emitted
            .into_iter()
            .map(|(fact, occurrence)| Self {
                frontier: Arc::new(vec![fact.clone()]),
                fact,
                occurrence,
                source,
                binding: None,
            })
            .collect()
    }

    fn emitted(fact: ResourceFact) -> Self {
        let (_, mut emitted) = ResourceContext::new().unchecked_with_facts_and_occurrences([fact]);
        let (fact, occurrence) = emitted.pop().expect("one checked restoration");
        Self::root(fact, occurrence, None)
    }

    pub(crate) fn fact(&self) -> &ResourceFact {
        &self.fact
    }
    pub(crate) fn occurrence(&self) -> ResourceOccurrenceId {
        self.occurrence
    }
    pub(crate) fn binding(&self) -> Option<&BorrowBinding> {
        self.binding.as_ref()
    }
}

/// The exact output occurrence that keeps a borrow active after the call.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct EscapingBorrow {
    pub(crate) head: ResourceFact,
    pub(crate) occurrence: ResourceOccurrenceId,
    /// The checked input requirement for this escaping borrow.
    /// A reborrow uses the parent binding's own permission instead.
    pub(crate) root_permission: ResourceFact,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct TransferredHold {
    pub(crate) section_index: Option<usize>,
    pub(crate) occurrence: ResourceOccurrenceId,
    pub(crate) binding: BorrowBinding,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct EscapedHold {
    pub(crate) head: ResourceFact,
    pub(crate) occurrence: ResourceOccurrenceId,
    pub(crate) binding: BorrowBinding,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct StableViewRecovery {
    pub(crate) ledger: BorrowLedger,
    pub(crate) terminal_ledger: BorrowLedger,
    /// The canonical predecessor on which escaped composite holds are added.
    pub(crate) hold_base_ledger: BorrowLedger,
    /// Exact hold transitions after the terminal recovery path is selected.
    pub(crate) hold_transitions: Vec<CheckedBorrowTransition>,
    pub(crate) resources: ResourceContext,
    restorations: Vec<RecoveredEscrow>,
    pub(crate) recovered_hold_occurrences: Vec<(ResourceOccurrenceId, BorrowBinding)>,
    protected_escrows: BTreeMap<ResourceOccurrenceId, RecoveredEscrow>,
    pub(crate) mutex_authority_updates: Vec<mutex_calls::MutexAuthorityUpdate>,
    /// The holds this call's produced borrowing composites now carry.
    pub(crate) escaped_holds: Vec<EscapedHold>,
    pub(crate) view_bindings: BorrowBindings,
    /// A completed local reader either advances its parent's share or closes
    /// the implicit root after the final sibling returns.
    pub(crate) local_view_updates: BTreeMap<ResourceFact, Option<BorrowBinding>>,
    pub(crate) transitions: Vec<CheckedBorrowTransition>,
}

impl StableViewRecovery {
    pub(in crate::kernel) fn restore_returned_escrows(
        &self,
        mut resources: ResourceContext,
        boundary: &crate::kernel::functions::EscrowRecoveryBoundary,
        assumptions: &PureFactContext,
    ) -> Result<(ResourceContext, Vec<(ResourceOccurrenceId, BorrowBinding)>), super::RuntimeError>
    {
        #[cfg(test)]
        let _fast = crate::kernel::search::FastOperationScope::enter("escrow return restoration");
        self.check_escrow_boundary(&resources, boundary, assumptions)?;
        let mut bindings = Vec::new();
        for member in &self.restorations {
            resources = resources
                .restore_checked_escrow(member, assumptions)
                .map_err(super::functions::resource_context_runtime_error)?;
            if let Some(binding) = member.binding() {
                bindings.push((member.occurrence(), binding.clone()));
            }
        }
        Ok((resources, bindings))
    }

    fn check_escrow_boundary(
        &self,
        resources: &ResourceContext,
        boundary: &crate::kernel::functions::EscrowRecoveryBoundary,
        assumptions: &PureFactContext,
    ) -> Result<(), super::RuntimeError> {
        if boundary.is_framed() {
            return Ok(());
        }
        let mut protected = ResourceContext::new_with_equalities(assumptions);
        let mut opaque = false;
        let members = self.protected_escrows.values().chain(
            self.restorations
                .iter()
                .filter(|member| !self.protected_escrows.contains_key(&member.occurrence())),
        );
        for member in members {
            opaque |= member.frontier.iter().any(|fact| {
                fact.is_own()
                    && matches!(
                        fact.resource(),
                        Resource::Composite { .. }
                            | Resource::Instance(_)
                            | Resource::Footprint(_)
                            | Resource::Parameter(_)
                            | Resource::Star(_)
                            | Resource::Iterated(_)
                    )
            });
            protected = protected.unchecked_with_facts(member.frontier.iter().cloned());
        }
        boundary.admit(&protected, opaque, resources, assumptions)
    }
}

/// Checked evidence for one complete stable-view call transition.
///
/// The entry and recovery lists are bounded by the scopes and shares created
/// by this call.  They are retained separately from the resulting ledger
/// roots so artifact reuse cannot treat an equal final state as proof that a
/// different predecessor or transition history was valid.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedBorrowCallEvidence {
    pub(crate) entry: StableViewTransferPlan,
    pub(crate) recovered_ledger: BorrowLedger,
    pub(crate) recovery_terminal_ledger: BorrowLedger,
    pub(crate) recovery_transitions: Vec<CheckedBorrowTransition>,
    /// Holds are applied to either the exact caller predecessor or the
    /// terminal recovery successor, and retain their own checked identities.
    pub(crate) recovery_hold_base: BorrowLedger,
    pub(crate) recovery_hold_transitions: Vec<CheckedBorrowTransition>,
}

/// The part of a call-evidence trace that is needed by the artifact boundary.
///
/// Call evidence is checked when it enters the persistent trace.  Keeping the
/// resulting outer-state index beside the trace means a later artifact check
/// can ask for the one caller root it owns instead of materializing and
/// rechecking every completed call on the path.  The maps are persistent so a
/// branch or a repeated call copies only the update path.
#[derive(Clone)]
struct CheckedBorrowCallEvidenceSummary {
    valid: bool,
    recovered_by_caller: PersistentMap<(u64, BorrowParticipantId), BorrowLedger>,
    last_pristine_recovered: Option<(BorrowParticipantId, BorrowLedger)>,
    chain_origin: Option<(u64, BorrowParticipantId)>,
    last_recovered: Option<(BorrowParticipantId, BorrowLedger)>,
}

impl Default for CheckedBorrowCallEvidenceSummary {
    fn default() -> Self {
        Self {
            valid: true,
            recovered_by_caller: PersistentMap::default(),
            last_pristine_recovered: None,
            chain_origin: None,
            last_recovered: None,
        }
    }
}

impl CheckedBorrowCallEvidenceSummary {
    fn append(&self, evidence: &CheckedBorrowCallEvidence) -> CheckedBorrowCallEvidenceSummary {
        let caller_ledger = evidence.entry.caller_ledger();
        let caller_participant = evidence.entry.caller_participant();
        let valid = self.valid
            && evidence
                .recheck(
                    caller_ledger,
                    Some(caller_participant),
                    &evidence.entry.ledger,
                    Some(evidence.entry.callee_participant()),
                )
                .is_ok();
        let key = (caller_ledger.state_identity(), caller_participant);
        let continues_chain = self
            .last_recovered
            .as_ref()
            .is_some_and(|(participant, ledger)| {
                *participant == caller_participant && ledger == caller_ledger
            });
        let chain_origin = if continues_chain {
            self.chain_origin.unwrap_or(key)
        } else {
            key
        };
        let recovered_by_caller = self
            .recovered_by_caller
            .with_inserted(key, evidence.recovered_ledger.clone())
            .with_inserted(chain_origin, evidence.recovered_ledger.clone());
        let continues_pristine_chain =
            self.last_pristine_recovered
                .as_ref()
                .is_some_and(|(participant, ledger)| {
                    *participant == caller_participant && ledger == caller_ledger
                });
        let last_pristine_recovered = if caller_ledger.is_pristine() || continues_pristine_chain {
            Some((caller_participant, evidence.recovered_ledger.clone()))
        } else {
            self.last_pristine_recovered.clone()
        };
        CheckedBorrowCallEvidenceSummary {
            valid,
            recovered_by_caller,
            last_pristine_recovered,
            chain_origin: Some(chain_origin),
            last_recovered: Some((caller_participant, evidence.recovered_ledger.clone())),
        }
    }
}

#[derive(Clone)]
enum CheckedBorrowCallEvidenceSequenceNode {
    Empty,
    Append {
        prefix: Arc<CheckedBorrowCallEvidenceSequenceNode>,
        evidence: Arc<CheckedBorrowCallEvidence>,
    },
}

#[derive(Clone)]
pub(crate) struct CheckedBorrowCallEvidenceSequence {
    node: Arc<CheckedBorrowCallEvidenceSequenceNode>,
    len: usize,
    summary: Arc<CheckedBorrowCallEvidenceSummary>,
}

pub(crate) fn empty_checked_borrow_evidence_sequence() -> CheckedBorrowCallEvidenceSequence {
    CheckedBorrowCallEvidenceSequence {
        node: Arc::new(CheckedBorrowCallEvidenceSequenceNode::Empty),
        len: 0,
        summary: Arc::new(CheckedBorrowCallEvidenceSummary::default()),
    }
}

pub(crate) fn append_checked_borrow_evidence(
    sequence: &CheckedBorrowCallEvidenceSequence,
    evidence: Option<Arc<CheckedBorrowCallEvidence>>,
) -> CheckedBorrowCallEvidenceSequence {
    let Some(evidence) = evidence else {
        return sequence.clone();
    };
    let summary = Arc::new(sequence.summary.append(&evidence));
    CheckedBorrowCallEvidenceSequence {
        node: Arc::new(CheckedBorrowCallEvidenceSequenceNode::Append {
            prefix: sequence.node.clone(),
            evidence,
        }),
        len: sequence.len + 1,
        summary,
    }
}

pub(crate) fn concat_checked_borrow_evidence(
    prefix: &CheckedBorrowCallEvidenceSequence,
    suffix: &CheckedBorrowCallEvidenceSequence,
) -> CheckedBorrowCallEvidenceSequence {
    if prefix.is_empty() {
        return suffix.clone();
    }
    if suffix.is_empty() {
        return prefix.clone();
    }
    suffix
        .to_vec()
        .into_iter()
        .fold(prefix.clone(), |sequence, evidence| {
            append_checked_borrow_evidence(&sequence, Some(evidence))
        })
}

impl CheckedBorrowCallEvidenceSequence {
    #[cfg(test)]
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[cfg(test)]
    pub(crate) fn is_valid(&self) -> bool {
        self.summary.valid
    }

    #[cfg(test)]
    pub(crate) fn recovered_ledger_for(
        &self,
        caller_ledger: &BorrowLedger,
        caller_participant: BorrowParticipantId,
        pristine_start: bool,
    ) -> Option<BorrowLedger> {
        if pristine_start {
            self.summary
                .last_pristine_recovered
                .as_ref()
                .and_then(|(participant, ledger)| {
                    (*participant == caller_participant).then(|| ledger.clone())
                })
        } else {
            self.summary
                .recovered_by_caller
                .get(&(caller_ledger.state_identity(), caller_participant))
                .cloned()
        }
    }

    #[cfg(test)]
    pub(crate) fn pristine_recovery(&self) -> (Option<BorrowParticipantId>, Option<BorrowLedger>) {
        self.summary
            .last_pristine_recovered
            .as_ref()
            .map_or((None, None), |(participant, ledger)| {
                (Some(*participant), Some(ledger.clone()))
            })
    }

    /// Returns the persistent suffix after `prefix`, when this sequence was
    /// derived from that exact prefix. Walking only the appended evidence
    /// keeps branch-join work proportional to the path delta.
    pub(crate) fn suffix_since(
        &self,
        prefix: &CheckedBorrowCallEvidenceSequence,
    ) -> Option<CheckedBorrowCallEvidenceSequence> {
        if self.len < prefix.len {
            return None;
        }
        if self.len == prefix.len {
            return (self.len == 0 || Arc::ptr_eq(&self.node, &prefix.node))
                .then(empty_checked_borrow_evidence_sequence);
        }
        let mut node = self.node.clone();
        let mut remaining = self.len;
        let mut suffix = Vec::with_capacity(self.len - prefix.len);
        while remaining > prefix.len {
            let CheckedBorrowCallEvidenceSequenceNode::Append {
                prefix: predecessor,
                evidence,
            } = &*node
            else {
                return None;
            };
            suffix.push(evidence.clone());
            node = predecessor.clone();
            remaining -= 1;
        }
        if !Arc::ptr_eq(&node, &prefix.node) {
            return None;
        }
        suffix.reverse();
        Some(suffix.into_iter().fold(
            empty_checked_borrow_evidence_sequence(),
            |sequence, evidence| append_checked_borrow_evidence(&sequence, Some(evidence)),
        ))
    }

    /// Materialize only at an artifact boundary or diagnostic/test boundary.
    /// Hot-path path forks clone the immutable node root instead.
    pub(crate) fn to_vec(&self) -> Vec<Arc<CheckedBorrowCallEvidence>> {
        let mut result = Vec::with_capacity(self.len);
        let mut node = &*self.node;
        while let CheckedBorrowCallEvidenceSequenceNode::Append { prefix, evidence } = node {
            result.push(evidence.clone());
            node = prefix;
        }
        result.reverse();
        result
    }
}

impl PartialEq for CheckedBorrowCallEvidenceSequence {
    fn eq(&self, other: &Self) -> bool {
        // Cloned proof paths retain the exact persistent node identity.  This
        // is the common artifact-comparison case and must not revisit the
        // completed call history.  Separately-built histories still take the
        // exact evidence-by-evidence fallback below.
        if Arc::ptr_eq(&self.node, &other.node) {
            return true;
        }
        if self.len != other.len {
            return false;
        }
        let mut left = &*self.node;
        let mut right = &*other.node;
        loop {
            match (left, right) {
                (
                    CheckedBorrowCallEvidenceSequenceNode::Empty,
                    CheckedBorrowCallEvidenceSequenceNode::Empty,
                ) => return true,
                (
                    CheckedBorrowCallEvidenceSequenceNode::Append {
                        prefix: left_prefix,
                        evidence: left_evidence,
                    },
                    CheckedBorrowCallEvidenceSequenceNode::Append {
                        prefix: right_prefix,
                        evidence: right_evidence,
                    },
                ) => {
                    if left_evidence != right_evidence {
                        return false;
                    }
                    left = left_prefix;
                    right = right_prefix;
                }
                _ => return false,
            }
        }
    }
}

impl Eq for CheckedBorrowCallEvidenceSequence {}

impl std::fmt::Debug for CheckedBorrowCallEvidenceSequence {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut recent = Vec::new();
        let mut node = &*self.node;
        while recent.len() < 3 {
            let CheckedBorrowCallEvidenceSequenceNode::Append { prefix, evidence } = node else {
                break;
            };
            recent.push((evidence.entry.caller, evidence.entry.callee));
            node = prefix;
        }
        formatter
            .debug_struct("CheckedBorrowCallEvidenceSequence")
            .field("len", &self.len)
            .field("recent_call_participants", &recent)
            .finish()
    }
}

impl Drop for CheckedBorrowCallEvidenceSequence {
    fn drop(&mut self) {
        let mut node = std::mem::replace(
            &mut self.node,
            Arc::new(CheckedBorrowCallEvidenceSequenceNode::Empty),
        );
        loop {
            if Arc::strong_count(&node) != 1 {
                break;
            }
            let Ok(unwrapped) = Arc::try_unwrap(node) else {
                break;
            };
            match unwrapped {
                CheckedBorrowCallEvidenceSequenceNode::Empty => break,
                CheckedBorrowCallEvidenceSequenceNode::Append { prefix, evidence } => {
                    drop(evidence);
                    node = prefix;
                }
            }
        }
    }
}

impl CheckedBorrowCallEvidence {
    /// A modeled runtime call retains its participant and transfers no
    /// resource clauses. Its only borrow effect is one checked hold or release.
    pub(crate) fn runtime_mutex_transition(
        before: &BorrowLedger,
        holder: BorrowParticipantId,
        transition: CheckedBorrowTransition,
        after: &BorrowLedger,
    ) -> Result<Self, BorrowRefusal> {
        let is_hold = match &transition.evidence {
            BorrowTransitionEvidence::Hold { holder: actual, .. } if *actual == holder => true,
            BorrowTransitionEvidence::Release { holder: actual, .. } if *actual == holder => false,
            _ => return Err(BorrowRefusal::InvalidEvidence),
        };
        let entry = plan_stable_view_transfer(
            &ResourceContext::new(),
            &[],
            &PureFactContext::new(),
            before,
            holder,
            holder,
        )
        .map_err(|_| BorrowRefusal::InvalidEvidence)?;
        let evidence = if is_hold {
            Self::new(
                entry,
                after.clone(),
                before.clone(),
                vec![],
                before.clone(),
                vec![transition],
            )
        } else {
            Self::new(
                entry,
                after.clone(),
                after.clone(),
                vec![transition],
                after.clone(),
                vec![],
            )
        };
        evidence.recheck(before, Some(holder), before, Some(holder))?;
        // The general call checker permits restoring its predecessor. A
        // runtime operation must instead publish this exact successor.
        let checked = if is_hold {
            &evidence.recovery_hold_transitions[0]
        } else {
            &evidence.recovery_transitions[0]
        };
        if before.apply(checked)? != *after {
            return Err(BorrowRefusal::InvalidEvidence);
        }
        Ok(evidence)
    }

    pub(crate) fn new(
        entry: StableViewTransferPlan,
        recovered_ledger: BorrowLedger,
        recovery_terminal_ledger: BorrowLedger,
        recovery_transitions: Vec<CheckedBorrowTransition>,
        recovery_hold_base: BorrowLedger,
        recovery_hold_transitions: Vec<CheckedBorrowTransition>,
    ) -> Self {
        Self {
            entry,
            recovered_ledger,
            recovery_terminal_ledger,
            recovery_transitions,
            recovery_hold_base,
            recovery_hold_transitions,
        }
    }

    /// Rechecks both halves of the call boundary against the exact roots and
    /// participants that the states publish.  Ledger equality is only the
    /// final identity check; every retained transition is applied first.
    pub(crate) fn recheck(
        &self,
        caller_ledger: &BorrowLedger,
        caller_participant: Option<BorrowParticipantId>,
        callee_ledger: &BorrowLedger,
        callee_participant: Option<BorrowParticipantId>,
    ) -> Result<(), BorrowRefusal> {
        if caller_participant != Some(self.entry.caller)
            || callee_participant != Some(self.entry.callee)
        {
            return Err(BorrowRefusal::WrongHolder);
        }
        let entry_successor = self.entry.recheck_entry(caller_ledger)?;
        if entry_successor != *callee_ledger {
            return Err(BorrowRefusal::InvalidEvidence);
        }
        let recovery_successor = replay_recovery_transitions(
            callee_ledger,
            self.entry.caller,
            &self.recovery_transitions,
        )?;
        if let Some(binding) = &self.entry.exclusive_call {
            recovery_successor.validate_returned_exclusive_call(binding)?;
        }
        if recovery_successor != self.recovery_terminal_ledger {
            return Err(BorrowRefusal::InvalidEvidence);
        }
        if self.recovery_hold_base != *caller_ledger
            && self.recovery_hold_base != self.recovery_terminal_ledger
        {
            return Err(BorrowRefusal::InvalidEvidence);
        }
        let mut hold_successor = self.recovery_hold_base.clone();
        for transition in &self.recovery_hold_transitions {
            match &transition.evidence {
                BorrowTransitionEvidence::Hold { holder, .. } if *holder == self.entry.caller => {}
                _ => return Err(BorrowRefusal::InvalidEvidence),
            }
            crate::instrumentation::record_deterministic_work(1);
            hold_successor = hold_successor.apply(transition)?;
        }
        // The caller resumes at the exact predecessor, at the checked terminal
        // successor, or at that predecessor/terminal with the recorded escaped
        // holds applied. Nothing else is a valid continuation.
        if self.recovered_ledger != *caller_ledger
            && self.recovered_ledger != self.recovery_terminal_ledger
            && self.recovered_ledger != hold_successor
        {
            return Err(BorrowRefusal::InvalidEvidence);
        }
        Ok(())
    }
}

/// Replay retained evidence against an independent predecessor. Live call
/// return and join already apply these transitions while constructing recovery.
fn replay_recovery_transitions(
    predecessor: &BorrowLedger,
    caller: BorrowParticipantId,
    transitions: &[CheckedBorrowTransition],
) -> Result<BorrowLedger, BorrowRefusal> {
    let mut current = predecessor.clone();
    for transition in transitions {
        match &transition.evidence {
            BorrowTransitionEvidence::Hold { .. } => {
                return Err(BorrowRefusal::InvalidEvidence);
            }
            BorrowTransitionEvidence::Release { holder, .. } if *holder != caller => {
                return Err(BorrowRefusal::InvalidEvidence);
            }
            _ => {}
        }
        crate::instrumentation::record_deterministic_work(1);
        current = current.apply(transition)?;
    }
    Ok(current)
}

#[cfg(test)]
impl StableViewRecovery {
    pub(crate) fn recheck_transitions(
        &self,
        predecessor: &BorrowLedger,
        caller: BorrowParticipantId,
    ) -> Result<BorrowLedger, BorrowRefusal> {
        replay_recovery_transitions(predecessor, caller, &self.transitions)
    }
}

/// Whether a borrow's lent view covers what a callee requires of it.
///
/// The lent view covers the requirement directly, or through the view the
/// caller holds under the borrow: a loop that took `views chunk[0..n]` out of
/// `views bytes[0..length]` holds the smaller view under the same borrow, and
/// a requirement inside `chunk[0..n]` is inside `bytes[0..length]` because
/// the held view is. Both steps are checked here; neither is assumed from
/// how the held view came to be bound.
fn bound_view_covers_requirement(
    viewed: &ResourceFact,
    held: Option<&ResourceFact>,
    requirement: &ResourceFact,
    assumptions: &PureFactContext,
) -> bool {
    let covers = |available: &ResourceFact, required: &ResourceFact| {
        ResourceContext::new_with_equalities(assumptions)
            .unchecked_with_fact(available.clone())
            .satisfies_fact(required, assumptions)
    };
    covers(viewed, requirement)
        || held.is_some_and(|held| covers(viewed, held) && covers(held, requirement))
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum StableViewPlanError {
    UnestablishedOwnedBoundary(Box<Proposition>),
    UnestablishedLocalSeparation(Box<Proposition>),
    InvalidRequirement,
    MissingResource(ResourceFact),
    ConflictingRequirement(ResourceFact),
    Borrow(BorrowRefusal),
    InvalidResidual,
    UnsupportedPartition,
}

/// The plan error for a resource that could not join a context: an owned
/// resource that the context already holds, or that overlaps one it holds,
/// is a conflicting requirement naming that resource.
fn composition_conflict(
    error: crate::kernel::primitives::ResourceContextValidityError,
    composed: &ResourceFact,
) -> StableViewPlanError {
    use crate::kernel::primitives::ResourceContextValidityError as Invalid;
    match error {
        Invalid::UnsupportedOwnershipBoundary => StableViewPlanError::UnsupportedPartition,
        Invalid::DuplicateOwnedResourceFact(_)
        | Invalid::OverlappingOwnedMemoryResources { .. } => {
            StableViewPlanError::ConflictingRequirement(composed.clone())
        }
        Invalid::InvalidExclusiveAccess(_) => StableViewPlanError::InvalidResidual,
        Invalid::UnestablishedOwnedBoundary(required) => {
            StableViewPlanError::UnestablishedOwnedBoundary(required)
        }
    }
}

impl StableViewPlanError {
    pub(crate) fn borrow_diagnostic(
        &self,
        operation: BorrowRefusalOperation,
    ) -> Option<BorrowRefusalDiagnostic> {
        match self {
            Self::UnestablishedOwnedBoundary(_) | Self::UnestablishedLocalSeparation(_) => None,
            Self::Borrow(refusal) => Some(refusal.diagnostic(operation)),
            Self::MissingResource(resource) => {
                Some(BorrowRefusal::MissingBacking.diagnostic_with_subject(
                    operation,
                    BorrowRefusalSubject::resource(resource.clone()),
                ))
            }
            Self::ConflictingRequirement(resource) => Some(BorrowRefusalDiagnostic {
                refusal: BorrowRefusal::ActiveDependency,
                category: BorrowRefusalCategory::ProvenOverlap,
                operation,
                subject: BorrowRefusalSubject::resource(resource.clone()),
                overlap: BorrowOverlapStatus::ProvenOverlap,
                source_clause: None,
                source_step: None,
            }),
            Self::InvalidRequirement => {
                Some(BorrowRefusal::UnsupportedResource.diagnostic(operation))
            }
            Self::InvalidResidual => Some(BorrowRefusal::InvalidEvidence.diagnostic(operation)),
            Self::UnsupportedPartition => {
                Some(BorrowRefusal::UnsupportedPartition.diagnostic(operation))
            }
        }
    }
}

impl From<BorrowRefusal> for StableViewPlanError {
    fn from(error: BorrowRefusal) -> Self {
        Self::Borrow(error)
    }
}

/// Jointly plans all requirements from a normalized contract interface.
///
/// Ownership requirements are reserved before any view is created, so input
/// order cannot decide whether a mutable transfer and a shared borrow overlap.
/// Equal or overlapping views supported by the same owned occurrence reuse
/// one escrow and one root share.
pub(crate) fn plan_stable_view_transfer(
    caller_resources: &ResourceContext,
    requirements: &[CheckedResourceFact],
    assumptions: &PureFactContext,
    ledger: &BorrowLedger,
    caller: BorrowParticipantId,
    callee: BorrowParticipantId,
) -> Result<StableViewTransferPlan, StableViewPlanError> {
    plan_stable_view_transfer_with_bindings(
        caller_resources,
        requirements,
        assumptions,
        ledger,
        caller,
        callee,
        &BorrowBindings::default(),
    )
}

pub(crate) fn plan_stable_view_transfer_with_bindings(
    caller_resources: &ResourceContext,
    requirements: &[CheckedResourceFact],
    assumptions: &PureFactContext,
    ledger: &BorrowLedger,
    caller: BorrowParticipantId,
    callee: BorrowParticipantId,
    parent_view_bindings: &BorrowBindings,
) -> Result<StableViewTransferPlan, StableViewPlanError> {
    plan_stable_view_transfer_with_bindings_and_composites(
        caller_resources,
        requirements,
        assumptions,
        ledger,
        caller,
        callee,
        parent_view_bindings,
        &BTreeMap::new(),
    )
}

pub(crate) fn plan_stable_view_transfer_with_bindings_and_composites(
    caller_resources: &ResourceContext,
    requirements: &[CheckedResourceFact],
    assumptions: &PureFactContext,
    ledger: &BorrowLedger,
    caller: BorrowParticipantId,
    callee: BorrowParticipantId,
    parent_view_bindings: &BorrowBindings,
    composite_backings: &BTreeMap<ResourceOccurrenceId, CompositeBorrowBacking>,
) -> Result<StableViewTransferPlan, StableViewPlanError> {
    plan_stable_view_transfer_with_bindings_and_composites_for_worker(
        caller_resources,
        requirements,
        assumptions,
        ledger,
        caller,
        callee,
        parent_view_bindings,
        composite_backings,
        false,
    )
}

/// Suspend one owned memory piece under a parent-held root, then lend a
/// sibling share to this worker. The parent receives a genuine checked view
/// of the escrowed piece, so later workers use the ordinary split/reborrow
/// path. The view is removed when the final join recovers the exact escrow.
fn lend_owned_view_to_suspended_worker(
    ledger: &mut BorrowLedger,
    transitions: &mut Vec<CheckedBorrowTransition>,
    residual: &mut ResourceContext,
    split_origins: &mut MemorySplitOrigins,
    parent_bindings: &mut BorrowBindings,
    split_reborrows: &mut BTreeMap<BorrowId, (ResourceOccurrenceId, BorrowShareId)>,
    selected: &ResourceFact,
    support: ResourceOccurrenceId,
    caller: BorrowParticipantId,
    callee: BorrowParticipantId,
    assumptions: &PureFactContext,
) -> Result<BorrowOpening, StableViewPlanError> {
    let range = selected
        .memory_own_range()
        .cloned()
        .ok_or(StableViewPlanError::UnsupportedPartition)?;
    let root = ledger.lend(caller, caller, support, selected.clone())?;
    *ledger = ledger.apply(&root.transition)?;
    transitions.push(root.transition);
    *residual = residual
        .clone()
        .without_selected_fact_with_origins(support, selected, assumptions, split_origins)
        .ok_or_else(|| StableViewPlanError::MissingResource(selected.clone()))?;
    let viewed = ResourceFact::view_memory(range);
    let (next_residual, occurrence) = residual
        .clone()
        .try_compose_with_fact_with_occurrence(viewed.clone(), assumptions)
        .map_err(|error| composition_conflict(error, &viewed))?;
    let occurrence = occurrence.ok_or(StableViewPlanError::InvalidResidual)?;
    let (split, retained, worker) = ledger.split(root.root_share, caller, caller, caller)?;
    *ledger = ledger.apply(&split)?;
    transitions.push(split);
    let binding = BorrowBinding {
        borrow: root.borrow,
        scope: root.scope,
        share: retained,
        support,
        viewed,
        hold: None,
    };
    *residual = next_residual.with_borrow_dependency(occurrence, binding.clone());
    *parent_bindings = parent_bindings.with_inserted(occurrence, binding.clone());
    let worker_binding = BorrowBinding {
        share: worker,
        ..binding
    };
    let child = ledger.reborrow(worker_binding, caller, callee)?;
    *ledger = ledger.apply(&child.transition)?;
    transitions.push(child.transition.clone());
    split_reborrows.insert(child.borrow, (occurrence, worker));
    Ok(child)
}

/// The caller's context at the moment one call's exclusive reservation found
/// no owner for a requirement: what earlier requirements of the same call had
/// already reserved, and what remained of the caller's partition. A refusal
/// naming the missing owner reads this so it can say what was compared, not
/// the caller's context before any reservation (which may well cover the
/// requirement, as it does when two requirements name one cell).
///
/// Diagnostic only. Every plan clears it on entry and sets it on this one
/// refusal, so it describes the latest plan, and a reader matches the missing
/// fact before trusting it.
#[derive(Clone, Debug)]
pub(crate) struct OwnedReservationMiss {
    pub(crate) missing: ResourceFact,
    pub(crate) reserved: Vec<ResourceFact>,
    pub(crate) remaining: Vec<ResourceFact>,
}

thread_local! {
    static LAST_OWNED_RESERVATION_MISS: std::cell::RefCell<Option<OwnedReservationMiss>> =
        const { std::cell::RefCell::new(None) };
}

/// The reservation state behind the latest plan's missing owner `missing`,
/// if the latest plan refused exactly that requirement.
pub(crate) fn owned_reservation_miss_for(missing: &ResourceFact) -> Option<OwnedReservationMiss> {
    LAST_OWNED_RESERVATION_MISS.with(|miss| {
        miss.borrow()
            .as_ref()
            .filter(|miss| &miss.missing == missing)
            .cloned()
    })
}

pub(crate) fn plan_stable_view_transfer_with_bindings_and_composites_for_worker(
    caller_resources: &ResourceContext,
    requirements: &[CheckedResourceFact],
    assumptions: &PureFactContext,
    ledger: &BorrowLedger,
    caller: BorrowParticipantId,
    callee: BorrowParticipantId,
    parent_view_bindings: &BorrowBindings,
    composite_backings: &BTreeMap<ResourceOccurrenceId, CompositeBorrowBacking>,
    split_reborrowed_views: bool,
) -> Result<StableViewTransferPlan, StableViewPlanError> {
    plan_stable_view_transfer_with_protocol_effect(
        caller_resources,
        requirements,
        assumptions,
        ledger,
        caller,
        callee,
        parent_view_bindings,
        composite_backings,
        split_reborrowed_views,
        false,
    )
}

pub(crate) fn plan_stable_view_transfer_with_protocol_effect(
    caller_resources: &ResourceContext,
    requirements: &[CheckedResourceFact],
    assumptions: &PureFactContext,
    ledger: &BorrowLedger,
    caller: BorrowParticipantId,
    callee: BorrowParticipantId,
    parent_view_bindings: &BorrowBindings,
    composite_backings: &BTreeMap<ResourceOccurrenceId, CompositeBorrowBacking>,
    split_reborrowed_views: bool,
    same_thread_protocol_effect: bool,
) -> Result<StableViewTransferPlan, StableViewPlanError> {
    if same_thread_protocol_effect && split_reborrowed_views {
        return Err(StableViewPlanError::InvalidRequirement);
    }
    if requirements.iter().any(|requirement| {
        requirement.state_source == ResourceStateSource::Post
            || requirement.role == ResourceTransferRole::Produce
            || (requirement.fact.is_view() && requirement.role != ResourceTransferRole::Borrow)
    }) {
        return Err(StableViewPlanError::InvalidRequirement);
    }

    LAST_OWNED_RESERVATION_MISS.with(|miss| *miss.borrow_mut() = None);
    let mut residual = caller_resources.clone();
    let mut split_origins = MemorySplitOrigins::default();
    let mut parent_view_bindings = parent_view_bindings.clone();
    let mut callee_resources = ResourceContext::new_with_equalities(assumptions);
    let mut transferred_ownership = Vec::new();
    let mut transferred_holds = Vec::new();
    let mut rebound_parents = BTreeMap::new();
    let mut suspended_split_reborrows = BTreeMap::new();
    let mut stable_views = Vec::new();
    let mut callee_view_bindings = BorrowBindings::default();
    let mut memory_effects = Vec::new();
    // Several clauses naming one token or composite are a single demand for
    // their combined count. Reservation stays clause by clause -- one entry
    // must directly entail each -- but a refusal has to name the whole
    // demand, the way the definitional route does when it consumes the
    // normalized requirement context: `consume_two(cb, cb)` needs quantity
    // two of `can_complete(cb)`, and reporting the second unit alone would
    // name a fact the caller does hold. Only constant counts add up; anything
    // else reports its own clause.
    let mut demanded_own_quantities = BTreeMap::<Resource, Option<u32>>::new();
    for requirement in requirements
        .iter()
        .filter(|requirement| requirement.fact.is_own())
    {
        let clause = requirement
            .fact
            .owned_quantity_stored()
            .and_then(|quantity| quantity.operand_view().written_word32_bits())
            .map(constant_u32);
        let total = demanded_own_quantities
            .entry(requirement.fact.resource().clone())
            .or_insert(Some(0));
        *total = match (*total, clause) {
            (Some(total), Some(clause)) => total.checked_add(clause),
            _ => None,
        };
    }
    let missing_own_requirement = |fact: &ResourceFact| {
        let demanded = demanded_own_quantities
            .get(fact.resource())
            .copied()
            .flatten();
        match (
            demanded,
            fact.owned_quantity_stored()
                .and_then(|quantity| quantity.operand_view().written_word32_bits()),
        ) {
            (Some(demanded), Some(clause)) if demanded > constant_u32(clause) => {
                StableViewPlanError::MissingResource(ResourceFact::Own(
                    fact.resource().clone(),
                    Box::new(OldMachineTerm::constant(demanded).into()),
                ))
            }
            _ => StableViewPlanError::MissingResource(fact.clone()),
        }
    };
    let mut reserved_ownership_supports = Vec::new();
    let mut exclusive_supports = Vec::new();
    let mut canonical_transferred_ownership = Vec::new();
    let mut transferred_ownership_sources = Vec::new();
    let mut planned_ledger = ledger.clone();
    let mut entry_transitions = Vec::new();
    let mut mutex_uses = Vec::new();
    let mut mutex_use_requirements = BTreeMap::new();
    let mut footprint_pending = false;
    // Reserve exclusive requirements first. This makes the partition stable
    // under source reordering and prevents a view from hiding a later write.
    for requirement in requirements
        .iter()
        .filter(|requirement| requirement.fact.is_own())
    {
        // An empty range has no ownership to reserve or restore. As with
        // an empty view, its endpoints suffice without a backing occurrence.
        if requirement
            .fact
            .memory_own_range()
            .is_some_and(|range| memory_range_is_proven_empty(range, assumptions))
        {
            continue;
        }
        // Symbolic scalar ranges select an indexed supplier. Publish the
        // previous batch before any reservation that may enter another route.
        if footprint_pending
            && !requirement.fact.memory_own_range().is_some_and(|range| {
                range.has_symbolic_bounds() && range.symbolic_object().is_none()
            })
        {
            residual.prepare_boundary_footprints();
            footprint_pending = false;
        }
        if let Resource::MutexUse(identity) = requirement.fact.resource()
            && !same_thread_protocol_effect
        {
            if requirement.role != ResourceTransferRole::Borrow {
                return Err(StableViewPlanError::InvalidRequirement);
            }
            let source = if let Some(selected) = &requirement.selected_mutex_source {
                let selected_source = &selected.1;
                let (selected_mutex, selected_initialization) = match selected_source.resource() {
                    Resource::MutexLive(identity) => (&identity.mutex, identity.epoch),
                    Resource::MutexUse(identity) => (&identity.mutex, identity.initialization),
                    _ => {
                        return Err(StableViewPlanError::MissingResource(
                            requirement.fact.clone(),
                        ));
                    }
                };
                if selected_mutex != &identity.mutex
                    || selected_initialization.is_none()
                    || identity
                        .initialization
                        .is_some_and(|generation| selected_initialization != Some(generation))
                    || residual
                        .unique_owned_occurrence_for_fact(selected_source)
                        .is_none()
                {
                    return Err(StableViewPlanError::MissingResource(
                        requirement.fact.clone(),
                    ));
                }
                selected_source.clone()
            } else {
                residual
                    .mutex_use_candidate_at(&identity.mutex)
                    .cloned()
                    .or_else(|| residual.mutex_live_at(&identity.mutex).cloned())
                    .ok_or_else(|| StableViewPlanError::MissingResource(requirement.fact.clone()))?
            };
            // Evaluating a typed requirement preserves its selected use binding
            // but supplies the requested protected type. Concrete roots retain
            // that type in their authenticated protocol interface, not in the
            // borrow atom, so compare occurrence identity here and validate the
            // protected assertion against the interface after planning.
            if requirement.selected_mutex_source.is_none()
                && identity.binding.is_some()
                && !matches!(source.resource(), Resource::MutexUse(actual)
                    if actual.binding == identity.binding
                        && actual.initialization == identity.initialization
                        && actual.mutex == identity.mutex)
            {
                return Err(StableViewPlanError::MissingResource(
                    requirement.fact.clone(),
                ));
            }
            let prepare = if split_reborrowed_views {
                mutex_calls::MutexUseCallTransfer::prepare_suspended
            } else {
                mutex_calls::MutexUseCallTransfer::prepare
            };
            let mut use_plan = prepare(
                &planned_ledger,
                caller,
                callee,
                &residual,
                &source,
                assumptions,
            )
            .map_err(|error| match error {
                mutex_calls::MutexUseCallError::Borrow(error) => StableViewPlanError::Borrow(error),
                _ => StableViewPlanError::MissingResource(requirement.fact.clone()),
            })?;
            use_plan = use_plan.with_required_type(identity.protected.clone());
            use_plan.mutex_storage = requirement.mutex_storage.clone();
            if let Some(selected) = &requirement.selected_mutex_source {
                use_plan = use_plan.with_selected_alias(selected.0);
            }
            let fact = use_plan.ledger.mutex_use_resource(use_plan.usage, callee)?;
            callee_resources = callee_resources
                .install_established_partition([fact.clone()], assumptions)
                .map(|(context, _)| context)
                .map_err(|error| composition_conflict(error, &fact))?;
            mutex_use_requirements.insert(requirement.fact.clone(), fact.clone());
            let mut checked = requirement.clone();
            checked.fact = fact;
            transferred_ownership.push(checked);
            canonical_transferred_ownership.push(None);
            transferred_ownership_sources.push(None);
            residual = use_plan.caller_resources.clone();
            planned_ledger = use_plan.ledger.clone();
            entry_transitions.extend(use_plan.entry_transitions.iter().cloned());
            mutex_uses.push(use_plan);
            continue;
        }
        // The occurrence this reservation is taken out of, read before the
        // removal below: the transferred hold and the effect support both
        // name the residual entry that actually supplied the requirement, not
        // an equal-looking owner elsewhere in the caller's partition.
        // A concrete owned footprint is reserved directly from indexed live
        // fragments before any general support lookup. Returned pointer
        // aliases must not turn this join into a scan of the parent's block.
        let fragment_reservation = residual
            .clone()
            .reserve_owned_memory_fragments_with_origins(
                &requirement.fact,
                assumptions,
                &split_origins,
            );
        if let Some((remaining, supports, origins)) = &fragment_reservation
            && supports.len() > 1
        {
            // Bare memory may be joined, but a hold-bearing owner cannot
            // lose its authenticated binding through an implicit join.
            if supports.iter().any(|support| {
                parent_view_bindings
                    .get(support)
                    .is_some_and(|binding| binding.hold.is_some())
            }) {
                return Err(StableViewPlanError::UnsupportedPartition);
            }
            callee_resources = callee_resources
                .install_established_partition([requirement.fact.clone()], assumptions)
                .map(|(context, _)| context)
                .map_err(|error| composition_conflict(error, &requirement.fact))?;
            memory_effects.push(
                requirement
                    .fact
                    .memory_own_range()
                    .expect("fragment reservation is memory")
                    .clone(),
            );
            reserved_ownership_supports.extend(
                supports
                    .iter()
                    .copied()
                    .map(|support| (requirement.fact.clone(), support)),
            );
            if requirement.role == ResourceTransferRole::Borrow {
                exclusive_supports.extend(
                    supports
                        .iter()
                        .copied()
                        .map(|support| (requirement.fact.clone(), support)),
                );
            }
            canonical_transferred_ownership.push(None);
            transferred_ownership_sources.push(None);
            transferred_ownership.push(requirement.clone());
            residual = remaining.clone();
            split_origins = origins.clone();
            continue;
        }
        let direct = fragment_reservation
            .as_ref()
            .filter(|(_, supports, _)| supports.len() == 1)
            .and_then(|(_, supports, _)| {
                residual
                    .owned_fact_for_occurrence(supports[0])
                    .map(|fact| (supports[0], fact))
            })
            .or_else(|| residual.directly_supporting_owned_entry(&requirement.fact, assumptions));
        let Some((occurrence, caller_fact)) = direct else {
            let error = missing_own_requirement(&requirement.fact);
            if let StableViewPlanError::MissingResource(missing) = &error
                && !reserved_ownership_supports.is_empty()
            {
                let reserved = reserved_ownership_supports
                    .iter()
                    .map(|(fact, _): &(ResourceFact, _)| fact.clone())
                    .collect();
                let miss = OwnedReservationMiss {
                    missing: missing.clone(),
                    reserved,
                    remaining: residual.facts().to_vec(),
                };
                LAST_OWNED_RESERVATION_MISS.with(|last| *last.borrow_mut() = Some(miss));
            }
            return Err(error);
        };
        let same_memory_span = match (requirement.fact.resource(), caller_fact.resource()) {
            (Resource::Memory(required), Resource::Memory(caller)) => {
                match (required.wide_bounds(), caller.wide_bounds()) {
                    (None, None) => {
                        let required_bytes = required.loadable_byte_count();
                        let caller_bytes = caller.loadable_byte_count();
                        assumptions.bitvector_terms_equal_for_transport_views(
                            required_bytes.operand_view(),
                            caller_bytes.operand_view(),
                        )
                    }
                    // Two wide ranges have one span when their widths and
                    // 64-bit bounds agree.
                    (Some((required_start, required_end)), Some((caller_start, caller_end))) => {
                        let same = |left: &OldMachineTerm, right: &OldMachineTerm| {
                            left == right
                                || assumptions.decide_boolean_operand(
                                    crate::kernel::StoredConditionTerm::uint64_equal(
                                        left.clone(),
                                        right.clone(),
                                    )
                                    .producer_view(),
                                ) == Some(true)
                        };
                        required.element_width() == caller.element_width()
                            && same(required_start, caller_start)
                            && same(required_end, caller_end)
                    }
                    _ => false,
                }
            }
            _ => false,
        };
        let canonical_caller_fact = if !same_memory_span
            && requirement.role == ResourceTransferRole::Borrow
            && let (
                ResourceFact::Own(Resource::Memory(required), quantity),
                ResourceFact::Own(Resource::Memory(caller), _),
            ) = (&requirement.fact, caller_fact)
        {
            // Reservation selected and consumed this caller's bytes. Return
            // exactly that slice with its original pointer domain, rather
            // than replacing the domain with the callee's selected view.
            Some(ResourceFact::Own(
                Resource::Memory(required.clone().with_carrier_of(caller)),
                quantity.clone(),
            ))
        } else {
            (same_memory_span
                || ResourceContext::new_with_equalities(assumptions)
                    .unchecked_with_fact(requirement.fact.clone())
                    .satisfies_fact(caller_fact, assumptions))
            .then(|| caller_fact.clone())
        };
        if let Some(binding) = parent_view_bindings.get(&occurrence)
            && binding.hold.is_some()
        {
            transferred_holds.push(TransferredHold {
                section_index: requirement.section_index,
                occurrence,
                binding: binding.clone(),
            });
        }
        if let Some((remaining, supports, origins)) = fragment_reservation
            && supports.len() == 1
        {
            split_origins = origins;
            residual = remaining;
        } else if residual.take_exact_memory_owner_without_footprint(
            occurrence,
            &requirement.fact,
            &mut split_origins,
        ) {
            footprint_pending = true;
        } else {
            if std::mem::take(&mut footprint_pending) {
                residual.prepare_boundary_footprints();
            }
            residual = residual
                .without_fact_incrementally_with_origins(
                    &requirement.fact,
                    assumptions,
                    &mut split_origins,
                )
                .ok_or_else(|| missing_own_requirement(&requirement.fact))?;
        }
        callee_resources = callee_resources
            .install_established_partition([requirement.fact.clone()], assumptions)
            .map(|(context, _)| context)
            .map_err(|error| composition_conflict(error, &requirement.fact))?;
        if let Some(range) = requirement.fact.memory_own_range() {
            memory_effects.push(range.clone());
        }
        if requirement.role == ResourceTransferRole::Borrow
            && requirement.fact.memory_own_range().is_some()
        {
            exclusive_supports.push((requirement.fact.clone(), occurrence));
        }
        reserved_ownership_supports.push((requirement.fact.clone(), occurrence));
        canonical_transferred_ownership.push(canonical_caller_fact);
        transferred_ownership_sources.push(Some(occurrence));
        transferred_ownership.push(requirement.clone());
    }
    if footprint_pending {
        residual.prepare_boundary_footprints();
    }

    let mut borrow_roots = Vec::new();
    let mut adapter_restorations = BTreeMap::<BorrowId, Vec<RecoveredEscrow>>::new();
    let mut protected_escrows = BTreeMap::new();
    let mut escrowed_owners = Vec::new();
    let mut escrowed_holds = BTreeMap::new();
    let mut grouped = BTreeMap::<ResourceOccurrenceId, Vec<(usize, CheckedResourceFact)>>::new();
    let mut rebound =
        BTreeMap::<BorrowBinding, (ResourceOccurrenceId, Vec<(usize, CheckedResourceFact)>)>::new();
    // Retain the actual backing support selected by the adapter producer.
    // Ambiguous descriptions do not nominate an arbitrary occurrence.
    let mut adapter_sources = BTreeMap::<ResourceFact, Option<ResourceOccurrenceId>>::new();
    for (support, backing) in composite_backings {
        for adapted in &backing.adapted {
            adapter_sources
                .entry(adapted.clone())
                .and_modify(|source| {
                    if *source != Some(*support) {
                        *source = None;
                    }
                })
                .or_insert(Some(*support));
        }
    }
    let adapter_support = |required: &ResourceFact| {
        let support = adapter_sources.get(required).copied().flatten()?;
        Some((support, composite_backings.get(&support)?.head.clone()))
    };
    // Owner occurrences that must back a view whose byte bounds are not
    // concrete.  The concrete sweep below cannot order such a range, so the
    // covering owner itself becomes the single lent backing for everything
    // grouped under it.  See `symbolic_covering_owner`.
    let mut symbolic_covering_owner = BTreeMap::<ResourceOccurrenceId, ResourceFact>::new();
    for (index, requirement) in requirements.iter().enumerate() {
        if !requirement.fact.is_view() {
            continue;
        }
        // Equal endpoints describe no cells. The resource algebra already
        // entails this view from an empty context; there is no backing to
        // escrow, binding to reborrow, or memory to protect.
        if requirement
            .fact
            .memory_range()
            .is_some_and(|range| memory_range_is_proven_empty(range, assumptions))
        {
            continue;
        }
        let bound_occurrence = parent_view_bindings
            .select_bound_view(&requirement.fact, caller_resources, assumptions)
            .map(|occurrence| {
                (
                    occurrence,
                    parent_view_bindings.get(&occurrence).unwrap().clone(),
                )
            });
        if bound_occurrence.is_none()
            && caller_resources.has_indexed_view_witness(&requirement.fact, assumptions)
            && caller_resources
                .directly_supporting_owned_entry(&requirement.fact, assumptions)
                .is_none()
        {
            // A view description with no live borrow binding carries no
            // authority (law 4), so it can neither be reborrowed nor stand in
            // for backing that the caller does not hold.
            return Err(StableViewPlanError::Borrow(
                BorrowRefusal::MissingBorrowBinding,
            ));
        }
        if let Some((parent_occurrence, binding)) = bound_occurrence {
            ledger.validate_view_binding(binding.clone(), caller)?;
            if !bound_view_covers_requirement(
                &binding.viewed,
                caller_resources.view_fact_for_occurrence(parent_occurrence),
                &requirement.fact,
                assumptions,
            ) {
                return Err(StableViewPlanError::Borrow(BorrowRefusal::InvalidEvidence));
            }
            let grouped = rebound
                .entry(binding)
                .or_insert_with(|| (parent_occurrence, Vec::new()));
            if grouped.0 != parent_occurrence {
                return Err(StableViewPlanError::Borrow(BorrowRefusal::InvalidEvidence));
            }
            grouped.1.push((index, requirement.clone()));
            continue;
        }
        let direct = caller_resources
            .directly_supporting_owned_entry(&requirement.fact, assumptions)
            .map(|(support, owned)| (support, owned.clone()));
        let Some((support, owned)) = direct.or_else(|| adapter_support(&requirement.fact)) else {
            return Err(StableViewPlanError::MissingResource(
                requirement.fact.clone(),
            ));
        };
        let owned = &owned;
        match owned.resource() {
            Resource::Footprint(_) | Resource::Parameter(_) | Resource::Emp | Resource::Star(_) => {
                continue;
            }
            Resource::PopulationAuthority(_)
            | Resource::Instance(_)
            | Resource::ConditionalMutexGuard(_)
            | Resource::MutexGuard(_)
            | Resource::MutexLive(_)
            | Resource::MutexUse(_)
            | Resource::Publication(_)
            | Resource::Iterated(_) => {
                return Err(StableViewPlanError::Borrow(
                    BorrowRefusal::UnsupportedResource,
                ));
            }
            Resource::Composite { .. } => {
                if caller_resources.owned_occurrences_for_fact(owned).len() != 1
                    || !composite_backings
                        .get(&support)
                        .is_some_and(|backing| backing.support == support && backing.head == *owned)
                {
                    return Err(StableViewPlanError::Borrow(
                        BorrowRefusal::UnsupportedResource,
                    ));
                }
            }
            Resource::Memory(_) | Resource::Token { .. } => {}
        }
        if requirement
            .fact
            .memory_range()
            .is_some_and(|range| range.constant_start().is_none() || range.constant_end().is_none())
        {
            // A symbolic view range is plannable exactly when one owned
            // occurrence already covers it: the entailment above is the
            // checked coverage witness, and the whole covering owner becomes
            // the borrow backing.  Law 8 forbids inferring anything else here,
            // so no residual split and no separation from a sibling
            // requirement is assumed; every requirement grouped under this
            // owner shares the one borrow.
            let Resource::Memory(_) = owned.resource() else {
                return Err(StableViewPlanError::UnsupportedPartition);
            };
            symbolic_covering_owner.insert(support, owned.clone());
        }
        grouped
            .entry(support)
            .or_default()
            .push((index, requirement.clone()));
    }

    let mut planned_views = Vec::<(usize, PlannedStableView)>::new();
    for (origin_support, group) in grouped {
        // A group that must serve a symbolic range is lent whole: one borrow
        // for the covering owner, one cluster holding every requirement it
        // supports.  Clustering by proven overlap is unavailable here, and
        // guessing that two symbolic ranges are separate would create two
        // escrows for bytes that unknown aliasing can share (law 8).  The
        // owner's authority is fully suspended, so nothing is left writable.
        if let Some(covering) = symbolic_covering_owner.get(&origin_support) {
            let cluster = group;
            let selected = covering.clone();
            let (support, owned) = residual
                .clone()
                .directly_supporting_owned_entry(&selected, assumptions)
                .map(|(support, owned)| (support, owned.clone()))
                .ok_or_else(|| StableViewPlanError::ConflictingRequirement(selected.clone()))?;
            if support != origin_support {
                // The exclusive reservations above already took this owner,
                // or an equal-looking occurrence would be lent instead of the
                // one the coverage was checked against.
                return Err(StableViewPlanError::ConflictingRequirement(selected));
            }
            let opening = if split_reborrowed_views {
                lend_owned_view_to_suspended_worker(
                    &mut planned_ledger,
                    &mut entry_transitions,
                    &mut residual,
                    &mut split_origins,
                    &mut parent_view_bindings,
                    &mut suspended_split_reborrows,
                    &selected,
                    support,
                    caller,
                    callee,
                    assumptions,
                )?
            } else {
                let opening = planned_ledger.lend(caller, callee, support, selected.clone())?;
                entry_transitions.push(opening.transition.clone());
                planned_ledger = planned_ledger.apply(&opening.transition)?;
                residual = residual
                    .without_selected_fact_with_origins(
                        support,
                        &selected,
                        assumptions,
                        &mut split_origins,
                    )
                    .ok_or_else(|| StableViewPlanError::MissingResource(owned.clone()))?;
                opening
            };
            borrow_roots.push((
                opening.scope,
                opening.borrow,
                opening.root_share,
                support,
                !split_reborrowed_views,
            ));
            escrowed_owners.push(selected.clone());
            protected_escrows.insert(
                support,
                RecoveredEscrow::from_borrow(
                    &planned_ledger,
                    opening.borrow,
                    selected.clone(),
                    support,
                    None,
                ),
            );
            if let Some(binding) = parent_view_bindings.get(&support)
                && binding.hold.is_some()
            {
                escrowed_holds.insert(support, binding.clone());
            }
            let mut owner_occurrences = BTreeMap::<BorrowBinding, ResourceOccurrenceId>::new();
            for (index, requirement) in cluster {
                let description = planned_ledger
                    .describe_view(opening.borrow, requirement.fact.clone(), assumptions)
                    .map_err(|_| {
                        StableViewPlanError::ConflictingRequirement(requirement.fact.clone())
                    })?;
                let binding = BorrowBinding {
                    borrow: opening.borrow,
                    scope: opening.scope,
                    share: opening.root_share,
                    support,
                    viewed: requirement.fact.clone(),
                    hold: None,
                };
                let (next_resources, occurrence) = callee_resources
                    .try_compose_with_fact_with_occurrence(requirement.fact.clone(), assumptions)
                    .map_err(|error| composition_conflict(error, &requirement.fact))?;
                let occurrence = occurrence
                    .or_else(|| owner_occurrences.get(&binding).copied())
                    .or_else(|| {
                        callee_view_bindings
                            .select_bound_view(&requirement.fact, &next_resources, assumptions)
                            .filter(|occurrence| {
                                callee_view_bindings.get(occurrence) == Some(&binding)
                            })
                    })
                    .ok_or(StableViewPlanError::InvalidResidual)?;
                // Record the dependency on the occurrence itself, not just in
                // the sidecar: normalization must not merge two adjacent bound
                // views into one fact whose occurrence no requirement can then
                // find again.
                callee_resources =
                    next_resources.with_borrow_dependency(occurrence, binding.clone());
                owner_occurrences.insert(binding.clone(), occurrence);
                callee_view_bindings = callee_view_bindings.with_inserted(occurrence, binding);
                planned_views.push((
                    index,
                    PlannedStableView {
                        requirement,
                        support,
                        borrow: opening.borrow,
                        scope: opening.scope,
                        share: opening.root_share,
                        description,
                    },
                ));
            }
            continue;
        }
        let mut clusters: Vec<Vec<(usize, CheckedResourceFact)>> = Vec::new();
        // Keep the union beside each memory cluster.  Recomputing it by
        // walking the whole cluster on every merge made a chain of
        // overlapping views quadratic in the number of clauses.
        let mut cluster_unions: Vec<Option<MemoryRange>> = Vec::new();
        let mut memory_items = Vec::new();
        let mut non_memory_clusters = BTreeMap::<Resource, usize>::new();
        for item in group {
            if let Resource::Composite { .. } = item.1.fact.resource() {
                let resource = item.1.fact.resource().clone();
                let cluster_index = *non_memory_clusters.entry(resource).or_insert_with(|| {
                    clusters.push(Vec::new());
                    cluster_unions.push(None);
                    clusters.len() - 1
                });
                clusters[cluster_index].push(item);
                continue;
            }
            let Some(range) = item.1.fact.memory_range().cloned() else {
                if !matches!(item.1.fact.resource(), Resource::Token { .. }) {
                    return Err(StableViewPlanError::Borrow(
                        BorrowRefusal::UnsupportedResource,
                    ));
                }
                let resource = item.1.fact.resource().clone();
                let cluster_index = *non_memory_clusters.entry(resource).or_insert_with(|| {
                    clusters.push(Vec::new());
                    cluster_unions.push(None);
                    clusters.len() - 1
                });
                clusters[cluster_index].push(item);
                continue;
            };
            if range.constant_start().is_none() || range.constant_end().is_none() {
                return Err(StableViewPlanError::UnsupportedPartition);
            }
            memory_items.push((item, range));
        }

        // Connected components of concrete ranges can be found by sorting
        // each base/element-width family once and extending only the latest
        // component.  This avoids comparing every new view with every old
        // cluster while preserving transitive overlap decisions.
        memory_items.sort_by(|(_, left), (_, right)| {
            left.base()
                .cmp(right.base())
                .then_with(|| left.element_width().cmp(&right.element_width()))
                .then_with(|| left.constant_start().cmp(&right.constant_start()))
                .then_with(|| left.constant_end().cmp(&right.constant_end()))
        });
        for (item, range) in memory_items {
            let can_extend = cluster_unions
                .last()
                .and_then(Option::as_ref)
                .and_then(|union| concrete_memory_union(union, &range));
            if let Some(union) = can_extend {
                clusters
                    .last_mut()
                    .expect("memory cluster exists")
                    .push(item);
                *cluster_unions.last_mut().expect("memory union exists") = Some(union);
            } else {
                clusters.push(vec![item]);
                cluster_unions.push(Some(range));
            }
        }

        for (cluster, cluster_union) in clusters.into_iter().zip(cluster_unions) {
            let selected = if cluster
                .first()
                .and_then(|(_, item)| item.fact.memory_range())
                .is_some()
            {
                let union = cluster_union.ok_or(StableViewPlanError::UnsupportedPartition)?;
                ResourceFact::own_memory(union)
            } else if cluster
                .first()
                .is_some_and(|(_, item)| matches!(item.fact.resource(), Resource::Composite { .. }))
            {
                let required = cluster
                    .first()
                    .map(|(_, item)| &item.fact)
                    .ok_or(StableViewPlanError::UnsupportedPartition)?;
                let residual_for_selection = residual.clone();
                // The adapter's head is a different composite from the
                // clause, so select it by the checked backing and then take
                // the residual's own occurrence of that head.
                let (support, owned) = if let Some((support, _)) = adapter_support(required) {
                    let owned = residual_for_selection
                        .owned_fact_for_occurrence(support)
                        .ok_or_else(|| {
                            StableViewPlanError::ConflictingRequirement(required.clone())
                        })?;
                    (support, owned)
                } else {
                    residual_for_selection
                        .directly_supporting_owned_entry(required, assumptions)
                        .ok_or_else(|| {
                            StableViewPlanError::ConflictingRequirement(required.clone())
                        })?
                };
                if !composite_backings.contains_key(&support) {
                    return Err(StableViewPlanError::Borrow(
                        BorrowRefusal::UnsupportedResource,
                    ));
                }
                owned.clone()
            } else {
                let resource = cluster
                    .first()
                    .map(|(_, item)| item.fact.resource().clone())
                    .ok_or(StableViewPlanError::UnsupportedPartition)?;
                ResourceFact::own(Resource::Token {
                    name: match resource {
                        Resource::Token { ref name, .. } => name.clone(),
                        _ => return Err(StableViewPlanError::UnsupportedPartition),
                    },
                    arguments: match resource {
                        Resource::Token { arguments, .. } => arguments,
                        _ => return Err(StableViewPlanError::UnsupportedPartition),
                    },
                })
            };
            let Some((support, owned)) = residual
                .clone()
                .directly_supporting_owned_entry(&selected, assumptions)
                .map(|(support, owned)| (support, owned.clone()))
            else {
                return Err(StableViewPlanError::ConflictingRequirement(selected));
            };
            // Splitting constructs this relation while creating each residual.
            // Do not infer it from coverage or absence of another supplier.
            if split_origins.origin_of(support) != origin_support {
                return Err(StableViewPlanError::ConflictingRequirement(selected));
            }
            // The checked supplier owns this slice in its original pointer
            // domain. Keep that domain in escrow; the callee's view may have
            // selected a known member bounds instead.
            let selected = match (selected, owned.memory_own_range()) {
                (ResourceFact::Own(Resource::Memory(range), quantity), Some(source)) => {
                    ResourceFact::Own(Resource::Memory(range.with_carrier_of(source)), quantity)
                }
                (selected, _) => selected,
            };
            let suspended_owned_reader =
                split_reborrowed_views && selected.memory_own_range().is_some();
            let opening = if suspended_owned_reader {
                lend_owned_view_to_suspended_worker(
                    &mut planned_ledger,
                    &mut entry_transitions,
                    &mut residual,
                    &mut split_origins,
                    &mut parent_view_bindings,
                    &mut suspended_split_reborrows,
                    &selected,
                    support,
                    caller,
                    callee,
                    assumptions,
                )?
            } else if let Some(backing) = composite_backings.get(&support) {
                // The entry partition still contains the owners reserved for
                // the call. Check only the selected frontier against it, so
                // an owned requirement cannot overlap a composite view even
                // after reservation removed it from the residual. The
                // frontier's internal partition was checked at expansion.
                // A materialized adapter already consumed these pieces
                // from this partition before inserting the head. Its
                // restoration recipe carries that separation through the
                // lend. The ordinary and folded-owner adapter paths still
                // check the boundary for their described backing.
                if backing.restored.is_empty() {
                    match caller_resources
                        .checked_frontier_boundary_conflict(&backing.pieces, assumptions)
                    {
                        Ok(None) => {}
                        Ok(Some(_)) => {
                            return Err(StableViewPlanError::ConflictingRequirement(selected));
                        }
                        Err(error) => return Err(composition_conflict(error, &selected)),
                    }
                }
                planned_ledger.lend_composite(
                    caller,
                    callee,
                    support,
                    selected.clone(),
                    backing.clone(),
                )?
            } else {
                planned_ledger.lend(caller, callee, support, selected.clone())?
            };
            if !suspended_owned_reader {
                entry_transitions.push(opening.transition.clone());
                planned_ledger = planned_ledger.apply(&opening.transition)?;
                residual = residual
                    .without_selected_fact_with_origins(
                        support,
                        &selected,
                        assumptions,
                        &mut split_origins,
                    )
                    .ok_or_else(|| StableViewPlanError::MissingResource(owned.clone()))?;
            }
            borrow_roots.push((
                opening.scope,
                opening.borrow,
                opening.root_share,
                support,
                !suspended_owned_reader,
            ));
            // What the caller actually holds across the call: for an adapter
            // lend the head is a name the planner gave to owned facts the
            // caller had, so those facts are the honest escrow record and
            // what recovery hands back.
            match composite_backings
                .get(&support)
                .filter(|backing| !backing.restored.is_empty())
            {
                Some(backing) => {
                    escrowed_owners.extend(backing.restored.iter().cloned());
                    let restored = RecoveredEscrow::materialized(support, &backing.restored);
                    for member in &restored {
                        protected_escrows.insert(member.occurrence(), member.clone());
                    }
                    adapter_restorations.insert(opening.borrow, restored);
                }
                None => {
                    escrowed_owners.push(selected.clone());
                    protected_escrows.insert(
                        support,
                        RecoveredEscrow::from_borrow(
                            &planned_ledger,
                            opening.borrow,
                            selected.clone(),
                            support,
                            None,
                        ),
                    );
                }
            }
            if let Some(binding) = parent_view_bindings.get(&support)
                && binding.hold.is_some()
            {
                escrowed_holds.insert(support, binding.clone());
            }
            let mut owner_occurrences = BTreeMap::<BorrowBinding, ResourceOccurrenceId>::new();
            for (index, requirement) in cluster {
                let description = planned_ledger
                    .describe_view(opening.borrow, requirement.fact.clone(), assumptions)
                    .map_err(|_| {
                        StableViewPlanError::ConflictingRequirement(requirement.fact.clone())
                    })?;
                let binding = BorrowBinding {
                    borrow: opening.borrow,
                    scope: opening.scope,
                    share: opening.root_share,
                    support,
                    viewed: requirement.fact.clone(),
                    hold: None,
                };
                let (next_resources, occurrence) = callee_resources
                    .try_compose_with_fact_with_occurrence(requirement.fact.clone(), assumptions)
                    .map_err(|error| composition_conflict(error, &requirement.fact))?;
                let occurrence = occurrence
                    .or_else(|| owner_occurrences.get(&binding).copied())
                    .or_else(|| {
                        callee_view_bindings
                            .select_bound_view(&requirement.fact, &next_resources, assumptions)
                            .filter(|occurrence| {
                                callee_view_bindings.get(occurrence) == Some(&binding)
                            })
                    })
                    .ok_or(StableViewPlanError::InvalidResidual)?;
                // Record the dependency on the occurrence itself, not just in
                // the sidecar: normalization must not merge two adjacent bound
                // views into one fact whose occurrence no requirement can then
                // find again.
                callee_resources =
                    next_resources.with_borrow_dependency(occurrence, binding.clone());
                owner_occurrences.insert(binding.clone(), occurrence);
                callee_view_bindings = callee_view_bindings.with_inserted(occurrence, binding);
                planned_views.push((
                    index,
                    PlannedStableView {
                        requirement,
                        support,
                        borrow: opening.borrow,
                        scope: opening.scope,
                        share: opening.root_share,
                        description,
                    },
                ));
            }
        }
    }
    for (binding, (parent_occurrence, group)) in rebound {
        let worker_binding = if split_reborrowed_views {
            let (split, retained, worker) =
                planned_ledger.split(binding.share, caller, caller, caller)?;
            planned_ledger = planned_ledger.apply(&split)?;
            entry_transitions.push(split);
            let retained_binding = BorrowBinding {
                share: retained,
                ..binding.clone()
            };
            parent_view_bindings =
                parent_view_bindings.with_inserted(parent_occurrence, retained_binding.clone());
            residual = residual.with_borrow_dependency(parent_occurrence, retained_binding);
            BorrowBinding {
                share: worker,
                ..binding.clone()
            }
        } else {
            binding.clone()
        };
        let opening = planned_ledger.reborrow(worker_binding.clone(), caller, callee)?;
        entry_transitions.push(opening.transition.clone());
        planned_ledger = planned_ledger.apply(&opening.transition)?;
        let child_binding = BorrowBinding {
            borrow: opening.borrow,
            scope: opening.scope,
            share: opening.root_share,
            support: binding.support,
            viewed: binding.viewed.clone(),
            hold: None,
        };
        borrow_roots.push((
            opening.scope,
            opening.borrow,
            opening.root_share,
            binding.support,
            false,
        ));
        rebound_parents.insert(opening.borrow, binding.clone());
        if split_reborrowed_views {
            suspended_split_reborrows
                .insert(opening.borrow, (parent_occurrence, worker_binding.share));
        }
        let mut child_occurrence = None;
        for (index, requirement) in group {
            // Membership in this group already carries the coverage checked
            // against this exact parent binding above. Reborrow preserves that
            // permitted view, so its child description keeps the same checked
            // restriction without asking the resource algebra again.
            let (next_resources, occurrence) = callee_resources
                .try_compose_with_fact_with_occurrence(requirement.fact.clone(), assumptions)
                .map_err(|error| composition_conflict(error, &requirement.fact))?;
            let occurrence = occurrence
                .or(child_occurrence)
                .or_else(|| {
                    callee_view_bindings
                        .select_bound_view(&requirement.fact, &next_resources, assumptions)
                        .filter(|occurrence| {
                            callee_view_bindings.get(occurrence) == Some(&child_binding)
                        })
                })
                .ok_or(StableViewPlanError::InvalidResidual)?;
            callee_resources =
                next_resources.with_borrow_dependency(occurrence, child_binding.clone());
            child_occurrence = Some(occurrence);
            callee_view_bindings =
                callee_view_bindings.with_inserted(occurrence, child_binding.clone());
            let description = StableViewDescription {
                viewed: requirement.fact.clone(),
                ..opening.description.clone()
            };
            planned_views.push((
                index,
                PlannedStableView {
                    requirement,
                    support: binding.support,
                    borrow: opening.borrow,
                    scope: opening.scope,
                    share: opening.root_share,
                    description,
                },
            ));
        }
    }
    planned_views.sort_by_key(|(index, _)| *index);
    stable_views.extend(planned_views.into_iter().map(|(_, view)| view));

    let exclusive_call = if exclusive_supports.is_empty() || split_reborrowed_views {
        None
    } else {
        let (binding, transition) =
            planned_ledger.open_exclusive_call(caller, callee, exclusive_supports)?;
        planned_ledger = planned_ledger.apply(&transition)?;
        entry_transitions.push(transition);
        Some(binding)
    };
    Ok(StableViewTransferPlan {
        exclusive_call,
        caller_resources_after_requirements: residual,
        callee_resources,
        transferred_ownership,
        canonical_transferred_ownership,
        transferred_ownership_sources,
        stable_views,
        memory_effects,
        reserved_ownership_supports,
        ledger: planned_ledger,
        entry_transitions,
        mutex_uses,
        mutex_use_requirements,
        callee_view_bindings,
        parent_view_bindings: parent_view_bindings.clone(),
        parent_ledger: ledger.clone(),
        caller,
        callee,
        borrow_roots,
        escrowed_owners,
        escrowed_holds,
        transferred_holds,
        rebound_parents,
        suspended_split_reborrows,
        suspended_local_parents: BTreeMap::new(),
        suspended_local_reborrows: BTreeMap::new(),
        adapter_restorations,
        protected_escrows,
    })
}

impl StableViewTransferPlan {
    /// Both ordinary returns and joins must surrender the callee's exact
    /// mutex-use shares before recovery restores the lender's authority.
    /// Only the remaining resources are outputs of the call.
    pub(super) fn without_returned_mutex_uses(
        &self,
        mut resources: ResourceContext,
        assumptions: &PureFactContext,
    ) -> Result<ResourceContext, &ResourceFact> {
        for usage in self.mutex_use_requirements.values() {
            resources = resources
                .without_fact_delaying_normalization(usage, assumptions)
                .ok_or(usage)?;
        }
        Ok(resources)
    }

    /// Add the call's implicit local views to the same checked entry trace as
    /// explicit resources. No owned fact is inserted into either context.
    #[cfg(test)]
    pub(crate) fn lend_local_views(
        &mut self,
        memory: &super::SymbolicMemory,
        requirements: &[CheckedResourceFact],
        assumptions: &PureFactContext,
    ) -> Result<(), StableViewPlanError> {
        self.lend_local_views_with_worker_shares(memory, requirements, assumptions, None)
    }

    pub(crate) fn lend_local_views_with_worker_shares(
        &mut self,
        memory: &super::SymbolicMemory,
        requirements: &[CheckedResourceFact],
        assumptions: &PureFactContext,
        existing: Option<&BTreeMap<ResourceFact, BorrowBinding>>,
    ) -> Result<(), StableViewPlanError> {
        let mut seen = std::collections::BTreeSet::new();
        for requirement in requirements {
            crate::instrumentation::record_deterministic_work(1);
            if !seen.insert(requirement.fact.clone()) {
                continue;
            }
            let backing = LocalViewBacking::check(memory, &requirement.fact, assumptions)
                .ok_or_else(|| StableViewPlanError::MissingResource(requirement.fact.clone()))?;
            let (resources, occurrence) = self
                .callee_resources
                .clone()
                .try_compose_with_fact_with_occurrence(requirement.fact.clone(), assumptions)
                .map_err(|error| composition_conflict(error, &requirement.fact))?;
            let support = occurrence.ok_or(StableViewPlanError::InvalidResidual)?;
            if let Some(existing) = existing {
                let parent = if let Some(binding) = existing.get(&requirement.fact) {
                    self.ledger
                        .validate_view_binding(binding.clone(), self.caller)?;
                    binding.clone()
                } else {
                    // Only the first worker opens the local root. The parent
                    // keeps its close right and a share, without receiving an
                    // owned or viewed resource fact.
                    backing.check_admission(&self.ledger, assumptions)?;
                    let opening = self.ledger.open_borrowed_root(
                        self.caller,
                        support,
                        requirement.fact.clone(),
                        None,
                        Some((self.caller, backing)),
                    )?;
                    self.ledger = self.ledger.apply(&opening.transition)?;
                    self.entry_transitions.push(opening.transition);
                    BorrowBinding {
                        borrow: opening.borrow,
                        scope: opening.scope,
                        share: opening.root_share,
                        support,
                        viewed: requirement.fact.clone(),
                        hold: None,
                    }
                };
                let (split, retained, worker) =
                    self.ledger
                        .split(parent.share, self.caller, self.caller, self.caller)?;
                self.ledger = self.ledger.apply(&split)?;
                self.entry_transitions.push(split);
                let worker_binding = BorrowBinding {
                    share: worker,
                    ..parent.clone()
                };
                let opening = self
                    .ledger
                    .reborrow(worker_binding, self.caller, self.callee)?;
                self.ledger = self.ledger.apply(&opening.transition)?;
                self.entry_transitions.push(opening.transition);
                let child_binding = BorrowBinding {
                    borrow: opening.borrow,
                    scope: opening.scope,
                    share: opening.root_share,
                    support: parent.support,
                    viewed: requirement.fact.clone(),
                    hold: None,
                };
                self.callee_resources =
                    resources.with_borrow_dependency(support, child_binding.clone());
                self.callee_view_bindings = self
                    .callee_view_bindings
                    .with_inserted(support, child_binding);
                self.borrow_roots.push((
                    opening.scope,
                    opening.borrow,
                    opening.root_share,
                    support,
                    false,
                ));
                self.stable_views.push(PlannedStableView {
                    requirement: requirement.clone(),
                    support,
                    borrow: opening.borrow,
                    scope: opening.scope,
                    share: opening.root_share,
                    description: opening.description,
                });
                self.suspended_local_parents.insert(
                    requirement.fact.clone(),
                    BorrowBinding {
                        share: retained,
                        ..parent
                    },
                );
                self.suspended_local_reborrows
                    .insert(opening.borrow, (requirement.fact.clone(), worker));
                continue;
            }
            // An ordinary local borrow closes with its call. New local
            // authority cannot bypass an existing borrow.
            backing.check_admission(&self.parent_ledger, assumptions)?;
            let opening = self.ledger.open_borrowed_root(
                self.callee,
                support,
                requirement.fact.clone(),
                None,
                Some((self.caller, backing)),
            )?;
            self.ledger = self.ledger.apply(&opening.transition)?;
            self.entry_transitions.push(opening.transition);
            let binding = BorrowBinding {
                borrow: opening.borrow,
                scope: opening.scope,
                share: opening.root_share,
                support,
                viewed: requirement.fact.clone(),
                hold: None,
            };
            self.callee_resources = resources.with_borrow_dependency(support, binding.clone());
            self.callee_view_bindings = self.callee_view_bindings.with_inserted(support, binding);
            self.borrow_roots.push((
                opening.scope,
                opening.borrow,
                opening.root_share,
                support,
                false,
            ));
            self.stable_views.push(PlannedStableView {
                requirement: requirement.clone(),
                support,
                borrow: opening.borrow,
                scope: opening.scope,
                share: opening.root_share,
                description: opening.description,
            });
        }
        Ok(())
    }

    pub(crate) fn caller_ledger(&self) -> &BorrowLedger {
        &self.parent_ledger
    }

    pub(crate) fn suspended_local_parents(&self) -> &BTreeMap<ResourceFact, BorrowBinding> {
        &self.suspended_local_parents
    }

    pub(crate) fn caller_participant(&self) -> BorrowParticipantId {
        self.caller
    }

    pub(crate) fn caller_view_bindings_after_requirements(&self) -> &BorrowBindings {
        &self.parent_view_bindings
    }

    pub(crate) fn callee_participant(&self) -> BorrowParticipantId {
        self.callee
    }

    pub(crate) fn has_stable_views(&self) -> bool {
        !self.stable_views.is_empty()
    }

    pub(crate) fn stable_views(&self) -> &[PlannedStableView] {
        &self.stable_views
    }

    /// The owned facts a lend escrowed out of the caller residual. Recovery
    /// composes each one back, so a caller-side check on the residual has to
    /// read them too or it will treat lent ownership as gone.
    pub(crate) fn escrowed_owners(&self) -> &[ResourceFact] {
        &self.escrowed_owners
    }

    pub(crate) fn callee_view_bindings(&self) -> &BorrowBindings {
        &self.callee_view_bindings
    }

    /// Closes every unmodified root share and returns the exact escrowed
    /// ownership to the residual caller context.
    /// Recovers the call's borrows. `escaping` names the borrows a produced
    /// borrowing composite keeps open, with that composite's head fact; such
    /// a borrow is not ended (an escrowed owner stays escrowed) and the caller
    /// receives a hold binding for the head instead. `consumed_holds` are the
    /// hold bindings of owned composites the callee consumed without
    /// returning: their holds are released, and a root the caller can then
    /// close is ended and its owner recovered (step 7).
    #[cfg(test)]
    pub(crate) fn recover_stable_views(
        self,
        assumptions: &PureFactContext,
        escaping: &BTreeMap<BorrowId, Vec<EscapingBorrow>>,
        consumed_holds: &[BorrowBinding],
    ) -> Result<StableViewRecovery, StableViewPlanError> {
        self.recover_stable_views_impl(assumptions, escaping, consumed_holds, false, false)
    }

    /// Recover directly into the constructed call return, preserving its
    /// output occurrences and projections. This establishes only the missing
    /// output/escrow boundary; it does not rebuild the captured entry frame.
    pub(in crate::kernel) fn recover_returned_views(
        self,
        resources: ResourceContext,
        boundary: &crate::kernel::functions::EscrowRecoveryBoundary,
        assumptions: &PureFactContext,
        escaping: &BTreeMap<BorrowId, Vec<EscapingBorrow>>,
        consumed_holds: &[BorrowBinding],
    ) -> Result<StableViewRecovery, super::RuntimeError> {
        let mut recovery = self
            .recover_stable_views_impl(assumptions, escaping, consumed_holds, false, true)
            .map_err(|error| {
                error
                    .borrow_diagnostic(BorrowRefusalOperation::Recovery)
                    .map(|diagnostic| super::RuntimeError::BorrowRefusal(Box::new(diagnostic)))
                    .unwrap_or_else(|| {
                        super::RuntimeError::FunctionContract(
                            "stable-view call recovery refused".into(),
                        )
                    })
            })?;
        let (resources, bindings) =
            recovery.restore_returned_escrows(resources, boundary, assumptions)?;
        recovery.resources = resources;
        recovery.recovered_hold_occurrences = bindings;
        Ok(recovery)
    }

    pub(crate) fn escrowed_hold(&self, source: &PlannedStableView) -> Option<&BorrowBinding> {
        self.escrowed_holds.get(&source.support)
    }

    pub(crate) fn supports_explicit_view_escape(&self, source: &PlannedStableView) -> bool {
        !self.adapter_restorations.contains_key(&source.borrow)
            && !self.escrowed_holds.contains_key(&source.support)
    }

    pub(crate) fn supports_suspended_memory_recovery(&self) -> bool {
        self.transferred_holds.is_empty()
            && self.escrowed_holds.is_empty()
            && self.adapter_restorations.is_empty()
    }

    /// Recover only this suspended call's borrows against the parent's current
    /// context. Other children may have opened borrows since entry, so recovery
    /// must keep the checked terminal ledger, never restore the entry state.
    #[cfg(test)]
    pub(crate) fn recover_suspended_views(
        self,
        ledger: BorrowLedger,
        resources: ResourceContext,
        bindings: BorrowBindings,
        local_bindings: BTreeMap<ResourceFact, BorrowBinding>,
        assumptions: &PureFactContext,
    ) -> Result<StableViewRecovery, StableViewPlanError> {
        self.recover_suspended_views_with_entry_partition(
            ledger,
            resources,
            bindings,
            local_bindings,
            None,
            assumptions,
        )
    }

    pub(in crate::kernel) fn recover_suspended_views_with_entry_partition(
        mut self,
        ledger: BorrowLedger,
        resources: ResourceContext,
        bindings: BorrowBindings,
        local_bindings: BTreeMap<ResourceFact, BorrowBinding>,
        partition: Option<super::functions::ReturnedEntryPartition>,
        assumptions: &PureFactContext,
    ) -> Result<StableViewRecovery, StableViewPlanError> {
        let additions = resources
            .new_owned_occurrences_from(&self.caller_resources_after_requirements)
            .ok_or(StableViewPlanError::InvalidResidual)?;
        let boundary =
            crate::kernel::functions::EscrowRecoveryBoundary::from_raw_outputs(additions)
                .with_entry_partition(partition);
        self.ledger = ledger;
        self.caller_resources_after_requirements = resources;
        self.parent_view_bindings = bindings;
        self.suspended_local_parents = local_bindings;
        let recovery =
            self.recover_stable_views_impl(assumptions, &BTreeMap::new(), &[], true, false)?;
        recovery
            .check_escrow_boundary(&recovery.resources, &boundary, assumptions)
            .map_err(|_| StableViewPlanError::InvalidResidual)?;
        Ok(recovery)
    }

    fn recover_stable_views_impl(
        self,
        assumptions: &PureFactContext,
        escaping: &BTreeMap<BorrowId, Vec<EscapingBorrow>>,
        consumed_holds: &[BorrowBinding],
        mut keep_terminal: bool,
        defer_restoration: bool,
    ) -> Result<StableViewRecovery, StableViewPlanError> {
        // Recovery changes only this call's escrow. Normalizing the ambient
        // frame would rebuild unrelated resource indexes at every child join.
        let restore_resource = |resources: ResourceContext, member: &RecoveredEscrow| {
            if defer_restoration {
                return Ok(resources);
            }
            resources
                .restore_checked_escrow(member, assumptions)
                .map_err(|error| composition_conflict(error, member.fact()))
        };
        self.validate_exclusive_reservation()?;
        let parent_ledger = self.parent_ledger;
        let borrow_roots = self.borrow_roots.clone();
        let mut ledger = self.ledger;
        let mut resources = self.caller_resources_after_requirements;
        let mut view_bindings = self.parent_view_bindings.clone();
        let mut local_view_updates = BTreeMap::new();
        let mut transitions = Vec::new();
        let mut restorations = Vec::new();
        let mut mutex_authority_updates = Vec::new();
        let mut pending_holds: Vec<(&[EscapingBorrow], BorrowBinding)> = Vec::new();
        for (scope, borrow, root, support, recoverable) in borrow_roots.into_iter().rev() {
            let transfer = ledger.transfer(root, self.callee, self.caller)?;
            ledger = ledger.apply(&transfer)?;
            transitions.push(transfer);
            if let Some(heads) = escaping.get(&borrow) {
                if recoverable
                    || (ledger
                        .storage
                        .data
                        .borrows
                        .get(&borrow)
                        .is_some_and(|record| {
                            matches!(record.origin, BorrowOrigin::LocalStorage(_))
                        })
                        && heads.iter().all(|head| head.head.is_view())
                        && !self.suspended_local_reborrows.contains_key(&borrow))
                {
                    // Keep the caller's escrow or implicit local authority
                    // suspended under the returned occurrence's hold.
                    for head in heads {
                        pending_holds.push((
                            std::slice::from_ref(head),
                            BorrowBinding {
                                borrow,
                                scope,
                                share: root,
                                support,
                                viewed: head.root_permission.clone(),
                                hold: None,
                            },
                        ));
                    }
                    keep_terminal = true;
                    continue;
                }
                // The caller lent a view of its own: the child ends as usual
                // and the composite holds the caller's parent binding.
                let end = ledger.end(scope, self.caller)?;
                ledger = ledger.apply(&end)?;
                transitions.push(end);
                let parent = self.rebound_parents.get(&borrow).cloned().ok_or(
                    StableViewPlanError::Borrow(BorrowRefusal::MissingBorrowBinding),
                )?;
                pending_holds.push((heads, parent));
                continue;
            }
            let end = ledger.end(scope, self.caller)?;
            ledger = ledger.apply(&end)?;
            transitions.push(end);
            if let Some((fact, worker_share)) = self.suspended_local_reborrows.get(&borrow) {
                let binding = self.suspended_local_parents.get(fact).cloned().ok_or(
                    StableViewPlanError::Borrow(BorrowRefusal::MissingBorrowBinding),
                )?;
                ledger.validate_view_binding(binding.clone(), self.caller)?;
                let (joined, merged_share, joins) =
                    ledger.join_available_share_ancestors(*worker_share, self.caller)?;
                ledger = joined;
                transitions.extend(joins);
                let updated = if ledger.scope_can_end(binding.scope, self.caller) {
                    let close = ledger.end(binding.scope, self.caller)?;
                    ledger = ledger.apply(&close)?;
                    transitions.push(close);
                    None
                } else if ledger
                    .validate_view_binding(binding.clone(), self.caller)
                    .is_ok()
                {
                    Some(binding)
                } else {
                    let updated = BorrowBinding {
                        share: merged_share,
                        ..binding
                    };
                    ledger.validate_view_binding(updated.clone(), self.caller)?;
                    Some(updated)
                };
                local_view_updates.insert(fact.clone(), updated);
            }
            if let Some((occurrence, worker_share)) = self.suspended_split_reborrows.get(&borrow) {
                let binding =
                    view_bindings
                        .get(occurrence)
                        .cloned()
                        .ok_or(StableViewPlanError::Borrow(
                            BorrowRefusal::MissingBorrowBinding,
                        ))?;
                ledger.validate_view_binding(binding.clone(), self.caller)?;
                let (joined, merged_share, joins) =
                    ledger.join_available_share_ancestors(*worker_share, self.caller)?;
                ledger = joined;
                transitions.extend(joins);
                if ledger.borrow_is_recoverable_by(binding.borrow, self.caller)
                    && ledger.scope_can_end(binding.scope, self.caller)
                {
                    let close = ledger.end(binding.scope, self.caller)?;
                    ledger = ledger.apply(&close)?;
                    transitions.push(close);
                    let (recover, escrow, recovered_support) =
                        ledger.recover(binding.borrow, self.caller)?;
                    ledger = ledger.apply(&recover)?;
                    transitions.push(recover);
                    if recovered_support != binding.support {
                        return Err(StableViewPlanError::Borrow(BorrowRefusal::InvalidEvidence));
                    }
                    resources = resources
                        .without_bound_view_occurrence(*occurrence, &binding)
                        .ok_or(StableViewPlanError::InvalidResidual)?;
                    view_bindings = view_bindings.without(*occurrence);
                    let member = RecoveredEscrow::from_borrow(
                        &ledger,
                        binding.borrow,
                        escrow.clone(),
                        recovered_support,
                        None,
                    );
                    resources = restore_resource(resources, &member)?;
                    restorations.push(member);
                } else if ledger
                    .validate_view_binding(binding.clone(), self.caller)
                    .is_err()
                {
                    let binding = BorrowBinding {
                        share: merged_share,
                        ..binding
                    };
                    ledger.validate_view_binding(binding.clone(), self.caller)?;
                    view_bindings = view_bindings.with_inserted(*occurrence, binding.clone());
                    resources = resources.with_borrow_dependency(*occurrence, binding);
                }
            }
            if recoverable {
                let (recover, escrow, recovered_support) = ledger.recover(borrow, self.caller)?;
                ledger = ledger.apply(&recover)?;
                transitions.push(recover);
                if recovered_support != support {
                    return Err(StableViewPlanError::Borrow(BorrowRefusal::InvalidEvidence));
                }
                // An adapter lend escrowed a head the planner materialized
                // for this call. Recovery restores exactly the owned facts it
                // was materialized from, so a `views` requirement leaves the
                // caller's own packaging exactly as it found it.
                if let Some(restored) = self.adapter_restorations.get(&borrow) {
                    for member in restored {
                        resources = restore_resource(resources, member)?;

                        restorations.push(member.clone());
                    }
                    continue;
                }
                let hold_binding = self.escrowed_holds.get(&recovered_support).cloned();
                let member = RecoveredEscrow::from_borrow(
                    &ledger,
                    borrow,
                    escrow.clone(),
                    recovered_support,
                    hold_binding.clone(),
                );
                resources = restore_resource(resources, &member)?;
                restorations.push(member);
            }
        }
        // Consuming the remaining head releases its hold. The caller has
        // already excluded holds transferred to another returned head.
        let mut released_holds = BTreeSet::new();
        for binding in consumed_holds {
            let Some(hold) = binding.hold else {
                continue;
            };
            crate::instrumentation::record_deterministic_work(1);
            if !released_holds.insert(hold) {
                continue;
            }
            let (released, transition) = ledger.release_with_transition(hold, self.caller)?;
            ledger = released;
            transitions.push(transition);
            keep_terminal = true;
            if !ledger.scope_can_end(binding.scope, self.caller) {
                continue;
            }
            let end = ledger.end(binding.scope, self.caller)?;
            ledger = ledger.apply(&end)?;
            transitions.push(end);
            if ledger.borrow_is_recoverable_by(binding.borrow, self.caller) {
                let (recover, escrow, recovered_support) =
                    ledger.recover(binding.borrow, self.caller)?;
                ledger = ledger.apply(&recover)?;
                transitions.push(recover);
                let member = RecoveredEscrow::from_borrow(
                    &ledger,
                    binding.borrow,
                    escrow.clone(),
                    recovered_support,
                    None,
                );
                resources = restore_resource(resources, &member)?;
                restorations.push(member);
            }
        }
        for use_plan in self.mutex_uses.iter().rev() {
            if use_plan.is_suspended() {
                let returned = use_plan
                    .finish_suspended_checked_ledger(
                        ledger,
                        resources,
                        &use_plan.callee_resources,
                        assumptions,
                    )
                    .map_err(|error| match error {
                        mutex_calls::MutexUseCallError::Borrow(error) => {
                            StableViewPlanError::Borrow(error)
                        }
                        _ => StableViewPlanError::InvalidResidual,
                    })?;
                ledger = returned.ledger;
                resources = returned.caller_resources;
                mutex_authority_updates.extend(returned.authority_updates);
                transitions.extend(returned.exit_transitions);
                keep_terminal = true;
            } else {
                let returned = use_plan
                    .finish_checked_ledger(ledger, &use_plan.callee_resources, assumptions)
                    .map_err(|error| match error {
                        mutex_calls::MutexUseCallError::Borrow(error) => {
                            StableViewPlanError::Borrow(error)
                        }
                        _ => StableViewPlanError::InvalidResidual,
                    })?;
                ledger = returned.ledger;
                transitions.extend(returned.exit_transitions);
                let source = use_plan.source_resource().clone();
                let member = RecoveredEscrow::emitted(source.clone());
                resources = restore_resource(resources, &member)?;
                restorations.push(member);
            }
        }
        // Every scope in borrow_roots that this plan ended has just passed End
        // and Recover. End checks its indexed dependency set, so a registered
        // child would have refused before this checkpoint. When nothing
        // survives the call, the plan rolls back to the exact predecessor
        // root without a whole-ledger quiescence scan; a surviving (escaping)
        // borrow or a released hold keeps the terminal ledger, since the call
        // changed authority.
        if let Some(binding) = &self.exclusive_call {
            let transition = ledger.return_exclusive_call(binding, self.caller)?;
            ledger = ledger.apply(&transition)?;
            transitions.push(transition);
        }
        let terminal_ledger = ledger.clone();
        ledger = if keep_terminal { ledger } else { parent_ledger };
        let hold_base_ledger = ledger.clone();
        let mut hold_transitions = Vec::new();
        let mut escaped_holds = Vec::new();
        for (heads, binding) in pending_holds {
            // Each returned owner has its own lifetime. Releasing one must
            // not release the hold of another equal-looking occurrence.
            for head in heads {
                let (held, hold, transition) =
                    ledger.hold_with_transition(&binding, self.caller)?;
                ledger = held;
                hold_transitions.push(transition);
                escaped_holds.push(EscapedHold {
                    head: head.head.clone(),
                    occurrence: head.occurrence,
                    binding: BorrowBinding {
                        hold: Some(hold),
                        ..binding.clone()
                    },
                });
            }
        }
        let recovered_hold_occurrences = restorations
            .iter()
            .filter_map(|member| {
                member
                    .binding()
                    .map(|binding| (member.occurrence(), binding.clone()))
            })
            .collect();
        Ok(StableViewRecovery {
            ledger,
            terminal_ledger,
            hold_base_ledger,
            hold_transitions,
            resources,
            restorations,
            recovered_hold_occurrences,
            protected_escrows: self.protected_escrows,
            mutex_authority_updates,
            escaped_holds,
            view_bindings,
            local_view_updates,
            transitions,
        })
    }

    fn validate_exclusive_reservation(&self) -> Result<(), BorrowRefusal> {
        let recorded = self.ledger.storage.data.exclusive_holders.get(&self.callee);
        match &self.exclusive_call {
            None if recorded.is_none() => Ok(()),
            Some(binding) => {
                self.ledger.validate_exclusive_call(binding, self.callee)?;
                let reserved: BTreeSet<_> = self.reserved_ownership_supports.iter().collect();
                for reservation in binding.supports.iter() {
                    crate::instrumentation::record_deterministic_work(1);
                    if !reserved.contains(reservation)
                        || !self
                            .callee_resources
                            .satisfies_fact(&reservation.0, &PureFactContext::new())
                    {
                        return Err(BorrowRefusal::InvalidEvidence);
                    }
                }
                Ok(())
            }
            _ => Err(BorrowRefusal::InvalidEvidence),
        }
    }

    pub(crate) fn recheck_entry(
        &self,
        predecessor: &BorrowLedger,
    ) -> Result<BorrowLedger, BorrowRefusal> {
        self.validate_exclusive_reservation()?;
        let mut current = predecessor.clone();
        for transition in &self.entry_transitions {
            crate::instrumentation::record_deterministic_work(1);
            current = current.apply(transition)?;
        }
        (current == self.ledger)
            .then_some(current)
            .ok_or(BorrowRefusal::InvalidEvidence)
    }
}

fn concrete_memory_union(left: &MemoryRange, right: &MemoryRange) -> Option<MemoryRange> {
    // Every overlap decision is a named unit of planner work.  In
    // particular, the scaling gate must see candidate comparisons rather
    // than only the final number of clusters.
    crate::instrumentation::record_deterministic_work(1);
    if left.base() != right.base() || left.element_width() != right.element_width() {
        return None;
    }
    let left_start = left.constant_start()?;
    let left_end = left.constant_end()?;
    let right_start = right.constant_start()?;
    let right_end = right.constant_end()?;
    if left_start > left_end || right_start > right_end {
        return None;
    }
    if left_end < right_start || right_end < left_start {
        return None;
    }
    Some(MemoryRange::new_with_element_width(
        left.base().clone(),
        left_start.min(right_start).into(),
        left_end.max(right_end).into(),
        left.element_width(),
    ))
}

fn is_mutex_lifetime_owner(fact: &ResourceFact) -> bool {
    matches!(fact, ResourceFact::Own(Resource::MutexLive(_), quantity)
        if quantity.as_const() == Some(1))
}

impl BorrowLedger {
    pub(crate) fn new() -> Self {
        static NEXT_ARENA: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
        let arena = NEXT_ARENA.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        Self {
            storage: Arc::new(BorrowLedgerStorage {
                state: BorrowLedgerStateId::fresh(),
                data: BorrowLedgerData {
                    arena,
                    exclusive_calls: PersistentMap::default(),
                    exclusive_holders: PersistentMap::default(),
                    next_scope: 0,
                    next_borrow: 0,
                    next_share: 0,
                    next_hold: 0,
                    holds: PersistentMap::default(),
                    scopes: PersistentMap::default(),
                    borrows: PersistentMap::default(),
                    shares: PersistentMap::default(),
                    active_memory_index: PersistentMap::default(),
                    active_memory_subtree: PersistentMap::default(),
                    active_nonlocal_indexed_ranges: 0,
                    active_memory_borrows: 0,
                    active_footprint: Default::default(),
                    automatic_storage_borrows: PersistentMap::default(),
                    cache_memory_index: PersistentMap::default(),
                    cache_memory_subtree: PersistentMap::default(),
                    unindexed_memory: PersistentMap::default(),
                },
            }),
        }
    }

    pub(crate) fn fresh_participant(&self) -> Result<BorrowParticipantId, BorrowRefusal> {
        static NEXT_PARTICIPANT: std::sync::atomic::AtomicU64 =
            std::sync::atomic::AtomicU64::new(0);
        let participant = BorrowParticipantId {
            arena: self.storage.data.arena,
            ordinal: NEXT_PARTICIPANT.fetch_add(1, std::sync::atomic::Ordering::Relaxed),
        };
        Ok(participant)
    }

    pub(crate) fn is_pristine(&self) -> bool {
        let data = &self.storage.data;
        if !data.exclusive_calls.is_empty() || !data.exclusive_holders.is_empty() {
            return false;
        }
        data.next_scope == 0
            && data.next_borrow == 0
            && data.next_share == 0
            && data.scopes.is_empty()
            && data.borrows.is_empty()
            && data.shares.is_empty()
    }

    /// Stable identity for indexed evidence summaries.  The identity is
    /// opaque outside this module; it is only used to look up the exact
    /// predecessor root that a checked call named.
    pub(crate) fn state_identity(&self) -> u64 {
        self.storage.state.0
    }

    pub(crate) fn contains_participant(&self, participant: BorrowParticipantId) -> bool {
        self.storage.data.arena == participant.arena
    }

    pub(crate) fn lend(
        &self,
        lender: BorrowParticipantId,
        borrower: BorrowParticipantId,
        support: ResourceOccurrenceId,
        escrow: ResourceFact,
    ) -> Result<BorrowOpening, BorrowRefusal> {
        self.require_participant(lender)?;
        self.require_participant(borrower)?;
        if support == ResourceOccurrenceId::default() {
            return Err(BorrowRefusal::MissingBacking);
        }
        if !escrow.is_own() {
            return Err(BorrowRefusal::NotOwnership);
        }
        if !matches!(
            escrow.resource(),
            Resource::Memory(_) | Resource::Token { .. }
        ) {
            return Err(BorrowRefusal::UnsupportedResource);
        }
        let scope = BorrowScopeId {
            arena: self.storage.data.arena,
            ordinal: self.storage.data.next_scope,
        };
        let borrow = BorrowId {
            arena: self.storage.data.arena,
            ordinal: self.storage.data.next_borrow,
        };
        let root = BorrowShareId {
            arena: self.storage.data.arena,
            ordinal: self.storage.data.next_share,
        };
        let evidence = BorrowTransitionEvidence::Lend {
            lender,
            borrower,
            support,
            escrow: escrow.clone(),
            scope,
            borrow,
            root,
        };
        Ok(BorrowOpening {
            scope,
            borrow,
            root_share: root,
            description: StableViewDescription {
                borrow,
                support,
                viewed: ResourceFact::View(escrow.resource().clone()),
            },
            transition: self.issue(evidence)?,
        })
    }

    /// The mutex adapter consumes the actual resource occurrence before
    /// installing this successor. This opening grants lifetime use only;
    /// ordinary `lend` deliberately continues to reject mutex owners.
    #[cfg(test)]
    pub(crate) fn lend_mutex_use(
        &self,
        lender: BorrowParticipantId,
        borrower: BorrowParticipantId,
        support: ResourceOccurrenceId,
        escrow: ResourceFact,
    ) -> Result<(Self, MutexUseBorrow), BorrowRefusal> {
        let (ledger, borrow, _) =
            self.lend_mutex_use_with_transition(lender, borrower, support, escrow)?;
        Ok((ledger, borrow))
    }

    pub(crate) fn lend_mutex_use_with_transition(
        &self,
        lender: BorrowParticipantId,
        borrower: BorrowParticipantId,
        support: ResourceOccurrenceId,
        escrow: ResourceFact,
    ) -> Result<(Self, MutexUseBorrow, CheckedBorrowTransition), BorrowRefusal> {
        if !is_mutex_lifetime_owner(&escrow) {
            return Err(BorrowRefusal::UnsupportedResource);
        }
        let scope = BorrowScopeId {
            arena: self.storage.data.arena,
            ordinal: self.storage.data.next_scope,
        };
        let borrow = BorrowId {
            arena: self.storage.data.arena,
            ordinal: self.storage.data.next_borrow,
        };
        let root = BorrowShareId {
            arena: self.storage.data.arena,
            ordinal: self.storage.data.next_share,
        };
        let transition = self.issue(BorrowTransitionEvidence::Lend {
            lender,
            borrower,
            support,
            escrow,
            scope,
            borrow,
            root,
        })?;
        Ok((
            self.apply(&transition)?,
            MutexUseBorrow {
                scope,
                borrow,
                usage: MutexUseBinding(BorrowAuthorityBinding {
                    borrow,
                    scope,
                    share: root,
                    support,
                }),
            },
            transition,
        ))
    }

    /// Check possession of this scope, then consult the original escrow or
    /// modular input description by its indexed identity. Root shares may be
    /// pinned: the root's *scope*
    /// must remain live, but its holder need not be the current borrower.
    fn mutex_use_identity_description(
        &self,
        usage: MutexUseBinding,
        holder: BorrowParticipantId,
    ) -> Result<&ResourceFact, BorrowRefusal> {
        let record = self.validate_authority_binding(usage.0, holder)?;
        let root_id = record
            .mutex_root
            .ok_or(BorrowRefusal::MissingBorrowBinding)?;
        let root = self
            .storage
            .data
            .borrows
            .get(&root_id)
            .ok_or(BorrowRefusal::MissingBorrow)?;
        if !record.permitted.is_empty()
            || !record.memory_backing.is_empty()
            || root.mutex_root != Some(root_id)
            || root.support != record.support
            || root.recovered
            || !self
                .storage
                .data
                .scopes
                .get(&root.scope)
                .is_some_and(|scope| scope.active)
        {
            return Err(BorrowRefusal::MissingBorrowBinding);
        }
        root.mutex_identity_description()
            .ok_or(BorrowRefusal::MissingBorrowBinding)
    }

    /// Only the authenticated root's type is visible through reborrows.
    /// A bare address or a caller's requested type cannot augment this promise.
    pub(crate) fn mutex_use_protected_type(
        &self,
        usage: MutexUseBinding,
        holder: BorrowParticipantId,
    ) -> Result<Option<&ResourceDescription>, BorrowRefusal> {
        self.mutex_use_identity_description(usage, holder)?;
        let record = self.validate_authority_binding(usage.0, holder)?;
        let root = self
            .storage
            .data
            .borrows
            .get(
                &record
                    .mutex_root
                    .ok_or(BorrowRefusal::MissingBorrowBinding)?,
            )
            .ok_or(BorrowRefusal::MissingBorrow)?;
        Ok(root.assumed_mutex_protected.as_ref())
    }

    /// Describing the occurrence grants no ownership. The mutex adapter must
    /// insert or consume it as part of the checked borrow/state exchange.
    pub(crate) fn mutex_use_resource(
        &self,
        usage: MutexUseBinding,
        holder: BorrowParticipantId,
    ) -> Result<ResourceFact, BorrowRefusal> {
        let owner = self.mutex_use_identity_description(usage, holder)?;
        let Resource::MutexLive(identity) = owner.resource() else {
            return Err(BorrowRefusal::MissingBorrowBinding);
        };
        Ok(ResourceFact::own(Resource::MutexUse(
            super::MutexUseIdentity {
                binding: Some(usage),
                protected: self.mutex_use_protected_type(usage, holder)?.cloned(),
                initialization: identity.epoch,
                mutex: identity.mutex.clone(),
            },
        )))
    }

    /// End first, then describe the exact parent share the End transition
    /// restored. Neither the child receipt nor an equal pointer selects it.
    #[cfg(test)]
    pub(crate) fn end_mutex_reborrow_with_parent(
        &self,
        opening: &MutexUseBorrow,
        holder: BorrowParticipantId,
    ) -> Result<(Self, ResourceFact), BorrowRefusal> {
        let ended = self.end_mutex_reborrow(opening, holder)?;
        let child = self
            .storage
            .data
            .scopes
            .get(&opening.scope)
            .ok_or(BorrowRefusal::MissingScope)?;
        let parent_scope = child.parent.ok_or(BorrowRefusal::MissingScope)?;
        let parent = self
            .storage
            .data
            .scopes
            .get(&parent_scope)
            .ok_or(BorrowRefusal::MissingScope)?;
        let record = self
            .storage
            .data
            .borrows
            .get(&parent.borrow)
            .ok_or(BorrowRefusal::MissingBorrow)?;
        let usage = MutexUseBinding(BorrowAuthorityBinding {
            borrow: parent.borrow,
            scope: parent_scope,
            share: child.parent_share.ok_or(BorrowRefusal::MissingShare)?,
            support: record.support,
        });
        let resource = ended.mutex_use_resource(usage, holder)?;
        Ok((ended, resource))
    }

    /// Modular proof-entry assumption only: the caller guarantees this
    /// initialization's lifetime, but retains all closing and recovery rights.
    /// Call sites must lend/reborrow instead. The entry builder supplies the
    /// principal clause occurrence and installs the resulting use resource.
    #[cfg(test)]
    pub(crate) fn borrowed_mutex_use_input(
        &self,
        holder: BorrowParticipantId,
        support: ResourceOccurrenceId,
        mutex: super::Address,
    ) -> Result<(Self, MutexUseContractInput), BorrowRefusal> {
        self.borrowed_mutex_use_input_with_protected(holder, support, mutex, None)
    }

    pub(crate) fn borrowed_mutex_use_input_with_protected(
        &self,
        holder: BorrowParticipantId,
        support: ResourceOccurrenceId,
        mutex: super::Address,
        protected: Option<ResourceDescription>,
    ) -> Result<(Self, MutexUseContractInput), BorrowRefusal> {
        let arena = self.storage.data.arena;
        let scope = BorrowScopeId {
            arena,
            ordinal: self.storage.data.next_scope,
        };
        let borrow = BorrowId {
            arena,
            ordinal: self.storage.data.next_borrow,
        };
        let root = BorrowShareId {
            arena,
            ordinal: self.storage.data.next_share,
        };
        let transition = self.issue(BorrowTransitionEvidence::BorrowedMutexUseRoot {
            holder,
            support,
            mutex,
            protected,
            initialization: super::mutexes::MutexInitializationId::fresh()
                .map_err(|_| BorrowRefusal::IdentitySpaceExhausted)?,
            scope,
            borrow,
            root,
        })?;
        Ok((
            self.apply(&transition)?,
            MutexUseContractInput {
                holder,
                usage: MutexUseBinding(BorrowAuthorityBinding {
                    borrow,
                    scope,
                    share: root,
                    support,
                }),
            },
        ))
    }

    /// The selected share must be held and unpinned, with no guard hold in
    /// its scope. A child reborrow pins only its own share; siblings remain
    /// usable. Modular return separately requires every child to have ended.
    pub(crate) fn check_mutex_use_available(
        &self,
        usage: MutexUseBinding,
        holder: BorrowParticipantId,
        resources: &ResourceContext,
    ) -> Result<(), BorrowRefusal> {
        let fact = self.mutex_use_resource(usage, holder)?;
        let scope = self
            .storage
            .data
            .scopes
            .get(&usage.0.scope)
            .ok_or(BorrowRefusal::MissingScope)?;
        if !scope.holds.is_empty() {
            return Err(BorrowRefusal::ActiveDependency);
        }
        if resources.unique_owned_occurrence_for_fact(&fact).is_none() {
            return Err(BorrowRefusal::MissingBacking);
        }
        Ok(())
    }

    pub(crate) fn check_assumed_mutex_use_return(
        &self,
        usage: MutexUseBinding,
        holder: BorrowParticipantId,
        resources: &ResourceContext,
    ) -> Result<(), BorrowRefusal> {
        self.check_mutex_use_input_return(
            &MutexUseContractInput { usage, holder },
            holder,
            resources,
        )
    }

    /// A preserving helper must return the exact input occurrence, with its
    /// complete share and no escaping child or guard. It cannot close the root.
    pub(crate) fn check_mutex_use_input_return(
        &self,
        input: &MutexUseContractInput,
        holder: BorrowParticipantId,
        resources: &ResourceContext,
    ) -> Result<(), BorrowRefusal> {
        if input.holder != holder {
            return Err(BorrowRefusal::WrongHolder);
        }
        let fact = self.mutex_use_resource(input.usage, holder)?;
        let record = self
            .storage
            .data
            .borrows
            .get(&input.usage.0.borrow)
            .ok_or(BorrowRefusal::MissingBorrow)?;
        let scope = self
            .storage
            .data
            .scopes
            .get(&record.scope)
            .ok_or(BorrowRefusal::MissingScope)?;
        if record.origin != BorrowOrigin::BorrowedContractInput
            || record.assumed_mutex.is_none()
            || record.mutex_root != Some(input.usage.0.borrow)
            || scope.root != input.usage.0.share
        {
            return Err(BorrowRefusal::MissingBorrowBinding);
        }
        if !scope.dependencies.is_empty() || !scope.holds.is_empty() {
            return Err(BorrowRefusal::ActiveDependency);
        }
        if resources.unique_owned_occurrence_for_fact(&fact).is_none() {
            return Err(BorrowRefusal::MissingBacking);
        }
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn reborrow_mutex_use(
        &self,
        parent: MutexUseBinding,
        lender: BorrowParticipantId,
        borrower: BorrowParticipantId,
    ) -> Result<(Self, MutexUseBorrow), BorrowRefusal> {
        let (ledger, borrow, _) =
            self.reborrow_mutex_use_with_transition(parent, lender, borrower)?;
        Ok((ledger, borrow))
    }

    pub(crate) fn reborrow_mutex_use_with_transition(
        &self,
        parent: MutexUseBinding,
        lender: BorrowParticipantId,
        borrower: BorrowParticipantId,
    ) -> Result<(Self, MutexUseBorrow, CheckedBorrowTransition), BorrowRefusal> {
        let scope = BorrowScopeId {
            arena: self.storage.data.arena,
            ordinal: self.storage.data.next_scope,
        };
        let borrow = BorrowId {
            arena: self.storage.data.arena,
            ordinal: self.storage.data.next_borrow,
        };
        let root = BorrowShareId {
            arena: self.storage.data.arena,
            ordinal: self.storage.data.next_share,
        };
        let transition = self.issue(BorrowTransitionEvidence::Reborrow {
            parent: ReborrowBinding::MutexUse(parent),
            lender,
            borrower,
            scope,
            borrow,
            root,
        })?;
        Ok((
            self.apply(&transition)?,
            MutexUseBorrow {
                scope,
                borrow,
                usage: MutexUseBinding(BorrowAuthorityBinding {
                    borrow,
                    scope,
                    share: root,
                    support: parent.0.support,
                }),
            },
            transition,
        ))
    }

    /// Closing a child restores its pinned parent share through the ordinary
    /// End transition. A child has no escrow and cannot recover ownership.
    #[cfg(test)]
    pub(crate) fn end_mutex_reborrow(
        &self,
        opening: &MutexUseBorrow,
        holder: BorrowParticipantId,
    ) -> Result<Self, BorrowRefusal> {
        self.mutex_use_identity_description(opening.usage, holder)?;
        let authority = opening.usage.0;
        let record = self
            .storage
            .data
            .borrows
            .get(&authority.borrow)
            .ok_or(BorrowRefusal::MissingBorrow)?;
        if opening.scope != authority.scope
            || opening.borrow != authority.borrow
            || record.origin != BorrowOrigin::Reborrowed
            || record.escrow.is_some()
        {
            return Err(BorrowRefusal::MissingBorrowBinding);
        }
        self.apply(&self.end(opening.scope, holder)?)
    }

    #[cfg(test)]
    pub(crate) fn recover_mutex_use(
        &self,
        opening: &MutexUseBorrow,
        holder: BorrowParticipantId,
    ) -> Result<(Self, ResourceFact), BorrowRefusal> {
        let authority = opening.usage.0;
        let record = self.validate_authority_binding(authority, holder)?;
        if opening.scope != authority.scope
            || opening.borrow != authority.borrow
            || record.mutex_root != Some(opening.borrow)
            || !record.escrow.as_ref().is_some_and(is_mutex_lifetime_owner)
            || !record.permitted.is_empty()
            || !record.memory_backing.is_empty()
        {
            return Err(BorrowRefusal::MissingBorrowBinding);
        }
        let closed = self.apply(&self.end(opening.scope, holder)?)?;
        let (recovery, owner, _) = closed.recover(opening.borrow, holder)?;
        Ok((closed.apply(&recovery)?, owner))
    }

    #[cfg(test)]
    pub(crate) fn hold_mutex_use(
        &self,
        usage: MutexUseBinding,
        owner: &ResourceFact,
        holder: BorrowParticipantId,
    ) -> Result<(Self, BorrowHoldId), BorrowRefusal> {
        let (held, hold, _) = self.hold_mutex_use_with_transition(usage, owner, holder)?;
        Ok((held, hold))
    }

    pub(crate) fn hold_mutex_use_with_transition(
        &self,
        usage: MutexUseBinding,
        owner: &ResourceFact,
        holder: BorrowParticipantId,
    ) -> Result<(Self, BorrowHoldId, CheckedBorrowTransition), BorrowRefusal> {
        if self.mutex_use_identity_description(usage, holder)? != owner {
            return Err(BorrowRefusal::MissingBorrowBinding);
        }
        self.hold_authority_with_transition(usage.0, holder)
    }

    /// Establish the shared authority supplied by a modular function
    /// contract. Unlike [`Self::lend`], this transition consumes no ownership
    /// and creates no recovery or close right: the unknown caller retains
    /// both outside the proof. The exact resource occurrence is the only
    /// supported anchor, so an equal-looking fact cannot reuse this root.
    pub(crate) fn borrowed_contract_input(
        &self,
        holder: BorrowParticipantId,
        support: ResourceOccurrenceId,
        viewed: ResourceFact,
        backing: Option<BorrowedContractInputBacking>,
    ) -> Result<BorrowOpening, BorrowRefusal> {
        self.open_borrowed_root(holder, support, viewed, backing, None)
    }

    fn open_borrowed_root(
        &self,
        holder: BorrowParticipantId,
        support: ResourceOccurrenceId,
        viewed: ResourceFact,
        backing: Option<BorrowedContractInputBacking>,
        local: Option<(BorrowParticipantId, LocalViewBacking)>,
    ) -> Result<BorrowOpening, BorrowRefusal> {
        self.require_participant(holder)?;
        if support == ResourceOccurrenceId::default() {
            return Err(BorrowRefusal::MissingBacking);
        }
        if !viewed.is_view() {
            return Err(BorrowRefusal::InvalidEvidence);
        }
        let backing = match (viewed.resource(), backing) {
            (Resource::Memory(_) | Resource::Token { .. }, None) => Vec::new(),
            (Resource::Composite { .. }, Some(backing))
                if backing.support == support && backing.head == viewed =>
            {
                backing.pieces
            }
            _ => return Err(BorrowRefusal::UnsupportedResource),
        };
        let scope = BorrowScopeId {
            arena: self.storage.data.arena,
            ordinal: self.storage.data.next_scope,
        };
        let borrow = BorrowId {
            arena: self.storage.data.arena,
            ordinal: self.storage.data.next_borrow,
        };
        let root = BorrowShareId {
            arena: self.storage.data.arena,
            ordinal: self.storage.data.next_share,
        };
        let evidence = BorrowTransitionEvidence::BorrowedRoot {
            local,
            holder,
            support,
            viewed: viewed.clone(),
            backing,
            scope,
            borrow,
            root,
        };
        Ok(BorrowOpening {
            scope,
            borrow,
            root_share: root,
            description: StableViewDescription {
                borrow,
                support,
                viewed,
            },
            transition: self.issue(evidence)?,
        })
    }

    /// Lend a folded composite only when its primitive body frontier has
    /// already been checked by the caller.  The composite head is the exact
    /// restoration recipe; the primitive backing facts are what populate the
    /// active memory protection index.  This keeps composite escrow distinct
    /// from opaque token escrow and refuses hidden writable memory.
    pub(crate) fn lend_composite(
        &self,
        lender: BorrowParticipantId,
        borrower: BorrowParticipantId,
        support: ResourceOccurrenceId,
        escrow: ResourceFact,
        backing: CompositeBorrowBacking,
    ) -> Result<BorrowOpening, BorrowRefusal> {
        self.require_participant(lender)?;
        self.require_participant(borrower)?;
        if support == ResourceOccurrenceId::default() {
            return Err(BorrowRefusal::MissingBacking);
        }
        if !matches!(escrow.resource(), Resource::Composite { .. })
            || !escrow.is_own()
            || backing.support != support
            || backing.head != escrow
        {
            return Err(BorrowRefusal::UnsupportedResource);
        }
        if backing
            .pieces
            .iter()
            .any(|fact| matches!(fact.resource(), Resource::Instance(_)))
        {
            return Err(BorrowRefusal::UnsupportedResource);
        }
        let scope = BorrowScopeId {
            arena: self.storage.data.arena,
            ordinal: self.storage.data.next_scope,
        };
        let borrow = BorrowId {
            arena: self.storage.data.arena,
            ordinal: self.storage.data.next_borrow,
        };
        let root = BorrowShareId {
            arena: self.storage.data.arena,
            ordinal: self.storage.data.next_share,
        };
        let evidence = BorrowTransitionEvidence::LendComposite {
            lender,
            borrower,
            support,
            support_fact: escrow.clone(),
            escrow: escrow.clone(),
            backing: backing.pieces,
            adapted: backing.adapted,
            scope,
            borrow,
            root,
        };
        Ok(BorrowOpening {
            scope,
            borrow,
            root_share: root,
            description: StableViewDescription {
                borrow,
                support,
                viewed: ResourceFact::View(escrow.resource().clone()),
            },
            transition: self.issue(evidence)?,
        })
    }

    /// Extend a borrow's permitted descriptions by one checked child
    /// projection of a composite description it already permits.
    ///
    /// `evidence` is the kernel's own one-level expansion of `parent`, built
    /// at the expansion boundary by the checked `unfold`, `observe`, or
    /// `with` scope that calls this. The ledger re-checks both premises of the
    /// transition rather than delegating them to its caller (D2 law 10): the
    /// evidence must describe the very parent the borrow permits, and the
    /// child must be one the expansion contains.
    ///
    /// **Identity rule.** A projection keeps the ledger identity, so two
    /// ledgers that compare equal can differ in derived `permitted` entries,
    /// and the branch join, the loop backedge,
    /// `recover_candidate_stable_view_resources`, and `recheck_entry` cannot
    /// see a projection difference. With containment checked here that is
    /// safe: every projected description is re-derivable from its parent by
    /// a checked expansion of the same state, so it is derived read-only
    /// authority over memory the borrow already protects. It mints no share,
    /// no scope, and no recovery right, and no transition is possible from a
    /// projected description alone. Ledger identity tracks
    /// authority-changing transitions only, and a certificate that re-runs
    /// the same checked rewrites re-derives the same projections.
    pub(crate) fn project(
        &self,
        holder: BorrowParticipantId,
        borrow: BorrowId,
        parent: &ResourceFact,
        evidence: &CompositeProjectionEvidence,
        child: ResourceFact,
    ) -> Result<Self, BorrowRefusal> {
        self.require_arena(borrow.arena)?;
        self.require_participant(holder)?;
        let record = self
            .storage
            .data
            .borrows
            .get(&borrow)
            .cloned()
            .ok_or(BorrowRefusal::MissingBorrow)?;
        let scope = self
            .storage
            .data
            .scopes
            .get(&record.scope)
            .ok_or(BorrowRefusal::MissingScope)?;
        if !scope.active || record.recovered {
            return Err(BorrowRefusal::ScopeEnded);
        }
        // Binding identity is checked without importing ambient equality facts.
        let assumptions = &PureFactContext::default();
        if !parent.is_view()
            || !matches!(parent.resource(), Resource::Composite { .. })
            || !record.permitted.iter().any(|permitted| {
                ResourceContext::new_with_equalities(assumptions)
                    .unchecked_with_fact(permitted.clone())
                    .satisfies_fact(parent, assumptions)
            })
        {
            return Err(BorrowRefusal::MissingBorrowBinding);
        }
        if evidence.head != *parent {
            return Err(BorrowRefusal::InvalidEvidence);
        }
        if !child.is_view() || matches!(child.resource(), Resource::Instance(_)) {
            return Err(BorrowRefusal::UnsupportedResource);
        }
        if !evidence.contains_child(&child) {
            return Err(BorrowRefusal::MissingBacking);
        }
        if record.permitted.contains(&child) {
            return Ok(self.clone());
        }
        let mut permitted = record.permitted;
        permitted.push(child);
        let mut data = self.storage.data.clone();
        data.borrows = data.borrows.with_inserted(
            borrow,
            BorrowRecord {
                permitted,
                ..record
            },
        );
        Ok(Self {
            storage: Arc::new(BorrowLedgerStorage {
                state: self.storage.state,
                data,
            }),
        })
    }

    /// Publish the views produced by the kernel's observation of an exact
    /// borrow-bound head. The evidence owns the child list this rule can add.
    pub(in crate::kernel) fn project_observed_body(
        &self,
        holder: BorrowParticipantId,
        binding: &BorrowBinding,
        evidence: CompositeProjectionEvidence,
    ) -> Result<Self, BorrowRefusal> {
        if evidence.head != binding.viewed {
            return Err(BorrowRefusal::InvalidEvidence);
        }
        self.validate_view_binding(binding.clone(), holder)?;
        let record = self
            .storage
            .data
            .borrows
            .get(&binding.borrow)
            .ok_or(BorrowRefusal::MissingBorrow)?;
        let mut permitted = record.permitted.clone();
        for child in evidence.children {
            if !permitted.contains(&child) {
                permitted.push(child);
            }
        }
        let mut data = self.storage.data.clone();
        data.borrows = data.borrows.with_inserted(
            binding.borrow,
            BorrowRecord {
                permitted,
                ..record.clone()
            },
        );
        Ok(Self {
            storage: Arc::new(BorrowLedgerStorage {
                state: self.storage.state,
                data,
            }),
        })
    }

    /// Places a hold on the scope of the binding's borrow for a folded
    /// borrowing composite. While the hold exists, End refuses, so the owner
    /// behind the borrow cannot be recovered and written while the composite
    /// still describes it and carries its body facts.
    ///
    /// A hold changes the scope's ability to end. The kernel records it as a
    /// checked transition with its own successor identity, and recovery keeps
    /// that transition so later checks use the same endpoint.
    /// The composite occurrence carries the hold binding, which is released
    /// when that occurrence is consumed by a call that does not return it.
    #[cfg(test)]
    pub(crate) fn hold(
        &self,
        binding: &BorrowBinding,
        holder: BorrowParticipantId,
    ) -> Result<(Self, BorrowHoldId), BorrowRefusal> {
        let (ledger, hold, _) = self.hold_with_transition(binding, holder)?;
        Ok((ledger, hold))
    }

    pub(crate) fn hold_with_transition(
        &self,
        binding: &BorrowBinding,
        holder: BorrowParticipantId,
    ) -> Result<(Self, BorrowHoldId, CheckedBorrowTransition), BorrowRefusal> {
        self.validate_view_binding(binding.clone(), holder)?;
        self.hold_authority_with_transition(binding.authority(), holder)
    }

    /// The successor of a proof `fold` that packages a borrow-backed view into
    /// an owned borrowing composite: `transition` must be exactly the hold
    /// `holder` placed on the borrow `binding` names, and `binding.hold` must
    /// name that hold, so the folded head carries the hold that keeps its
    /// borrow's scope from ending. Applying it rechecks the exact predecessor
    /// and that `holder` still holds the live authority. Anything else, a
    /// different transition or a hold the head does not carry, is refused.
    pub(crate) fn apply_borrowing_fold_hold(
        &self,
        transition: &CheckedBorrowTransition,
        binding: &BorrowBinding,
        holder: BorrowParticipantId,
    ) -> Result<Self, BorrowRefusal> {
        match &transition.evidence {
            BorrowTransitionEvidence::Hold {
                binding: held,
                holder: placed_by,
                hold,
            } if *held == binding.authority()
                && *placed_by == holder
                && binding.hold == Some(*hold) =>
            {
                self.apply(transition)
            }
            _ => Err(BorrowRefusal::InvalidEvidence),
        }
    }

    /// Lifetime holds need possession, not a stable-read description. The
    /// view adapter above must still check its description before delegating.
    fn hold_authority_with_transition(
        &self,
        binding: BorrowAuthorityBinding,
        holder: BorrowParticipantId,
    ) -> Result<(Self, BorrowHoldId, CheckedBorrowTransition), BorrowRefusal> {
        self.validate_authority_binding(binding, holder)?;
        let hold = BorrowHoldId {
            arena: self.storage.data.arena,
            ordinal: self.storage.data.next_hold,
        };
        self.storage
            .data
            .next_hold
            .checked_add(1)
            .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
        let transition = self.issue(BorrowTransitionEvidence::Hold {
            binding,
            holder,
            hold,
        })?;
        let ledger = self.apply(&transition)?;
        Ok((ledger, hold, transition))
    }

    /// Removes a hold placed by its holder. Releasing restores the scope's
    /// ability to end, so it also receives a checked successor identity.
    #[cfg(test)]
    pub(crate) fn release(
        &self,
        hold: BorrowHoldId,
        holder: BorrowParticipantId,
    ) -> Result<Self, BorrowRefusal> {
        let (ledger, _) = self.release_with_transition(hold, holder)?;
        Ok(ledger)
    }

    pub(crate) fn release_mutex_use_hold_with_transition(
        &self,
        usage: MutexUseBinding,
        owner: &ResourceFact,
        hold: BorrowHoldId,
        holder: BorrowParticipantId,
    ) -> Result<(Self, CheckedBorrowTransition), BorrowRefusal> {
        if self.mutex_use_identity_description(usage, holder)? != owner
            || self.storage.data.holds.get(&hold) != Some(&(usage.0.scope, holder))
        {
            return Err(BorrowRefusal::MissingBorrowBinding);
        }
        self.release_with_transition(hold, holder)
    }

    pub(crate) fn release_with_transition(
        &self,
        hold: BorrowHoldId,
        holder: BorrowParticipantId,
    ) -> Result<(Self, CheckedBorrowTransition), BorrowRefusal> {
        self.require_arena(hold.arena)?;
        self.require_participant(holder)?;
        let (scope, placed_by) = self
            .storage
            .data
            .holds
            .get(&hold)
            .copied()
            .ok_or(BorrowRefusal::MissingScope)?;
        if placed_by != holder {
            return Err(BorrowRefusal::WrongHolder);
        }
        let transition = self.issue(BorrowTransitionEvidence::Release {
            hold,
            scope,
            holder,
        })?;
        let ledger = self.apply(&transition)?;
        Ok((ledger, transition))
    }

    /// The descriptions a live borrow authorizes, or none for an ended or
    /// unknown borrow.
    #[cfg(test)]
    pub(crate) fn permitted_descriptions(&self, borrow: BorrowId) -> Vec<ResourceFact> {
        let data = &self.storage.data;
        data.borrows
            .get(&borrow)
            .filter(|record| {
                !record.recovered
                    && data
                        .scopes
                        .get(&record.scope)
                        .is_some_and(|scope| scope.active)
            })
            .map(|record| record.permitted.iter().cloned().collect())
            .unwrap_or_default()
    }

    /// Read one producer-indexed permission of the selected borrow. A failed
    /// nominee is final; neither permission buckets nor pointer aliases are searched.
    pub(crate) fn selected_return_permission(
        &self,
        borrow: BorrowId,
        required: &ResourceFact,
        preferred: &ResourceFact,
        assumptions: &PureFactContext,
    ) -> Option<ResourceFact> {
        let data = &self.storage.data;
        let record = data.borrows.get(&borrow)?;
        if record.recovered || !data.scopes.get(&record.scope)?.active {
            return None;
        }
        let same_kind = match (preferred.resource(), required.resource()) {
            (Resource::Memory(_), Resource::Memory(_)) => true,
            (Resource::Composite { name: left, .. }, Resource::Composite { name: right, .. })
            | (Resource::Token { name: left, .. }, Resource::Token { name: right, .. }) => {
                left == right
            }
            (left, right) => left == right,
        };
        // Nominate before checking coverage. A stored exact projection takes
        // priority; otherwise use the selected binding or a singleton family.
        // A failed coverage check never requests another source.
        let candidate = record
            .permitted
            .exact_candidate(required)
            .or_else(|| same_kind.then_some(preferred))
            .or_else(|| record.permitted.candidate(required))?;
        returned_permission_covers(candidate, required, assumptions).then(|| candidate.clone())
    }

    /// The scope a live hold restricts, if the hold exists.
    #[cfg(test)]
    pub(crate) fn held_scope(&self, hold: BorrowHoldId) -> Option<BorrowScopeId> {
        self.storage.data.holds.get(&hold).map(|(scope, _)| *scope)
    }

    /// Whether `holder` could end `scope` now: it holds the close right and
    /// the whole root share, and nothing depends on or holds the scope.
    pub(crate) fn scope_can_end(&self, scope: BorrowScopeId, holder: BorrowParticipantId) -> bool {
        let data = &self.storage.data;
        data.scopes.get(&scope).is_some_and(|record| {
            record.active
                && record.close_right == Some(holder)
                && record.dependencies.is_empty()
                && record.holds.is_empty()
                && data
                    .shares
                    .get(&record.root)
                    .is_some_and(|root| root.holder == Some(holder))
        })
    }

    /// Whether `holder` is the recovery right of an escrowed, unrecovered
    /// borrow.
    pub(crate) fn borrow_is_recoverable_by(
        &self,
        borrow: BorrowId,
        holder: BorrowParticipantId,
    ) -> bool {
        self.storage
            .data
            .borrows
            .get(&borrow)
            .is_some_and(|record| {
                !record.recovered && record.origin == BorrowOrigin::Escrowed(holder)
            })
    }

    fn validate_authority_binding(
        &self,
        binding: BorrowAuthorityBinding,
        holder: BorrowParticipantId,
    ) -> Result<&BorrowRecord, BorrowRefusal> {
        self.require_participant(holder)?;
        let borrow = self
            .storage
            .data
            .borrows
            .get(&binding.borrow)
            .ok_or(BorrowRefusal::MissingBorrow)?;
        let scope = self
            .storage
            .data
            .scopes
            .get(&binding.scope)
            .ok_or(BorrowRefusal::MissingScope)?;
        let share = self
            .storage
            .data
            .shares
            .get(&binding.share)
            .ok_or(BorrowRefusal::MissingShare)?;
        if borrow.scope != binding.scope
            || scope.borrow != binding.borrow
            || borrow.support != binding.support
            || !scope.active
            || borrow.recovered
            || share.scope != binding.scope
            || share.holder != Some(holder)
            || share.pinned_by.is_some()
        {
            return Err(BorrowRefusal::MissingBorrowBinding);
        }
        Ok(borrow)
    }

    pub(crate) fn validate_returned_view_authority(
        &self,
        authority: ReturnedViewAuthority,
        holder: BorrowParticipantId,
    ) -> Result<(), BorrowRefusal> {
        self.validate_authority_binding(authority.0.authority(), holder)
            .map(|_| ())
    }

    pub(crate) fn validate_view_binding(
        &self,
        binding: BorrowBinding,
        holder: BorrowParticipantId,
    ) -> Result<(), BorrowRefusal> {
        let borrow = self.validate_authority_binding(binding.authority(), holder)?;
        // Binding identity is checked without importing ambient equality facts.
        let assumptions = &PureFactContext::default();
        if !binding.viewed.is_view()
            || (!borrow.permitted.contains(&binding.viewed)
                && !borrow.permitted.iter().any(|permitted| {
                    ResourceContext::new_with_equalities(assumptions)
                        .unchecked_with_fact(permitted.clone())
                        .satisfies_fact(&binding.viewed, assumptions)
                }))
        {
            return Err(BorrowRefusal::MissingBorrowBinding);
        }
        Ok(())
    }

    pub(crate) fn reborrow(
        &self,
        parent: BorrowBinding,
        lender: BorrowParticipantId,
        borrower: BorrowParticipantId,
    ) -> Result<BorrowOpening, BorrowRefusal> {
        self.validate_view_binding(parent.clone(), lender)?;
        self.require_participant(borrower)?;
        let scope = BorrowScopeId {
            arena: self.storage.data.arena,
            ordinal: self.storage.data.next_scope,
        };
        let borrow = BorrowId {
            arena: self.storage.data.arena,
            ordinal: self.storage.data.next_borrow,
        };
        let root = BorrowShareId {
            arena: self.storage.data.arena,
            ordinal: self.storage.data.next_share,
        };
        let evidence = BorrowTransitionEvidence::Reborrow {
            parent: ReborrowBinding::View(parent.clone()),
            lender,
            borrower,
            scope,
            borrow,
            root,
        };
        Ok(BorrowOpening {
            scope,
            borrow,
            root_share: root,
            description: StableViewDescription {
                borrow,
                support: parent.support,
                viewed: parent.viewed,
            },
            transition: self.issue(evidence)?,
        })
    }

    pub(crate) fn split(
        &self,
        share: BorrowShareId,
        holder: BorrowParticipantId,
        left_holder: BorrowParticipantId,
        right_holder: BorrowParticipantId,
    ) -> Result<(CheckedBorrowTransition, BorrowShareId, BorrowShareId), BorrowRefusal> {
        self.require_arena(share.arena)?;
        self.require_participant(holder)?;
        self.require_participant(left_holder)?;
        self.require_participant(right_holder)?;
        let left = BorrowShareId {
            arena: self.storage.data.arena,
            ordinal: self.storage.data.next_share,
        };
        let right = BorrowShareId {
            arena: self.storage.data.arena,
            ordinal: self
                .storage
                .data
                .next_share
                .checked_add(1)
                .ok_or(BorrowRefusal::IdentitySpaceExhausted)?,
        };
        let transition = self.issue(BorrowTransitionEvidence::Split {
            share,
            holder,
            left_holder,
            right_holder,
            left,
            right,
        })?;
        Ok((transition, left, right))
    }

    pub(crate) fn transfer(
        &self,
        share: BorrowShareId,
        from: BorrowParticipantId,
        to: BorrowParticipantId,
    ) -> Result<CheckedBorrowTransition, BorrowRefusal> {
        self.require_arena(share.arena)?;
        self.require_participant(from)?;
        self.require_participant(to)?;
        self.issue(BorrowTransitionEvidence::Transfer { share, from, to })
    }

    pub(crate) fn join(
        &self,
        left: BorrowShareId,
        right: BorrowShareId,
        holder: BorrowParticipantId,
    ) -> Result<CheckedBorrowTransition, BorrowRefusal> {
        self.require_arena(left.arena)?;
        self.require_arena(right.arena)?;
        self.require_participant(holder)?;
        self.issue(BorrowTransitionEvidence::Join {
            left,
            right,
            holder,
        })
    }

    /// Recombine only siblings already returned to this holder. A live
    /// worker's pinned share stops the climb; joining that worker later can
    /// resume from its own returned share. Work is proportional to the
    /// affected branch of the explicit share tree.
    pub(crate) fn join_available_share_ancestors(
        &self,
        share: BorrowShareId,
        holder: BorrowParticipantId,
    ) -> Result<(Self, BorrowShareId, Vec<CheckedBorrowTransition>), BorrowRefusal> {
        let mut ledger = self.clone();
        let mut current = share;
        let mut transitions = Vec::new();
        loop {
            let record = ledger
                .storage
                .data
                .shares
                .get(&current)
                .ok_or(BorrowRefusal::MissingShare)?;
            if record.holder != Some(holder) || record.pinned_by.is_some() {
                return Err(BorrowRefusal::WrongHolder);
            }
            let Some(parent) = record.parent else {
                break;
            };
            let Some((left, right)) = ledger
                .storage
                .data
                .shares
                .get(&parent)
                .and_then(|record| record.children)
            else {
                return Err(BorrowRefusal::NotSiblings);
            };
            let sibling = match current {
                current if current == left => right,
                current if current == right => left,
                _ => return Err(BorrowRefusal::NotSiblings),
            };
            if !ledger
                .storage
                .data
                .shares
                .get(&sibling)
                .is_some_and(|record| record.holder == Some(holder) && record.pinned_by.is_none())
            {
                break;
            }
            let join = ledger.join(left, right, holder)?;
            ledger = ledger.apply(&join)?;
            transitions.push(join);
            current = parent;
        }
        Ok((ledger, current, transitions))
    }

    pub(crate) fn end(
        &self,
        scope: BorrowScopeId,
        holder: BorrowParticipantId,
    ) -> Result<CheckedBorrowTransition, BorrowRefusal> {
        self.require_arena(scope.arena)?;
        self.require_participant(holder)?;
        self.issue(BorrowTransitionEvidence::End { scope, holder })
    }

    pub(crate) fn recover(
        &self,
        borrow: BorrowId,
        holder: BorrowParticipantId,
    ) -> Result<(CheckedBorrowTransition, ResourceFact, ResourceOccurrenceId), BorrowRefusal> {
        self.require_arena(borrow.arena)?;
        self.require_participant(holder)?;
        let record = self
            .storage
            .data
            .borrows
            .get(&borrow)
            .ok_or(BorrowRefusal::MissingBorrow)?;
        if !matches!(record.origin, BorrowOrigin::Escrowed(right) if right == holder) {
            return Err(BorrowRefusal::InvalidEvidence);
        }
        let escrow = record.escrow.clone().ok_or(BorrowRefusal::MissingBacking)?;
        let support = record.support;
        Ok((
            self.issue(BorrowTransitionEvidence::Recover { borrow, holder })?,
            escrow,
            support,
        ))
    }

    #[cfg(test)]
    pub(crate) fn permits_view(
        &self,
        holder: BorrowParticipantId,
        description: &StableViewDescription,
        share: BorrowShareId,
        assumptions: &PureFactContext,
    ) -> bool {
        let Some(borrow) = self.storage.data.borrows.get(&description.borrow) else {
            return false;
        };
        self.validate_authority_binding(
            BorrowAuthorityBinding {
                borrow: description.borrow,
                scope: borrow.scope,
                share,
                support: description.support,
            },
            holder,
        )
        .is_ok()
            && description.viewed.is_view()
            && borrow.permitted.iter().any(|permitted| {
                ResourceContext::new_with_equalities(assumptions)
                    .unchecked_with_fact(permitted.clone())
                    .satisfies_fact(&description.viewed, assumptions)
            })
    }

    pub(crate) fn describe_view(
        &self,
        borrow: BorrowId,
        viewed: ResourceFact,
        assumptions: &PureFactContext,
    ) -> Result<StableViewDescription, BorrowRefusal> {
        self.describe_view_through(borrow, viewed, None, assumptions)
    }

    /// [`Self::describe_view`] for a view reached through one the holder
    /// already has under the borrow: `held` lies in what the borrow permits and
    /// `viewed` lies in `held`, both checked here, so `viewed` lies in what
    /// the borrow permits. A requirement inside a chunk taken from a lent
    /// range is described this way, where its position in the whole range
    /// is two offsets deep.
    pub(crate) fn describe_view_through(
        &self,
        borrow: BorrowId,
        viewed: ResourceFact,
        held: Option<&ResourceFact>,
        assumptions: &PureFactContext,
    ) -> Result<StableViewDescription, BorrowRefusal> {
        self.require_arena(borrow.arena)?;
        let record = self
            .storage
            .data
            .borrows
            .get(&borrow)
            .ok_or(BorrowRefusal::MissingBorrow)?;
        if record.recovered
            || !self
                .storage
                .data
                .scopes
                .get(&record.scope)
                .is_some_and(|scope| scope.active)
        {
            return Err(BorrowRefusal::ScopeEnded);
        }
        let covers = |available: &ResourceFact, required: &ResourceFact| {
            ResourceContext::new_with_equalities(assumptions)
                .unchecked_with_fact(available.clone())
                .satisfies_fact(required, assumptions)
        };
        if !viewed.is_view()
            || !record.permitted.iter().any(|permitted| {
                covers(permitted, &viewed)
                    || held.is_some_and(|held| {
                        held.is_view() && covers(permitted, held) && covers(held, &viewed)
                    })
            })
        {
            return Err(BorrowRefusal::InvalidEvidence);
        }
        Ok(StableViewDescription {
            borrow,
            support: record.support,
            viewed,
        })
    }

    pub(crate) fn apply(
        &self,
        transition: &CheckedBorrowTransition,
    ) -> Result<Self, BorrowRefusal> {
        if self.storage.state != transition.before_state {
            return Err(BorrowRefusal::StalePredecessor);
        }
        if transition.evidence != transition.checked_evidence {
            return Err(BorrowRefusal::InvalidEvidence);
        }
        if transition.after_state != transition.checked_after_state {
            return Err(BorrowRefusal::InvalidEvidence);
        }
        let data = self.apply_evidence(&transition.evidence)?;
        Ok(Self {
            storage: Arc::new(BorrowLedgerStorage {
                state: transition.after_state,
                data,
            }),
        })
    }

    #[cfg(test)]
    pub(crate) fn shares_storage_with(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.storage, &other.storage)
    }

    /// Select the least conflicting borrow ID from the concrete write index.
    /// Each fixed-width dyadic bucket contributes only its first member;
    /// selecting the minimum preserves the diagnostic's existing borrow choice.
    fn first_active_memory_overlap(
        &self,
        range: &MemoryRange,
    ) -> Result<Option<BorrowId>, BorrowRefusal> {
        if memory_range_is_empty(range) {
            return Ok(None);
        }
        let Some(nodes) = memory_interval_nodes(range) else {
            return if self.storage.data.active_memory_borrows == 0 {
                Ok(None)
            } else {
                Err(BorrowRefusal::UnsupportedPartition)
            };
        };
        let mut selected: Option<BorrowId> = None;
        let mut consider = |bucket: Option<&PersistentSet<BorrowId>>| {
            crate::instrumentation::record_deterministic_work(1);
            // PersistentSet's iterator descends to the least key lazily.
            // Taking one member does not enumerate or collect the bucket.
            if let Some(borrow) = bucket.and_then(|bucket| bucket.iter().next()).copied() {
                selected = Some(selected.map_or(borrow, |previous| previous.min(borrow)));
            }
        };
        for node in nodes {
            for ancestor in memory_interval_ancestors(&node) {
                consider(self.storage.data.active_memory_index.get(&ancestor));
            }
            consider(self.storage.data.active_memory_subtree.get(&node));
        }
        Ok(selected)
    }

    /// Return active memory borrows whose concrete byte footprints overlap the
    /// query. The dyadic index visits logarithmically many buckets plus the
    /// returned borrow IDs; it never scans the ledger.
    #[cfg(test)]
    pub(crate) fn active_memory_overlaps(
        &self,
        range: &MemoryRange,
    ) -> Result<Vec<BorrowId>, BorrowRefusal> {
        if memory_range_is_empty(range) {
            return Ok(Vec::new());
        }
        let Some(query_nodes) = memory_interval_nodes(range) else {
            return if self.storage.data.active_memory_borrows == 0 {
                Ok(Vec::new())
            } else {
                Err(BorrowRefusal::UnsupportedPartition)
            };
        };
        let mut borrows = PersistentSet::default();
        for query in query_nodes {
            crate::instrumentation::record_deterministic_work(1);
            for ancestor in memory_interval_ancestors(&query) {
                crate::instrumentation::record_deterministic_work(1);
                if let Some(bucket) = self.storage.data.active_memory_index.get(&ancestor) {
                    for borrow in bucket.iter() {
                        crate::instrumentation::record_deterministic_work(1);
                        borrows = borrows.with_value(*borrow);
                    }
                }
            }
            if let Some(bucket) = self.storage.data.active_memory_subtree.get(&query) {
                for borrow in bucket.iter() {
                    crate::instrumentation::record_deterministic_work(1);
                    borrows = borrows.with_value(*borrow);
                }
            }
        }
        Ok(borrows.iter().copied().collect())
    }

    #[cfg(test)]
    fn first_active_memory_overlap_with_assumptions(
        &self,
        range: &MemoryRange,
        assumptions: &PureFactContext,
    ) -> Result<Option<BorrowId>, BorrowRefusal> {
        let mut selected: Option<BorrowId> = None;
        for alias in memory_range_aliases(range, assumptions) {
            if memory_interval_nodes(&alias).is_some()
                && let Some(borrow) = self.first_active_memory_overlap(&alias)?
            {
                selected = Some(selected.map_or(borrow, |previous| previous.min(borrow)));
            }
        }
        Ok(selected)
    }

    /// Whether a write, free, or havoc of `range` is compatible with every
    /// active borrow. Concrete ranges and concrete aliases use the dyadic
    /// index. A symbolic query cannot be looked up there, so it is refused
    /// while an indexed borrow might alias it. An external input cannot alias a
    /// fresh function-local block; that exact case is allowed when all
    /// indexed borrows are local. Remaining symbolic borrows are compared in the
    /// buckets for the query and its exact pointer aliases with
    /// [`protected_range_proven_overlapping`], whose polarity is documented
    /// there.
    #[cfg(test)]
    pub(crate) fn permits_memory_access_with_assumptions(
        &self,
        range: &MemoryRange,
        assumptions: &PureFactContext,
    ) -> Result<(), BorrowRefusal> {
        // An empty barrier is a fast decision, not a search invocation.
        if !self.has_active_memory_borrows() || memory_range_is_empty(range) {
            return Ok(());
        }
        crate::kernel::search::ProofSearch::<BorrowLedger>::borrow_access(self, range, assumptions)
    }

    /// The write's complete borrow condition, retained as an ordinary resource
    /// proposition. Building it never visits the protected ranges or aliases.
    pub(crate) fn memory_access_requirement(
        &self,
        range: &MemoryRange,
    ) -> Option<super::Proposition> {
        #[cfg(test)]
        let _fast = crate::kernel::search::FastOperationScope::enter("borrow access requirement");
        let footprint = self.storage.data.active_footprint.resource();
        if matches!(footprint, Resource::Emp) || memory_range_is_empty(range) {
            return None;
        }
        if let Resource::Memory(protected) = &footprint {
            let write_block = &range.base().base;
            // A Rust iterator's lowered fields occupy automatic storage. An
            // incoming argument cannot name that storage, even when the
            // session has no address-taken summary for the function.
            let iterator_versus_argument = matches!(write_block, AddressBase::AutomaticLocal { binding, .. }
                    if binding.is_iterator_field())
                && matches!(protected.base().base, AddressBase::ExternalArgument);
            // Internal reference carriers have no source address spelling.
            // Check structural separation before emitting an obligation.
            if (iterator_versus_argument
                || matches!(write_block, AddressBase::ReferenceCarrier { .. }))
                && range.base().blocks_proven_distinct(protected.base())
            {
                return None;
            }
        }
        Some(Self::separation_requirement(
            Resource::Memory(range.clone()),
            footprint,
        ))
    }

    /// A certified resource bound covers the write, even when the verifier
    /// cannot express that write as a finite set of byte ranges.
    pub(super) fn resource_access_requirement(
        &self,
        bound: &Resource,
    ) -> Option<super::Proposition> {
        let footprint = self.storage.data.active_footprint.resource();
        (!matches!(footprint, Resource::Emp))
            .then(|| Self::separation_requirement(bound.clone(), footprint))
    }

    fn separation_requirement(bound: Resource, footprint: Resource) -> super::Proposition {
        super::Proposition::ResourceSeparate {
            left: Box::new(bound),
            right: Box::new(footprint),
        }
    }

    /// Check the finite effects behind an opaque write bound against the
    /// retained views. A proof of the bound cannot license a checked overlap.
    pub(super) fn projected_write_overlap(
        &self,
        writes: &[MemoryRange],
        assumptions: &PureFactContext,
    ) -> Option<BorrowRefusalDiagnostic> {
        let footprint = self.storage.data.active_footprint.resource();
        let mut pending = vec![&footprint];
        while let Some(resource) = pending.pop() {
            match resource {
                Resource::Memory(view) => {
                    if let Some(diagnostic) = writes.iter().find_map(|write| {
                        crate::instrumentation::record_deterministic_work(1);
                        if write.is_unnamed_footprint() {
                            return None;
                        }
                        let subject = || {
                            BorrowRefusalSubject::for_write_and_view(write.clone(), view.clone())
                        };
                        let physical_overlap = write
                            .constant_byte_count()
                            .zip(view.constant_byte_count())
                            .is_some_and(|(write_bytes, view_bytes)| {
                                assumptions.numeric_access_byte_overlap(
                                    &write.start_pointer(),
                                    write_bytes,
                                    &view.start_pointer(),
                                    view_bytes,
                                ) == Some(crate::kernel::reasoning::AccessByteOverlap::Overlaps)
                            });
                        if physical_overlap
                            || super::primitives::contract_entry_memory_overlap(
                                write,
                                view,
                                assumptions,
                            )
                        {
                            Some(BorrowRefusal::ActiveDependency.proven_overlap_diagnostic(
                                BorrowRefusalOperation::MemoryAccess,
                                subject(),
                            ))
                        } else {
                            assumptions
                                .memory_ranges_overlap_after_base_equality(write, view)
                                .then(|| {
                                    BorrowRefusal::UnsupportedPartition.diagnostic_with_subject(
                                        BorrowRefusalOperation::MemoryAccess,
                                        subject(),
                                    )
                                })
                        }
                    }) {
                        return Some(diagnostic);
                    }
                }
                Resource::Star(children) => pending.extend([&children.1, &children.0]),
                _ => {}
            }
        }
        None
    }

    /// Name the protected range when the retained footprint is a single range.
    /// A compound footprint needs no walk to report an unbounded call effect.
    pub(super) fn single_protected_range(&self) -> Option<MemoryRange> {
        match self.storage.data.active_footprint.resource() {
            Resource::Memory(range) => Some(range),
            _ => None,
        }
    }

    /// A proof-only ownership exchange may expose writable authority. Use
    /// the exact separation established before the exchange.
    pub(crate) fn rewrite_separates_from_borrows(
        &self,
        range: &MemoryRange,
        assumptions: &PureFactContext,
    ) -> bool {
        self.memory_access_requirement(range)
            .is_none_or(|goal| assumptions.proves_exact(&goal))
    }

    /// Whole-object retirement uses the backing identities retained when
    /// borrows were opened. Select one live borrow directly for the refusal.
    pub(super) fn automatic_storage_retirement_refusal(
        &self,
        block: &AddressBase,
        size: &OldMachineTerm,
    ) -> Option<BorrowRefusalDiagnostic> {
        #[cfg(test)]
        let _fast =
            crate::kernel::search::FastOperationScope::enter("automatic storage retirement");
        crate::instrumentation::record_deterministic_work(1);
        let data = &self.storage.data;
        let (borrow, protected) = data.automatic_storage_borrows.get(block)?.iter().next()?;
        let record = data.borrows.get(borrow).expect("indexed live borrow");
        let attempted = MemoryRange::new_with_element_width(
            Address::new(block.clone(), super::AddressOffset::constant(0)),
            0u32.into(),
            size.clone(),
            1,
        );
        Some(BorrowRefusal::ActiveDependency.diagnostic_with_subject(
            BorrowRefusalOperation::MemoryAccess,
            BorrowRefusalSubject::for_memory_conflict(
                attempted,
                ResourceFact::view_memory(protected.clone()),
                *borrow,
                origin_kind(&record.origin),
            ),
        ))
    }

    /// Explain a refused access in the D13 shape: the borrow that refused it,
    /// where that borrow came from, the range it protects, and the range the
    /// operation attempted. Only the refusal path pays for the explanation,
    /// and it revisits the same index buckets the check itself used, so a
    /// permitted access costs nothing and a refused one never walks the
    /// ledger.
    #[cfg(test)]
    pub(crate) fn memory_access_refusal(
        &self,
        range: &MemoryRange,
        assumptions: &PureFactContext,
        operation: BorrowRefusalOperation,
    ) -> Option<BorrowRefusalDiagnostic> {
        let refusal = self
            .permits_memory_access_with_assumptions(range, assumptions)
            .err()?;
        let subject = match self.conflicting_memory_borrow(range, assumptions) {
            Some((borrow, protected, origin)) => BorrowRefusalSubject::for_memory_conflict(
                range.clone(),
                ResourceFact::view_memory(protected),
                borrow,
                origin,
            ),
            None => BorrowRefusalSubject::for_range(range.clone()),
        };
        Some(refusal.diagnostic_with_subject(operation, subject))
    }

    /// The first active borrow whose protected footprint explains a refusal of
    /// `range`, with the protected range and the borrow's origin.
    #[cfg(test)]
    fn conflicting_memory_borrow(
        &self,
        range: &MemoryRange,
        assumptions: &PureFactContext,
    ) -> Option<(BorrowId, MemoryRange, BorrowOriginKind)> {
        let described = |borrow: BorrowId, protected: &MemoryRange| {
            let record = self.storage.data.borrows.get(&borrow)?;
            Some((borrow, protected.clone(), origin_kind(&record.origin)))
        };
        if let Ok(Some(borrow)) =
            self.first_active_memory_overlap_with_assumptions(range, assumptions)
            && let Some(record) = self.storage.data.borrows.get(&borrow)
        {
            let protected = record
                .memory_backing
                .iter()
                .find(|protected| protected_range_proven_overlapping(range, protected, assumptions))
                .or_else(|| record.memory_backing.first());
            if let Some(protected) = protected {
                return described(borrow, protected);
            }
        }
        let mut checked_blocks = BTreeSet::new();
        for alias in memory_range_aliases(range, assumptions) {
            if !checked_blocks.insert(alias.base().base.clone()) {
                continue;
            }
            let Some(block) = self.storage.data.unindexed_memory.get(&alias.base().base) else {
                continue;
            };
            for (borrow, protected_ranges) in block.iter() {
                for protected in protected_ranges {
                    if protected_range_proven_overlapping(range, protected, assumptions) {
                        return described(*borrow, protected);
                    }
                }
            }
        }
        None
    }

    /// [`Self::permits_memory_access_with_assumptions`] without path
    /// assumptions, for write-authority callers that have none. Cache
    /// retention instead uses `has_indexed_memory_overlap` and never searches
    /// the symbolic buckets. Fewer assumptions prove fewer overlaps, so this is the
    /// more permissive form; the ordinary owned-authority check remains the
    /// primary guard on every write.
    #[cfg(test)]
    pub(crate) fn permits_memory_access(&self, range: &MemoryRange) -> Result<(), BorrowRefusal> {
        self.permits_memory_access_with_assumptions(range, &PureFactContext::default())
    }

    /// Positive protection evidence for cache preservation. Unknown relative
    /// bounds forget the value; they never grant permission to write.
    /// Unlike the write barrier, this optional retention query does not search
    /// other coordinate origins, and it asks only whether an interval bucket is occupied.
    pub(crate) fn has_indexed_memory_overlap(&self, range: &MemoryRange) -> bool {
        self.cache_overlaps(|| cache_protection_nodes(range))
    }

    /// Query a cached cell directly in the physical interval index.
    pub(in crate::kernel) fn protects_cell_bytes(&self, pointer: &Address, width: u32) -> bool {
        self.cache_overlaps(|| {
            let width = i32::try_from(width).ok()?;
            cache_nodes_at(super::primitives::translated_byte_coordinates(
                pointer,
                0,
                i128::from(width),
            )?)
        })
    }

    fn cache_overlaps(
        &self,
        nodes: impl FnOnce() -> Option<(Address, Vec<ResourceMemoryIntervalNode>)>,
    ) -> bool {
        crate::instrumentation::record_deterministic_work(1);
        if self.storage.data.cache_memory_index.is_empty()
            && self.storage.data.cache_memory_subtree.is_empty()
        {
            return false;
        }
        let Some((origin, nodes)) = nodes() else {
            return false;
        };
        let root = ResourceMemoryIntervalNode {
            block: origin.base.clone(),
            level: 32,
            start: 0,
        };
        if !self
            .storage
            .data
            .cache_memory_subtree
            .contains_key(&(origin.clone(), root))
        {
            return false;
        }
        for node in nodes {
            for ancestor in memory_interval_ancestors(&node) {
                crate::instrumentation::record_deterministic_work(1);
                if self
                    .storage
                    .data
                    .cache_memory_index
                    .get(&(origin.clone(), ancestor))
                    .is_some_and(|bucket| !bucket.is_empty())
                {
                    return true;
                }
            }
            crate::instrumentation::record_deterministic_work(1);
            if self
                .storage
                .data
                .cache_memory_subtree
                .get(&(origin.clone(), node))
                .is_some_and(|bucket| !bucket.is_empty())
            {
                return true;
            }
        }
        false
    }

    /// Whether an active borrow may protect memory, including composite borrows
    /// whose one-level frontier enumerated no bytes.
    ///
    /// A zero count skips write-barrier alias discovery. Loop and branch havoc
    /// also need this fail-closed answer when no checked write set is available.
    /// Read the maintained count; do not rediscover it from borrows or scopes.
    pub(crate) fn has_active_memory_borrows(&self) -> bool {
        self.storage.data.active_memory_borrows != 0
    }

    fn issue(
        &self,
        evidence: BorrowTransitionEvidence,
    ) -> Result<CheckedBorrowTransition, BorrowRefusal> {
        // Validate at issue time; applying repeats the same local transition
        // check against the exact predecessor.
        self.apply_evidence(&evidence)?;
        let after_state = BorrowLedgerStateId::fresh();
        Ok(CheckedBorrowTransition {
            before_state: self.storage.state,
            after_state,
            checked_after_state: after_state,
            checked_evidence: evidence.clone(),
            evidence,
        })
    }

    fn require_arena(&self, arena: u64) -> Result<(), BorrowRefusal> {
        (arena == self.storage.data.arena)
            .then_some(())
            .ok_or(BorrowRefusal::WrongArena)
    }

    fn require_participant(&self, participant: BorrowParticipantId) -> Result<(), BorrowRefusal> {
        (participant.arena == self.storage.data.arena)
            .then_some(())
            .ok_or(BorrowRefusal::WrongArena)
    }

    fn apply_evidence(
        &self,
        evidence: &BorrowTransitionEvidence,
    ) -> Result<BorrowLedgerData, BorrowRefusal> {
        crate::instrumentation::record_deterministic_work(1);
        let mut data = self.storage.data.clone();
        match evidence {
            BorrowTransitionEvidence::OpenExclusiveCall(binding) => {
                self.apply_exclusive_open(&mut data, binding)?
            }
            BorrowTransitionEvidence::ReturnExclusiveCall { binding, holder } => {
                self.apply_exclusive_return(&mut data, binding, *holder)?
            }
            BorrowTransitionEvidence::Lend {
                lender,
                borrower,
                support,
                escrow,
                scope,
                borrow,
                root,
            } => {
                if !escrow.is_own() {
                    return Err(BorrowRefusal::NotOwnership);
                }
                if *support == ResourceOccurrenceId::default() {
                    return Err(BorrowRefusal::MissingBacking);
                }
                self.require_participant(*lender)?;
                self.require_participant(*borrower)?;
                if !matches!(
                    escrow.resource(),
                    Resource::Memory(_) | Resource::Token { .. }
                ) && !is_mutex_lifetime_owner(escrow)
                {
                    return Err(BorrowRefusal::UnsupportedResource);
                }
                if scope.arena != data.arena
                    || borrow.arena != data.arena
                    || root.arena != data.arena
                {
                    return Err(BorrowRefusal::WrongArena);
                }
                if scope.ordinal != data.next_scope
                    || borrow.ordinal != data.next_borrow
                    || root.ordinal != data.next_share
                {
                    return Err(BorrowRefusal::InvalidEvidence);
                }
                let memory_backing = match escrow.resource() {
                    Resource::Footprint(_)
                    | Resource::Parameter(_)
                    | Resource::Emp
                    | Resource::Star(_) => {
                        return Err(BorrowRefusal::InvalidEvidence);
                    }
                    Resource::Memory(range) => vec![range.clone()],
                    Resource::Token { .. } | Resource::MutexLive(_) => Vec::new(),
                    Resource::Composite { .. }
                    | Resource::PopulationAuthority(_)
                    | Resource::Instance(_)
                    | Resource::ConditionalMutexGuard(_)
                    | Resource::MutexGuard(_)
                    | Resource::MutexUse(_)
                    | Resource::Publication(_)
                    | Resource::Iterated(_) => {
                        return Err(BorrowRefusal::UnsupportedResource);
                    }
                };
                let protects_memory = !memory_backing.is_empty();
                data.next_scope = data
                    .next_scope
                    .checked_add(1)
                    .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
                data.next_borrow = data
                    .next_borrow
                    .checked_add(1)
                    .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
                data.next_share = data
                    .next_share
                    .checked_add(1)
                    .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
                data.scopes = data.scopes.with_inserted(
                    *scope,
                    BorrowScopeRecord {
                        borrow: *borrow,
                        root: *root,
                        close_right: Some(*lender),
                        active: true,
                        parent: None,
                        parent_share: None,
                        dependencies: crate::persistent::PersistentSet::default(),
                        holds: crate::persistent::PersistentSet::default(),
                    },
                );
                data.borrows = data.borrows.with_inserted(
                    *borrow,
                    BorrowRecord {
                        scope: *scope,
                        mutex_root: is_mutex_lifetime_owner(escrow).then_some(*borrow),
                        assumed_mutex: None,
                        assumed_mutex_protected: None,
                        support: *support,
                        escrow: Some(escrow.clone()),
                        restoration_frontier: Arc::new(vec![escrow.clone()]),
                        permitted: if is_mutex_lifetime_owner(escrow) {
                            Vec::new()
                        } else {
                            vec![ResourceFact::View(escrow.resource().clone())]
                        }
                        .into(),
                        origin: BorrowOrigin::Escrowed(*lender),
                        recovered: false,
                        memory_backing: memory_backing.clone(),
                    },
                );
                data.shares = data.shares.with_inserted(
                    *root,
                    BorrowShareRecord {
                        scope: *scope,
                        parent: None,
                        children: None,
                        holder: Some(*borrower),
                        pinned_by: None,
                    },
                );
                data.active_footprint = data.active_footprint.with_borrow(*borrow, &memory_backing);
                for range in &memory_backing {
                    update_indexed_memory_range(&mut data, range, *borrow, true)?;
                }
                data.unindexed_memory = with_unindexed_memory(
                    &data.unindexed_memory,
                    *borrow,
                    &symbolic_memory_ranges(&memory_backing),
                );
                if protects_memory {
                    data.active_memory_borrows = data
                        .active_memory_borrows
                        .checked_add(1)
                        .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
                }
            }
            BorrowTransitionEvidence::LendComposite {
                lender,
                borrower,
                support,
                support_fact,
                escrow,
                backing,
                adapted,
                scope,
                borrow,
                root,
            } => {
                if !escrow.is_own()
                    || support_fact != escrow
                    || !matches!(escrow.resource(), Resource::Composite { .. })
                {
                    return Err(BorrowRefusal::UnsupportedResource);
                }
                if *support == ResourceOccurrenceId::default() {
                    return Err(BorrowRefusal::MissingBacking);
                }
                self.require_participant(*lender)?;
                self.require_participant(*borrower)?;
                if backing
                    .iter()
                    .any(|fact| matches!(fact.resource(), Resource::Instance(_)))
                {
                    return Err(BorrowRefusal::UnsupportedResource);
                }
                // An adapted description is another name for the very bytes
                // this escrow suspends, never a second authority: it is a
                // composite view and it carries no backing of its own.
                if adapted.iter().any(|description| {
                    !description.is_view()
                        || !matches!(description.resource(), Resource::Composite { .. })
                }) {
                    return Err(BorrowRefusal::UnsupportedResource);
                }
                if scope.arena != data.arena
                    || borrow.arena != data.arena
                    || root.arena != data.arena
                    || scope.ordinal != data.next_scope
                    || borrow.ordinal != data.next_borrow
                    || root.ordinal != data.next_share
                {
                    return Err(BorrowRefusal::InvalidEvidence);
                }
                let memory_backing = backing
                    .iter()
                    .filter_map(ResourceFact::memory_own_range)
                    .cloned()
                    .collect::<Vec<_>>();
                // A composite head is memory whether or not its one-level
                // frontier enumerated any of it.
                let protects_memory = true;
                data.next_scope = data
                    .next_scope
                    .checked_add(1)
                    .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
                data.next_borrow = data
                    .next_borrow
                    .checked_add(1)
                    .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
                data.next_share = data
                    .next_share
                    .checked_add(1)
                    .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
                data.scopes = data.scopes.with_inserted(
                    *scope,
                    BorrowScopeRecord {
                        borrow: *borrow,
                        root: *root,
                        close_right: Some(*lender),
                        active: true,
                        parent: None,
                        parent_share: None,
                        dependencies: crate::persistent::PersistentSet::default(),
                        holds: crate::persistent::PersistentSet::default(),
                    },
                );
                data.borrows = data.borrows.with_inserted(
                    *borrow,
                    BorrowRecord {
                        scope: *scope,
                        mutex_root: None,
                        assumed_mutex: None,
                        assumed_mutex_protected: None,
                        support: *support,
                        escrow: Some(escrow.clone()),
                        restoration_frontier: Arc::new(backing.clone()),
                        permitted: std::iter::once(ResourceFact::View(escrow.resource().clone()))
                            .chain(
                                backing
                                    .iter()
                                    .map(|fact| ResourceFact::View(fact.resource().clone())),
                            )
                            .chain(adapted.iter().cloned())
                            .collect(),
                        origin: BorrowOrigin::Escrowed(*lender),
                        recovered: false,
                        memory_backing: memory_backing.clone(),
                    },
                );
                data.shares = data.shares.with_inserted(
                    *root,
                    BorrowShareRecord {
                        scope: *scope,
                        parent: None,
                        children: None,
                        holder: Some(*borrower),
                        pinned_by: None,
                    },
                );
                data.active_footprint = data.active_footprint.with_borrow(*borrow, &memory_backing);
                for range in &memory_backing {
                    update_indexed_memory_range(&mut data, range, *borrow, true)?;
                }
                data.unindexed_memory = with_unindexed_memory(
                    &data.unindexed_memory,
                    *borrow,
                    &symbolic_memory_ranges(&memory_backing),
                );
                if protects_memory {
                    data.active_memory_borrows = data
                        .active_memory_borrows
                        .checked_add(1)
                        .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
                }
            }
            BorrowTransitionEvidence::BorrowedMutexUseRoot {
                holder,
                support,
                mutex,
                protected,
                initialization,
                scope,
                borrow,
                root,
            } => {
                self.require_participant(*holder)?;
                if *support == ResourceOccurrenceId::default() {
                    return Err(BorrowRefusal::MissingBacking);
                }
                if scope.arena != data.arena
                    || borrow.arena != data.arena
                    || root.arena != data.arena
                    || scope.ordinal != data.next_scope
                    || borrow.ordinal != data.next_borrow
                    || root.ordinal != data.next_share
                {
                    return Err(BorrowRefusal::InvalidEvidence);
                }
                data.next_scope = data
                    .next_scope
                    .checked_add(1)
                    .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
                data.next_borrow = data
                    .next_borrow
                    .checked_add(1)
                    .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
                data.next_share = data
                    .next_share
                    .checked_add(1)
                    .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
                data.scopes = data.scopes.with_inserted(
                    *scope,
                    BorrowScopeRecord {
                        borrow: *borrow,
                        root: *root,
                        close_right: None,
                        active: true,
                        parent: None,
                        parent_share: None,
                        dependencies: PersistentSet::default(),
                        holds: PersistentSet::default(),
                    },
                );
                data.borrows = data.borrows.with_inserted(
                    *borrow,
                    BorrowRecord {
                        scope: *scope,
                        mutex_root: Some(*borrow),
                        support: *support,
                        assumed_mutex: Some(initialization.description(mutex)),
                        assumed_mutex_protected: protected.clone(),
                        escrow: None,
                        restoration_frontier: Arc::new(Vec::new()),
                        permitted: Vec::new().into(),
                        origin: BorrowOrigin::BorrowedContractInput,
                        recovered: false,
                        memory_backing: Vec::new(),
                    },
                );
                data.shares = data.shares.with_inserted(
                    *root,
                    BorrowShareRecord {
                        scope: *scope,
                        parent: None,
                        children: None,
                        holder: Some(*holder),
                        pinned_by: None,
                    },
                );
            }
            BorrowTransitionEvidence::BorrowedRoot {
                local,
                holder,
                support,
                viewed,
                backing,
                scope,
                borrow,
                root,
            } => {
                self.require_participant(*holder)?;
                if let Some((lender, backing)) = local {
                    self.require_participant(*lender)?;
                    if backing.viewed != *viewed {
                        return Err(BorrowRefusal::InvalidEvidence);
                    }
                }
                if *support == ResourceOccurrenceId::default() {
                    return Err(BorrowRefusal::MissingBacking);
                }
                let valid_backing = match viewed.resource() {
                    Resource::Memory(_) | Resource::Token { .. } => backing.is_empty(),
                    Resource::Composite { .. } => backing.iter().all(|piece| {
                        piece.is_view() && !matches!(piece.resource(), Resource::Instance(_))
                    }),
                    _ => false,
                };
                if !viewed.is_view() || !valid_backing {
                    return Err(BorrowRefusal::UnsupportedResource);
                }
                if scope.arena != data.arena
                    || borrow.arena != data.arena
                    || root.arena != data.arena
                    || scope.ordinal != data.next_scope
                    || borrow.ordinal != data.next_borrow
                    || root.ordinal != data.next_share
                {
                    return Err(BorrowRefusal::InvalidEvidence);
                }
                let mut permitted = vec![viewed.clone()];
                permitted.extend(backing.iter().cloned());
                let memory_backing = permitted
                    .iter()
                    .filter_map(ResourceFact::memory_range)
                    .cloned()
                    .collect::<Vec<_>>();
                let protects_memory = borrow_protects_memory(&memory_backing, permitted.iter());
                data.next_scope = data
                    .next_scope
                    .checked_add(1)
                    .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
                data.next_borrow = data
                    .next_borrow
                    .checked_add(1)
                    .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
                data.next_share = data
                    .next_share
                    .checked_add(1)
                    .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
                data.scopes = data.scopes.with_inserted(
                    *scope,
                    BorrowScopeRecord {
                        borrow: *borrow,
                        root: *root,
                        close_right: local.as_ref().map(|(lender, _)| *lender),
                        active: true,
                        parent: None,
                        parent_share: None,
                        dependencies: crate::persistent::PersistentSet::default(),
                        holds: crate::persistent::PersistentSet::default(),
                    },
                );
                data.borrows = data.borrows.with_inserted(
                    *borrow,
                    BorrowRecord {
                        scope: *scope,
                        mutex_root: None,
                        assumed_mutex: None,
                        assumed_mutex_protected: None,
                        support: *support,
                        escrow: None,
                        restoration_frontier: Arc::new(Vec::new()),
                        permitted: permitted.into(),
                        origin: local
                            .as_ref()
                            .map_or(BorrowOrigin::BorrowedContractInput, |(lender, _)| {
                                BorrowOrigin::LocalStorage(*lender)
                            }),
                        recovered: false,
                        memory_backing: memory_backing.clone(),
                    },
                );
                data.shares = data.shares.with_inserted(
                    *root,
                    BorrowShareRecord {
                        scope: *scope,
                        parent: None,
                        children: None,
                        holder: Some(*holder),
                        pinned_by: None,
                    },
                );
                data.active_footprint = data.active_footprint.with_borrow(*borrow, &memory_backing);
                for range in &memory_backing {
                    update_indexed_memory_range(&mut data, range, *borrow, true)?;
                }
                data.unindexed_memory = with_unindexed_memory(
                    &data.unindexed_memory,
                    *borrow,
                    &symbolic_memory_ranges(&memory_backing),
                );
                if protects_memory {
                    data.active_memory_borrows = data
                        .active_memory_borrows
                        .checked_add(1)
                        .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
                }
            }
            BorrowTransitionEvidence::Reborrow {
                parent,
                lender,
                borrower,
                scope,
                borrow,
                root,
            } => {
                let (permitted, memory_backing, mutex_root, repeats_parent_footprint) = match parent
                {
                    ReborrowBinding::View(binding) => {
                        self.validate_view_binding(binding.clone(), *lender)?;
                        let record = self
                            .storage
                            .data
                            .borrows
                            .get(&binding.borrow)
                            .ok_or(BorrowRefusal::MissingBorrow)?;
                        let (permitted, backing) = reborrowed_authority(record, &binding.viewed);
                        let repeats_parent = backing.len() == record.memory_backing.len()
                            && backing
                                .iter()
                                .zip(&record.memory_backing)
                                .all(|(child, parent)| child.spatial_key() == parent.spatial_key());
                        (permitted, backing, None, repeats_parent)
                    }
                    ReborrowBinding::MutexUse(binding) => {
                        self.mutex_use_identity_description(*binding, *lender)?;
                        let record = self
                            .storage
                            .data
                            .borrows
                            .get(&binding.0.borrow)
                            .ok_or(BorrowRefusal::MissingBorrow)?;
                        (Vec::new(), Vec::new(), record.mutex_root, false)
                    }
                };
                let parent = parent.authority();
                self.require_participant(*lender)?;
                self.require_participant(*borrower)?;
                let parent_scope = data
                    .scopes
                    .get(&parent.scope)
                    .cloned()
                    .ok_or(BorrowRefusal::MissingScope)?;
                let parent_share = data
                    .shares
                    .get(&parent.share)
                    .cloned()
                    .ok_or(BorrowRefusal::MissingShare)?;
                if scope.arena != data.arena
                    || borrow.arena != data.arena
                    || root.arena != data.arena
                    || scope.ordinal != data.next_scope
                    || borrow.ordinal != data.next_borrow
                    || root.ordinal != data.next_share
                {
                    return Err(BorrowRefusal::MissingBorrowBinding);
                }
                data.next_scope = data
                    .next_scope
                    .checked_add(1)
                    .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
                data.next_borrow = data
                    .next_borrow
                    .checked_add(1)
                    .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
                data.next_share = data
                    .next_share
                    .checked_add(1)
                    .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
                data.scopes = data.scopes.with_inserted(
                    parent.scope,
                    BorrowScopeRecord {
                        dependencies: parent_scope.dependencies.with_value(*scope),
                        ..parent_scope
                    },
                );
                data.shares = data.shares.with_inserted(
                    parent.share,
                    BorrowShareRecord {
                        holder: None,
                        pinned_by: Some(*scope),
                        ..parent_share
                    },
                );
                data.scopes = data.scopes.with_inserted(
                    *scope,
                    BorrowScopeRecord {
                        borrow: *borrow,
                        root: *root,
                        close_right: Some(*lender),
                        active: true,
                        parent: Some(parent.scope),
                        parent_share: Some(parent.share),
                        dependencies: crate::persistent::PersistentSet::default(),
                        holds: crate::persistent::PersistentSet::default(),
                    },
                );
                data.borrows = data.borrows.with_inserted(
                    *borrow,
                    BorrowRecord {
                        scope: *scope,
                        mutex_root,
                        assumed_mutex: None,
                        assumed_mutex_protected: None,
                        support: parent.support,
                        escrow: None,
                        restoration_frontier: Arc::new(Vec::new()),
                        permitted: permitted.clone().into(),
                        origin: BorrowOrigin::Reborrowed,
                        recovered: false,
                        memory_backing: memory_backing.clone(),
                    },
                );
                data.shares = data.shares.with_inserted(
                    *root,
                    BorrowShareRecord {
                        scope: *scope,
                        parent: None,
                        children: None,
                        holder: Some(*borrower),
                        pinned_by: None,
                    },
                );
                // The parent remains pinned. Reuse its footprint for an
                // exact repeat, retaining any other checked child spelling.
                if !repeats_parent_footprint {
                    data.active_footprint =
                        data.active_footprint.with_borrow(*borrow, &memory_backing);
                }
                for range in &memory_backing {
                    // A symbolic parent range stays protected by the parent
                    // entry, which remains active while its share is pinned.
                    update_indexed_memory_range(&mut data, range, *borrow, true)?;
                }
                // Counted by the same predicate `End` decrements with, over
                // the narrowed authority this child actually holds, so a
                // reborrow of a byte-less composite borrow is conserved.
                if borrow_protects_memory(&memory_backing, permitted.iter()) {
                    data.active_memory_borrows = data
                        .active_memory_borrows
                        .checked_add(1)
                        .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
                }
            }
            BorrowTransitionEvidence::Split {
                share,
                holder,
                left_holder,
                right_holder,
                left,
                right,
            } => {
                let parent = data
                    .shares
                    .get(share)
                    .cloned()
                    .ok_or(BorrowRefusal::MissingShare)?;
                if parent.holder != Some(*holder) {
                    return Err(BorrowRefusal::WrongHolder);
                }
                if !data
                    .scopes
                    .get(&parent.scope)
                    .is_some_and(|scope| scope.active)
                {
                    return Err(BorrowRefusal::ScopeEnded);
                }
                let expected_right = data
                    .next_share
                    .checked_add(1)
                    .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
                if left.arena != data.arena
                    || right.arena != data.arena
                    || left.ordinal != data.next_share
                    || right.ordinal != expected_right
                {
                    return Err(BorrowRefusal::InvalidEvidence);
                }
                data.next_share = data
                    .next_share
                    .checked_add(2)
                    .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
                data.shares = data.shares.with_inserted(
                    *share,
                    BorrowShareRecord {
                        holder: None,
                        children: Some((*left, *right)),
                        ..parent.clone()
                    },
                );
                for (child, child_holder) in [(*left, *left_holder), (*right, *right_holder)] {
                    data.shares = data.shares.with_inserted(
                        child,
                        BorrowShareRecord {
                            scope: parent.scope,
                            parent: Some(*share),
                            children: None,
                            holder: Some(child_holder),
                            pinned_by: None,
                        },
                    );
                }
            }
            BorrowTransitionEvidence::Transfer { share, from, to } => {
                let record = data
                    .shares
                    .get(share)
                    .cloned()
                    .ok_or(BorrowRefusal::MissingShare)?;
                if record.holder != Some(*from) {
                    return Err(BorrowRefusal::WrongHolder);
                }
                data.shares = data.shares.with_inserted(
                    *share,
                    BorrowShareRecord {
                        holder: Some(*to),
                        ..record
                    },
                );
            }
            BorrowTransitionEvidence::Join {
                left,
                right,
                holder,
            } => {
                let left_record = data
                    .shares
                    .get(left)
                    .cloned()
                    .ok_or(BorrowRefusal::MissingShare)?;
                let right_record = data
                    .shares
                    .get(right)
                    .cloned()
                    .ok_or(BorrowRefusal::MissingShare)?;
                if left_record.holder != Some(*holder) || right_record.holder != Some(*holder) {
                    return Err(BorrowRefusal::WrongHolder);
                }
                if left_record.scope != right_record.scope {
                    return Err(BorrowRefusal::WrongScope);
                }
                let parent = left_record.parent.ok_or(BorrowRefusal::NotSiblings)?;
                if right_record.parent != Some(parent)
                    || data.shares.get(&parent).and_then(|record| record.children)
                        != Some((*left, *right))
                {
                    return Err(BorrowRefusal::NotSiblings);
                }
                for child in [*left, *right] {
                    let record = data.shares.get(&child).cloned().expect("checked child");
                    data.shares = data.shares.with_inserted(
                        child,
                        BorrowShareRecord {
                            holder: None,
                            ..record
                        },
                    );
                }
                let parent_record = data
                    .shares
                    .get(&parent)
                    .cloned()
                    .ok_or(BorrowRefusal::MissingShare)?;
                data.shares = data.shares.with_inserted(
                    parent,
                    BorrowShareRecord {
                        holder: Some(*holder),
                        ..parent_record
                    },
                );
            }
            BorrowTransitionEvidence::Hold {
                binding,
                holder,
                hold,
            } => {
                self.validate_authority_binding(*binding, *holder)?;
                let scope_record = data
                    .scopes
                    .get(&binding.scope)
                    .cloned()
                    .ok_or(BorrowRefusal::MissingScope)?;
                if hold.arena != data.arena || hold.ordinal != data.next_hold {
                    return Err(BorrowRefusal::InvalidEvidence);
                }
                data.next_hold = data
                    .next_hold
                    .checked_add(1)
                    .ok_or(BorrowRefusal::IdentitySpaceExhausted)?;
                data.holds = data.holds.with_inserted(*hold, (binding.scope, *holder));
                data.scopes = data.scopes.with_inserted(
                    binding.scope,
                    BorrowScopeRecord {
                        holds: scope_record.holds.with_value(*hold),
                        ..scope_record
                    },
                );
            }
            BorrowTransitionEvidence::Release {
                hold,
                scope,
                holder,
            } => {
                if hold.arena != data.arena || holder.arena != data.arena {
                    return Err(BorrowRefusal::WrongArena);
                }
                let (actual_scope, placed_by) = data
                    .holds
                    .get(hold)
                    .copied()
                    .ok_or(BorrowRefusal::MissingScope)?;
                if actual_scope != *scope {
                    return Err(BorrowRefusal::InvalidEvidence);
                }
                if placed_by != *holder {
                    return Err(BorrowRefusal::WrongHolder);
                }
                let scope_record = data
                    .scopes
                    .get(scope)
                    .cloned()
                    .ok_or(BorrowRefusal::MissingScope)?;
                data.holds = data.holds.without_key(hold);
                data.scopes = data.scopes.with_inserted(
                    *scope,
                    BorrowScopeRecord {
                        holds: scope_record.holds.without_value(hold),
                        ..scope_record
                    },
                );
            }
            BorrowTransitionEvidence::End { scope, holder } => {
                let scope_record = data
                    .scopes
                    .get(scope)
                    .cloned()
                    .ok_or(BorrowRefusal::MissingScope)?;
                if !scope_record.active {
                    return Err(BorrowRefusal::ScopeEnded);
                }
                if scope_record.close_right != Some(*holder) {
                    return Err(BorrowRefusal::WrongHolder);
                }
                if !scope_record.dependencies.is_empty() || !scope_record.holds.is_empty() {
                    return Err(BorrowRefusal::ActiveDependency);
                }
                let root = data
                    .shares
                    .get(&scope_record.root)
                    .cloned()
                    .ok_or(BorrowRefusal::MissingShare)?;
                if root.holder != Some(*holder) {
                    return Err(BorrowRefusal::ShareStillSplit);
                }
                data.shares = data.shares.with_inserted(
                    scope_record.root,
                    BorrowShareRecord {
                        holder: None,
                        ..root
                    },
                );
                data.scopes = data.scopes.with_inserted(
                    *scope,
                    BorrowScopeRecord {
                        active: false,
                        ..scope_record
                    },
                );
                if let Some(record) = data.borrows.get(&scope_record.borrow).cloned() {
                    if !matches!(record.origin, BorrowOrigin::Reborrowed) {
                        data.active_footprint =
                            data.active_footprint.without_borrow(scope_record.borrow);
                    }
                    data.unindexed_memory = without_unindexed_memory(
                        &data.unindexed_memory,
                        scope_record.borrow,
                        &symbolic_memory_ranges(&record.memory_backing),
                    );
                    for range in &record.memory_backing {
                        update_indexed_memory_range(&mut data, range, scope_record.borrow, false)?;
                    }
                    if borrow_protects_memory(&record.memory_backing, record.permitted.iter()) {
                        data.active_memory_borrows = data
                            .active_memory_borrows
                            .checked_sub(1)
                            .ok_or(BorrowRefusal::InvalidEvidence)?;
                    }
                }
                if let Some(parent) = data.scopes.get(scope).and_then(|record| record.parent) {
                    let parent_record = data
                        .scopes
                        .get(&parent)
                        .cloned()
                        .ok_or(BorrowRefusal::MissingScope)?;
                    data.scopes = data.scopes.with_inserted(
                        parent,
                        BorrowScopeRecord {
                            dependencies: parent_record.dependencies.without_value(scope),
                            ..parent_record
                        },
                    );
                    if let Some(parent_share) = scope_record.parent_share {
                        let pinned = data
                            .shares
                            .get(&parent_share)
                            .cloned()
                            .ok_or(BorrowRefusal::MissingShare)?;
                        if pinned.pinned_by != Some(*scope) || pinned.holder.is_some() {
                            return Err(BorrowRefusal::InvalidEvidence);
                        }
                        data.shares = data.shares.with_inserted(
                            parent_share,
                            BorrowShareRecord {
                                holder: Some(
                                    scope_record
                                        .close_right
                                        .ok_or(BorrowRefusal::InvalidEvidence)?,
                                ),
                                pinned_by: None,
                                ..pinned
                            },
                        );
                    }
                }
            }
            BorrowTransitionEvidence::Recover { borrow, holder } => {
                let record = data
                    .borrows
                    .get(borrow)
                    .cloned()
                    .ok_or(BorrowRefusal::MissingBorrow)?;
                let BorrowOrigin::Escrowed(recovery_right) = record.origin else {
                    return Err(BorrowRefusal::InvalidEvidence);
                };
                if recovery_right != *holder {
                    return Err(BorrowRefusal::WrongHolder);
                }
                if record.recovered {
                    return Err(BorrowRefusal::AlreadyRecovered);
                }
                if data
                    .scopes
                    .get(&record.scope)
                    .is_some_and(|scope| scope.active)
                {
                    return Err(BorrowRefusal::ScopeStillActive);
                }
                data.borrows = data.borrows.with_inserted(
                    *borrow,
                    BorrowRecord {
                        recovered: true,
                        ..record
                    },
                );
            }
        }
        Ok(data)
    }

    #[cfg(test)]
    pub(in crate::kernel) fn invariant_holds(&self) -> bool {
        if !self.exclusive_calls_invariant() {
            return false;
        }
        let data = &self.storage.data;
        let mut expected_cache_index = CacheProtectionIndex::default();
        let mut expected_cache_subtree = CacheProtectionIndex::default();
        let mut expected_automatic_storage = PersistentMap::default();
        for (borrow, record) in data.borrows.iter() {
            if !data
                .scopes
                .get(&record.scope)
                .is_some_and(|scope| scope.active)
            {
                continue;
            }
            for range in &record.memory_backing {
                update_automatic_storage_borrows(
                    &mut expected_automatic_storage,
                    range,
                    *borrow,
                    true,
                );
                if let Some((origin, nodes)) = cache_protection_nodes(range) {
                    for node in nodes {
                        for ancestor in memory_interval_ancestors(&node) {
                            update_cache_protection_bucket(
                                &mut expected_cache_subtree,
                                (origin.clone(), ancestor),
                                *borrow,
                                true,
                            );
                        }
                        update_cache_protection_bucket(
                            &mut expected_cache_index,
                            (origin.clone(), node),
                            *borrow,
                            true,
                        );
                    }
                }
            }
        }
        if expected_automatic_storage != data.automatic_storage_borrows
            || !expected_cache_index
                .iter()
                .eq(data.cache_memory_index.iter())
            || !expected_cache_subtree
                .iter()
                .eq(data.cache_memory_subtree.iter())
        {
            return false;
        }
        let mut expected_unindexed = BTreeMap::new();
        for (borrow_id, borrow) in data.borrows.iter() {
            if matches!(borrow.origin, BorrowOrigin::Reborrowed)
                || !data
                    .scopes
                    .get(&borrow.scope)
                    .is_some_and(|scope| scope.active)
            {
                continue;
            }
            for range in symbolic_memory_ranges(&borrow.memory_backing) {
                expected_unindexed
                    .entry((range.base().base.clone(), *borrow_id))
                    .or_insert_with(Vec::new)
                    .push(range);
            }
        }
        let mut actual_unindexed = BTreeMap::new();
        for (block, bucket) in data.unindexed_memory.iter() {
            if bucket.is_empty() {
                return false;
            }
            for (borrow_id, ranges) in bucket.iter() {
                if ranges.is_empty() || ranges.iter().any(|range| &range.base().base != block) {
                    return false;
                }
                actual_unindexed.insert((block.clone(), *borrow_id), ranges.clone());
            }
        }
        if expected_unindexed != actual_unindexed {
            return false;
        }
        // The fail-closed barrier counter is exactly the number of live borrows
        // that protect memory, whether or not they enumerated any bytes.
        let expected_active_memory_borrows = data
            .borrows
            .iter()
            .filter(|(_, borrow)| {
                data.scopes
                    .get(&borrow.scope)
                    .is_some_and(|scope| scope.active)
                    && borrow_protects_memory(&borrow.memory_backing, borrow.permitted.iter())
            })
            .count();
        if data.active_memory_borrows != expected_active_memory_borrows {
            return false;
        }
        let expected_nonlocal_indexed_ranges = data
            .borrows
            .iter()
            .filter(|(_, borrow)| {
                data.scopes
                    .get(&borrow.scope)
                    .is_some_and(|scope| scope.active)
            })
            .flat_map(|(_, borrow)| &borrow.memory_backing)
            .filter(|range| {
                !range.base().base.is_local_block() && ledger_interval_nodes(range).is_some()
            })
            .count();
        if data.active_nonlocal_indexed_ranges != expected_nonlocal_indexed_ranges {
            return false;
        }
        for (borrow_id, borrow) in data.borrows.iter() {
            if borrow_id.arena != data.arena {
                return false;
            }
            let Some(scope) = data.scopes.get(&borrow.scope) else {
                return false;
            };
            if borrow.recovered && scope.active {
                return false;
            }
            if borrow.assumed_mutex_protected.is_some() && borrow.assumed_mutex.is_none() {
                return false;
            }
            if borrow.assumed_mutex.is_some()
                && (borrow.origin != BorrowOrigin::BorrowedContractInput
                    || borrow.mutex_root != Some(*borrow_id))
            {
                return false;
            }
            if let Some(root_id) = borrow.mutex_root {
                let Some(root) = data.borrows.get(&root_id) else {
                    return false;
                };
                if root.mutex_root != Some(root_id)
                    || root.support != borrow.support
                    || root.mutex_identity_description().is_none()
                    || !borrow.permitted.is_empty()
                    || !borrow.memory_backing.is_empty()
                    || (scope.active
                        && (root.recovered
                            || !data.scopes.get(&root.scope).is_some_and(|s| s.active)))
                    || (root_id != *borrow_id
                        && (borrow.escrow.is_some()
                            || borrow.assumed_mutex.is_some()
                            || borrow.origin != BorrowOrigin::Reborrowed))
                {
                    return false;
                }
            }
            let origin_is_valid = match &borrow.origin {
                BorrowOrigin::Escrowed(recovery_right) => {
                    borrow.escrow.as_ref().is_some_and(ResourceFact::is_own)
                        && scope.close_right == Some(*recovery_right)
                        && scope.parent.is_none()
                }
                BorrowOrigin::Reborrowed => {
                    borrow.escrow.is_none()
                        && scope.close_right.is_some()
                        && scope.parent.is_some()
                        && !borrow.recovered
                }
                BorrowOrigin::LocalStorage(lender) => {
                    borrow.escrow.is_none()
                        && scope.close_right == Some(*lender)
                        && scope.parent.is_none()
                        && !borrow.recovered
                        && borrow.support != ResourceOccurrenceId::default()
                        && borrow
                            .permitted
                            .iter()
                            .all(|fact| fact.is_view() && fact.memory_range().is_some())
                }
                BorrowOrigin::BorrowedContractInput => {
                    borrow.escrow.is_none()
                        && scope.close_right.is_none()
                        && scope.parent.is_none()
                        && !borrow.recovered
                        && borrow.support != ResourceOccurrenceId::default()
                        && borrow.permitted.iter().all(ResourceFact::is_view)
                }
            };
            if !origin_is_valid {
                return false;
            }
        }
        for (hold, (scope, _)) in data.holds.iter() {
            if hold.arena != data.arena
                || !data
                    .scopes
                    .get(scope)
                    .is_some_and(|record| record.active && record.holds.contains(hold))
            {
                return false;
            }
        }
        for (scope_id, scope) in data.scopes.iter() {
            if scope_id.arena != data.arena || scope.root.arena != data.arena {
                return false;
            }
            if scope
                .holds
                .iter()
                .any(|hold| data.holds.get(hold).map(|(held, _)| held) != Some(scope_id))
            {
                return false;
            }
            let Some(active_leaves) = self.conserved_active_leaves(*scope_id, scope.root) else {
                return false;
            };
            if scope.active != (active_leaves > 0) {
                return false;
            }
        }
        data.shares
            .iter()
            .all(|(share, record)| share.arena == data.arena && record.scope.arena == data.arena)
    }

    #[cfg(test)]
    fn conserved_active_leaves(&self, scope: BorrowScopeId, share: BorrowShareId) -> Option<usize> {
        let record = self.storage.data.shares.get(&share)?;
        if record.scope != scope {
            return None;
        }
        if record.holder.is_some() {
            return (!self.descendant_is_active(record)).then_some(1);
        }
        if let Some(pinning_scope) = record.pinned_by {
            // A leaf pinned under a child scope is still one conserved
            // share: the child holds it until that scope ends.
            return self
                .storage
                .data
                .scopes
                .get(&pinning_scope)
                .is_some_and(|scope| scope.active && scope.parent == Some(record.scope))
                .then_some(1);
        }
        match record.children {
            Some((left, right)) => Some(
                self.conserved_active_leaves(scope, left)?
                    + self.conserved_active_leaves(scope, right)?,
            ),
            None => Some(0),
        }
    }

    #[cfg(test)]
    fn descendant_is_active(&self, record: &BorrowShareRecord) -> bool {
        let Some((left, right)) = record.children else {
            return false;
        };
        [left, right].into_iter().any(|child| {
            self.storage
                .data
                .shares
                .get(&child)
                .is_some_and(|record| record.holder.is_some() || self.descendant_is_active(record))
        })
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod local_storage_tests;

#[cfg(test)]
mod hold_identity_tests;

#[cfg(test)]
mod legacy_search;
