use super::*;
use crate::kernel::BooleanOperandView;
// Staged common fold readers; producers activate after the Surface boundary.
#[allow(dead_code)]
mod retained_folds;
#[allow(dead_code)]
mod retained_matches;
#[allow(dead_code)]
mod retained_pointers;
use crate::kernel::spec::walk::{SpecNode, Visit, WalkBudget, walk_spec};
use std::collections::HashMap;

fn pointer_equality_root(view: BooleanOperandView<'_>) -> Option<&KernelTerm> {
    let BooleanOperandView::Shared(root) = view;
    matches!(
        root.node(),
        KernelTermNode::AddressEqual { .. }
            | KernelTermNode::AddressOffsetEqual { .. }
            | KernelTermNode::PointerEqual(_)
    )
    .then_some(root)
}

impl StoredConditionTerm {
    /// Consult the same retained pointer operands before and after export.
    pub(super) fn variable_collection_view(&self) -> BooleanOperandView<'_> {
        pointer_equality_root(self.operand_view())
            .map(BooleanOperandView::Shared)
            .unwrap_or_else(|| self.producer_view())
    }
}

/// Visit only the carrier-bearing leaves of shared machine arithmetic.
/// Conversion payloads and registered loads keep each collector's existing
/// scope rules; arithmetic nodes themselves introduce no variables or binders.
fn visit_machine_carrier_leaves(
    machine: &SharedMachineIntegerTerm,
    visit: impl FnMut(MachineOperandView<'_>),
) {
    visit_machine_operand_carrier_leaves(machine.operand_view(), visit);
}

fn visit_machine_operand_carrier_leaves(
    operand: MachineOperandView<'_>,
    visit: impl FnMut(MachineOperandView<'_>),
) {
    visit_machine_operand_carrier_leaves_selected(operand, true, false, visit);
}

fn visit_machine_operand_carrier_leaves_selected(
    operand: MachineOperandView<'_>,
    include_variables: bool,
    ceiling_only: bool,
    mut visit: impl FnMut(MachineOperandView<'_>),
) {
    let MachineOperandView::Shared(root) = operand else {
        visit(operand);
        return;
    };
    // A root atom needs no DAG summary. Keep the native collector's one-leaf
    // cost, including its current registry and state handling.
    if let Some(variable) = operand.variable() {
        if !include_variables {
            return;
        }
        visit(MachineOperandView::Old(&OldMachineTerm::var(*variable)));
        return;
    }
    if operand.read().is_some() {
        visit(operand);
        return;
    }
    if operand.literal().is_some() {
        return;
    }
    if is_typed_carrier_leaf(root) {
        visit(operand);
        return;
    }
    if let Some(word) = root.retained_machine_input() {
        visit(MachineOperandView::Old(word));
        return;
    }
    if is_conversion_leaf(root) {
        visit(operand);
        return;
    }
    if let Some(leaves) =
        shared_machine_conversion_leaves(root, || !checked_collection_checkpoint())
    {
        for (_, leaf) in leaves.iter() {
            if checked_collection_checkpoint() {
                return;
            }
            if let Some(word) = leaf.retained_machine_input() {
                visit(MachineOperandView::Old(word));
            } else {
                assert!(
                    is_typed_carrier_leaf(leaf) || is_conversion_leaf(leaf),
                    "conversion leaf"
                );
                visit(MachineOperandView::Shared(leaf));
            }
        }
    }
    if let Some(reads) = shared_machine_read_leaves(root, || !checked_collection_checkpoint()) {
        for (_, read) in reads.iter() {
            if checked_collection_checkpoint() {
                return;
            }
            visit(MachineOperandView::Shared(read));
        }
    }
    if !include_variables {
        return;
    }
    if let Some(written) =
        shared_machine_syntax_variables(root, || !checked_collection_checkpoint())
    {
        if ceiling_only {
            if let Some(variable) =
                written.get_less_than(&Variable(ExecutionBudget::KERNEL_VARIABLE_CEILING))
            {
                visit(MachineOperandView::Old(&OldMachineTerm::var(*variable)));
            }
            let range = crate::kernel::eval::LOAD_VARIABLE_RANGE;
            let mut previous = Variable(range.start - 1);
            while let Some(variable) = written.get_greater_than(&previous) {
                if !crate::kernel::eval::is_load_variable(variable)
                    || checked_collection_checkpoint()
                {
                    break;
                }
                visit(MachineOperandView::Old(&OldMachineTerm::var(*variable)));
                previous = *variable;
            }
            return;
        }
        for variable in written.iter() {
            if checked_collection_checkpoint() {
                return;
            }
            visit(MachineOperandView::Old(&OldMachineTerm::var(*variable)));
        }
    }
}

/// A conversion leaf that collectors read from its own node: a slice
/// count's application, an address observation, or a typed machine call.
pub(in crate::kernel) enum ConversionLeaf<'a> {
    Application(&'a [PureFunctionArgument]),
    Address(&'a Address),
    Call(Vec<PureFunctionArgument>),
}

impl ConversionLeaf<'_> {
    fn arguments(&self) -> Option<&[PureFunctionArgument]> {
        match self {
            Self::Application(arguments) => Some(arguments),
            Self::Call(arguments) => Some(arguments),
            Self::Address(_) => None,
        }
    }
}

fn is_conversion_leaf(root: &KernelTerm) -> bool {
    match root.node() {
        KernelTermNode::ApplicationCount(_) | KernelTermNode::IntegerAddress { .. } => true,
        KernelTermNode::Call { .. } => is_machine_call(root),
        _ => false,
    }
}

fn is_machine_call(root: &KernelTerm) -> bool {
    matches!(root.ty(), crate::kernel::KernelType::Program(ty)
        if MachineIntegerType::from_program_type(*ty).is_some())
}

pub(in crate::kernel) fn conversion_leaf(root: &KernelTerm) -> Option<ConversionLeaf<'_>> {
    match root.node() {
        KernelTermNode::ApplicationCount(count) => {
            Some(ConversionLeaf::Application(count.application.arguments()))
        }
        KernelTermNode::IntegerAddress { address, .. } => Some(ConversionLeaf::Address(
            address.written().expect("address observation"),
        )),
        KernelTermNode::Call { arguments, .. } if is_machine_call(root) => Some(
            ConversionLeaf::Call(KernelTermExport::default().machine_call_arguments(arguments)),
        ),
        _ => None,
    }
}

fn is_typed_carrier_leaf(root: &KernelTerm) -> bool {
    matches!(
        root.node(),
        KernelTermNode::Fold(_)
            | KernelTermNode::Match(_)
            | KernelTermNode::FloatConvert { .. }
            | KernelTermNode::IntegerToMachine { .. }
            | KernelTermNode::BoolCast { .. }
    )
}

/// Existing native leaf collectors can inspect a selected read descriptor or
/// opaque leaf without expanding the surrounding shared arithmetic DAG.
/// Each collector retains its own registry, state and binder rules.
pub(in crate::kernel) fn visit_machine_operand_scoped_leaves(
    operand: MachineOperandView<'_>,
    visit: impl FnMut(MachineOperandView<'_>),
) {
    visit_machine_operand_carrier_leaves_selected(operand, false, false, visit);
}

/// The machine-variable collector's existing carrier rules on a retained
/// operand. Written arithmetic contributes only its distinct variables and
/// conversion leaves; registered loads are resolved in the current query.
pub(in crate::kernel) fn collect_machine_bitvector_variables(
    machine: &SharedMachineIntegerTerm,
    variables: &mut BTreeSet<Variable>,
) {
    collect_machine_term_variables(machine.operand_view_preserving_casts(), false, variables);
}

fn collect_operand_bitvector_variables(
    operand: MachineOperandView<'_>,
    variables: &mut BTreeSet<Variable>,
) {
    if let MachineOperandView::Shared(_) = operand {
        if let Some((_, integer)) = operand.stored_integer_conversion() {
            collect_shared_integer_variables(&integer, variables, &mut SeenTerms::default());
            return;
        }
        if let Some((_, guard)) = operand.boolean_conversion() {
            collect_stored_condition_bitvector_variables(&guard, variables);
            return;
        }
    }
    if let MachineOperandView::Shared(root) = operand
        && matches!(root.node(), KernelTermNode::FloatConvert { .. })
    {
        variables.extend(
            retained_folds::common_variables(
                root,
                retained_folds::FoldVariableRead::ExpressionFree,
                &mut Default::default(),
            )
            .iter()
            .copied(),
        );
        return;
    }
    if let MachineOperandView::Shared(root) = operand
        && let KernelTermNode::Match(fold) = root.node()
    {
        retained_matches::collect_match_variables(
            fold,
            retained_folds::FoldVariableRead::ExpressionFree,
            variables,
        );
        return;
    }
    if let MachineOperandView::Shared(root) = operand
        && let KernelTermNode::Fold(fold) = root.node()
    {
        retained_folds::collect_fold_variables(
            fold,
            retained_folds::FoldVariableRead::ExpressionFree,
            variables,
        );
        return;
    }
    if let MachineOperandView::Shared(root) = operand
        && let Some(leaf) = conversion_leaf(root)
    {
        match leaf.arguments() {
            Some(arguments) => collect_application_connection_variables(arguments, variables),
            None => {
                let ConversionLeaf::Address(pointer) = leaf else {
                    unreachable!()
                };
                collect_pointer_bitvector_variables(pointer, variables);
            }
        }
        return;
    }
    if let Some((point, pointer, _)) = operand.read_point() {
        // A read is a leaf: its point names a place, not a term, so only
        // its address is free in it (`design/point-named-reads.md`, 4g).
        let memory = point.seen_memory();
        collect_read_point(&point.seen_memory(), variables);
        collect_pointer_bitvector_variables(pointer, variables);
        collect_stored_load_connection_variables(&memory, pointer, variables);
        collect_state_havoc_ranges(&memory, variables);
    } else if let MachineOperandView::Old(term) = operand {
        collect_bitvector_variables(term, variables);
    } else {
        unreachable!("carrier leaf");
    }
}

fn collect_operand_integer_variables_seen(
    operand: MachineOperandView<'_>,
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    if let MachineOperandView::Shared(_) = operand {
        if let Some((_, integer)) = operand.stored_integer_conversion() {
            collect_shared_integer_variables_seen(&integer, variables, seen);
            return;
        }
        if let Some((_, guard)) = operand.boolean_conversion() {
            collect_stored_condition_integer_variables(&guard, variables);
            return;
        }
    }
    if let MachineOperandView::Shared(root) = operand
        && matches!(root.node(), KernelTermNode::FloatConvert { .. })
    {
        variables.extend(
            retained_folds::common_variables(
                root,
                retained_folds::FoldVariableRead::IntegerFree,
                &mut Default::default(),
            )
            .iter()
            .copied(),
        );
        return;
    }
    if let MachineOperandView::Shared(root) = operand
        && let KernelTermNode::Match(fold) = root.node()
    {
        retained_matches::collect_match_variables(
            fold,
            retained_folds::FoldVariableRead::IntegerFree,
            variables,
        );
        return;
    }
    if let MachineOperandView::Shared(root) = operand
        && let KernelTermNode::Fold(fold) = root.node()
    {
        retained_folds::collect_fold_variables(
            fold,
            retained_folds::FoldVariableRead::IntegerFree,
            variables,
        );
        return;
    }
    if let MachineOperandView::Shared(root) = operand
        && let Some(leaf) = conversion_leaf(root)
    {
        if checked_collection_checkpoint() {
            return;
        }
        match &leaf {
            ConversionLeaf::Address(pointer) => {
                collect_pointer_integer_variables(pointer, variables, seen)
            }
            _ => collect_application_integer_variables(
                leaf.arguments().expect("application"),
                variables,
                seen,
            ),
        }
        return;
    }
    if let Some((_, pointer, _)) = operand.read() {
        collect_pointer_integer_variables(pointer, variables, seen);
    } else if let MachineOperandView::Old(term) = operand {
        collect_bitvector_integer_variables_seen(term, variables, seen);
    } else {
        unreachable!("carrier leaf");
    }
}

fn collect_machine_binder_variables_seen(
    operand: MachineOperandView<'_>,
    integer_variables: &mut BTreeSet<Variable>,
    bitvector_variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    if let Some(call) = operand.counted_application() {
        collect_application_binder_variables(
            call.arguments(),
            integer_variables,
            bitvector_variables,
            seen,
        );
    } else {
        visit_machine_operand_carrier_leaves(operand, |leaf| {
            collect_operand_binder_variables_seen(
                leaf,
                integer_variables,
                bitvector_variables,
                seen,
            );
        });
    }
}

fn collect_operand_binder_variables_seen(
    operand: MachineOperandView<'_>,
    integer_variables: &mut BTreeSet<Variable>,
    bitvector_variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    if let MachineOperandView::Shared(_) = operand {
        if let Some((_, integer)) = operand.stored_integer_conversion() {
            collect_integer_binder_variables_shared(
                &integer,
                integer_variables,
                bitvector_variables,
                seen,
            );
            return;
        }
        if let Some((_, guard)) = operand.boolean_conversion() {
            collect_condition_binder_variables(
                guard.variable_collection_view(),
                integer_variables,
                bitvector_variables,
                seen,
            );
            return;
        }
    }
    if let MachineOperandView::Shared(root) = operand
        && matches!(root.node(), KernelTermNode::FloatConvert { .. })
    {
        integer_variables.extend(
            retained_folds::common_variables(
                root,
                retained_folds::FoldVariableRead::IntegerBinders,
                &mut Default::default(),
            )
            .iter()
            .copied(),
        );
        bitvector_variables.extend(
            retained_folds::common_variables(
                root,
                retained_folds::FoldVariableRead::MachineBinders,
                &mut Default::default(),
            )
            .iter()
            .copied(),
        );
        return;
    }
    if let MachineOperandView::Shared(root) = operand
        && let KernelTermNode::Match(fold) = root.node()
    {
        retained_matches::collect_match_variables(
            fold,
            retained_folds::FoldVariableRead::IntegerBinders,
            integer_variables,
        );
        retained_matches::collect_match_variables(
            fold,
            retained_folds::FoldVariableRead::MachineBinders,
            bitvector_variables,
        );
        return;
    }
    if let MachineOperandView::Shared(root) = operand
        && let KernelTermNode::Fold(fold) = root.node()
    {
        retained_folds::collect_fold_variables(
            fold,
            retained_folds::FoldVariableRead::IntegerBinders,
            integer_variables,
        );
        retained_folds::collect_fold_variables(
            fold,
            retained_folds::FoldVariableRead::MachineBinders,
            bitvector_variables,
        );
        return;
    }
    // The existing binder collector treats read addresses as binder-free.
    if operand.read().is_some() {
        return;
    }
    if let MachineOperandView::Shared(root) = operand
        && let Some(leaf) = conversion_leaf(root)
    {
        if checked_collection_checkpoint() {
            return;
        }
        // An address observation is binder-free, as its read is.
        if let Some(arguments) = leaf.arguments() {
            collect_application_binder_variables(
                arguments,
                integer_variables,
                bitvector_variables,
                seen,
            );
        }
        return;
    }
    if let MachineOperandView::Old(term) = operand {
        collect_bitvector_binder_variables_seen(term, integer_variables, bitvector_variables, seen);
    } else {
        unreachable!("carrier leaf");
    }
}

#[derive(Default)]
struct SeenTerms {
    integers: BTreeSet<u64>,
    pointers: BTreeSet<u64>,
}
impl SeenTerms {
    fn insert(&mut self, id: u64) -> bool {
        self.integers.insert(id)
    }
}

thread_local! {
    static CONNECTION_BLOCKS: std::cell::RefCell<Option<BTreeSet<AddressBase>>> = const { std::cell::RefCell::new(None) };
}

/// Explicit values and addresses a fact names; state contents are not
/// dependencies merely because two propositions carry the same state.
pub(crate) fn collect_atomic_connection_keys(
    proposition: &Proposition,
) -> BTreeSet<AtomicConnectionKey> {
    struct Scope(Option<BTreeSet<AddressBase>>);
    impl Drop for Scope {
        fn drop(&mut self) {
            CONNECTION_BLOCKS.with(|blocks| *blocks.borrow_mut() = self.0.take());
        }
    }
    let prior = CONNECTION_BLOCKS.with(|blocks| blocks.replace(Some(BTreeSet::new())));
    let _scope = Scope(prior);
    let mut variables = BTreeSet::new();
    collect_proposition_connection_variables(proposition, &mut variables);
    let mut keys = variables
        .into_iter()
        .map(AtomicConnectionKey::Variable)
        .collect::<BTreeSet<_>>();
    CONNECTION_BLOCKS.with(|blocks| {
        keys.extend(
            blocks
                .borrow()
                .as_ref()
                .unwrap()
                .iter()
                .cloned()
                .map(AtomicConnectionKey::Block),
        )
    });
    keys
}

thread_local! {
    static CONNECTION_VARIABLES: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static CONNECTION_LOAD_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn collecting_connection_variables() -> bool {
    CONNECTION_VARIABLES.with(std::cell::Cell::get)
}

/// How far back along a state's derivation
/// [`collect_proposition_frame_variables`] looks for havoc ranges.
const HAVOC_RANGE_HOPS: usize = 64;

thread_local! {
    static COLLECTING_HAVOC_RANGES: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    // Observation origins can lead back to a state whose havoc bounds
    // contain this same read. Each root contributes its bounded range walk
    // once to the current planner collection, including cyclic origins.
    static FRAME_STATES: std::cell::RefCell<std::collections::HashSet<(u32, u32)>> = Default::default();
    /// Set while [`execution_variable_ceiling`] collects: an interned
    /// state then contributes only its greatest remembered variable below
    /// the execution ceiling, which is all a ceiling needs.
    static EXECUTION_CEILING_ONLY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// The greatest variable of the execution range
/// (`ExecutionBudget::KERNEL_VARIABLE_BASE` up to its ceiling) that
/// `proposition` mentions: what an execution must allocate above for a fresh
/// identity to name nothing the fact names. It collects as
/// [`collect_proposition_bitvector_variables`] does, with every state in
/// full and no collection mode of the caller's in force, except that a
/// state contributes only its greatest remembered variable.
pub(in crate::kernel) fn proposition_execution_variable_ceiling(
    proposition: &Proposition,
) -> Option<Variable> {
    execution_variable_ceiling(None, |variables| {
        collect_proposition_bitvector_variables(proposition, variables)
    })
    .0
}

/// The ceiling of `proposition`'s written syntax, stopping at each state,
/// and whether it met one: filing a fact reads syntax, never state
/// contents, so a fact that names a state has its whole ceiling taken
/// later, when an execution asks for it.
///
/// A composition fact names a whole resource context, and every step states
/// several; its ceiling is the held facts' combined ceiling, read from the
/// context's cached canonical fact set instead of walking every fact.
pub(in crate::kernel) fn proposition_syntax_execution_variable_ceiling(
    proposition: &Proposition,
) -> (Option<Variable>, bool) {
    if let Proposition::ResourceComposition(resources) = proposition {
        return resources.syntax_ceiling(resource_fact_syntax_execution_variable_ceiling);
    }
    execution_variable_ceiling(Some(false), |variables| {
        collect_proposition_bitvector_variables(proposition, variables)
    })
}

/// [`proposition_syntax_execution_variable_ceiling`] for one held resource
/// fact of a composition.
fn resource_fact_syntax_execution_variable_ceiling(
    fact: &ResourceFact,
) -> (Option<Variable>, bool) {
    execution_variable_ceiling(Some(false), |variables| {
        collect_resource_fact_bitvector_variables(fact, variables)
    })
}

/// [`proposition_syntax_execution_variable_ceiling`] for a condition fact.
#[cfg(test)]
pub(in crate::kernel) fn condition_syntax_execution_variable_ceiling(
    condition: &StoredConditionTerm,
) -> (Option<Variable>, bool) {
    execution_variable_ceiling(Some(false), |variables| {
        if let Some((_, operands)) = condition
            .root()
            .and_then(KernelTerm::cached_predicate_operands)
        {
            for operand in operands {
                collect_bitvector_variables(operand, variables);
            }
        } else {
            collect_boolean_bitvector_variables(condition.variable_collection_view(), variables);
        }
    })
}

/// Collects for a ceiling with every caller mode cleared; `deferral` is
/// `Some(false)` to stop at states, and the second result says whether
/// one was met.
pub(in crate::kernel) fn execution_variable_ceiling(
    deferral: Option<bool>,
    collect: impl FnOnce(&mut BTreeSet<Variable>),
) -> (Option<Variable>, bool) {
    struct Restore(bool, bool, bool, Option<bool>);
    impl Drop for Restore {
        fn drop(&mut self) {
            EXECUTION_CEILING_ONLY.with(|flag| flag.set(self.0));
            CONNECTION_VARIABLES.with(|flag| flag.set(self.1));
            COLLECTING_HAVOC_RANGES.with(|flag| flag.set(self.2));
            DEFER_CONDITION_STATES.with(|state| state.set(self.3));
        }
    }
    let _restore = Restore(
        EXECUTION_CEILING_ONLY.with(|flag| flag.replace(true)),
        CONNECTION_VARIABLES.with(|flag| flag.replace(false)),
        COLLECTING_HAVOC_RANGES.with(|flag| flag.replace(false)),
        DEFER_CONDITION_STATES.with(|state| state.replace(deferral)),
    );
    let mut variables = BTreeSet::new();
    collect(&mut variables);
    let ceiling = variables
        .range(
            Variable(crate::kernel::ExecutionBudget::KERNEL_VARIABLE_BASE)
                ..Variable(crate::kernel::ExecutionBudget::KERNEL_VARIABLE_CEILING),
        )
        .next_back()
        .copied();
    (
        ceiling,
        DEFER_CONDITION_STATES.with(|state| state.get() == Some(true)),
    )
}

fn local_binding_variable_bound(binding: &LocalBinding) -> Option<Variable> {
    let LocalBinding::Object { value, .. } = binding else {
        return None;
    };
    if matches!(
        value.written_machine_leaf(),
        Some(crate::kernel::WrittenMachineLeaf::Literal(..))
    ) {
        return None;
    }
    let word = value.machine();
    if word.is_some_and(|(_, view)| view.written_literal_bits().is_some()) {
        return None;
    }
    conservative_execution_variable_bound(|variables| {
        if let Some((_, view @ MachineOperandView::Shared(_))) = word {
            visit_machine_operand_carrier_leaves_selected(view, true, true, |leaf| {
                collect_operand_bitvector_variables(leaf, variables)
            });
        } else {
            collect_expression_value_bitvector_variables(value, variables);
        }
    })
}

thread_local! {
    static LOCAL_VARIABLE_BOUNDS: std::cell::RefCell<
        crate::persistent::PersistentMapMaxMemo<BindingName, LocalBinding, Variable>,
    > = std::cell::RefCell::new(crate::persistent::PersistentMapMaxMemo::new(local_binding_variable_bound));
    static RESOURCE_VARIABLE_BOUNDS: std::cell::RefCell<
        crate::persistent::PersistentMapMaxMemo<u64, ResourceFact, Variable>,
    > = std::cell::RefCell::new(crate::persistent::PersistentMapMaxMemo::new(resource_fact_variable_bound));
}

fn conservative_execution_variable_bound(
    collect: impl FnOnce(&mut BTreeSet<Variable>),
) -> Option<Variable> {
    struct Restore(Option<StateReservation>, bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            STATE_RESERVATION.with(|state| *state.borrow_mut() = self.0.take());
            LOAD_PRESENCE_ONLY.with(|flag| flag.set(self.1));
        }
    }
    // A persistent bound has to include what another collector already
    // reserved. It cannot inherit that collector's exclusions.
    let _restore = Restore(
        STATE_RESERVATION.with(|state| state.borrow_mut().take()),
        LOAD_PRESENCE_ONLY.with(|flag| flag.replace(false)),
    );
    let bound = execution_variable_ceiling(None, collect).0;
    if crate::instrumentation::checked_collection_exhausted() {
        // An interrupted collector cannot certify that later candidates are free.
        return Some(Variable(ExecutionBudget::KERNEL_VARIABLE_CEILING - 1));
    }
    bound
}

/// The highest execution identity reachable from the state. Persistent local,
/// memory and resource roots reuse the bounds of their unchanged subtrees.
pub(in crate::kernel) fn execution_state_variable_bound(
    state: &ExecutionState,
) -> Option<Variable> {
    let destination = state
        .aggregate_destination
        .as_ref()
        .and_then(|destination| {
            conservative_execution_variable_bound(|variables| {
                collect_pointer_bitvector_variables(&destination.pointer, variables);
            })
        });
    let locals =
        LOCAL_VARIABLE_BOUNDS.with(|bounds| bounds.borrow_mut().maximum(&state.locals.bindings));
    let memory = crate::kernel::primitives::interned_storage_of(state.memory())
        .unwrap_or_else(|| intern_memory_ref(state.memory()));
    let memory = memory_execution_variable_bound(&memory, WholeCount::Uncharged);
    let body_field_view = state.body_field_view.as_deref().and_then(|view| {
        conservative_execution_variable_bound(|variables| {
            collect_instance_bitvector_variables(view, variables);
        })
    });
    destination
        .max(body_field_view)
        .max(locals)
        .max(memory)
        .max(resource_context_variable_bound(&state.resources))
        .max(resource_context_variable_bound(&state.instance_field_scope))
}

fn resource_context_variable_bound(resources: &ResourceContext) -> Option<Variable> {
    RESOURCE_VARIABLE_BOUNDS.with(|bounds| bounds.borrow_mut().maximum(&resources.storage.facts))
}

fn resource_fact_variable_bound(fact: &ResourceFact) -> Option<Variable> {
    conservative_execution_variable_bound(|variables| {
        collect_resource_fact_bitvector_variables(fact, variables);
    })
}

pub(in crate::kernel) fn collect_execution_state_reservations(
    state: &ExecutionState,
    next_candidate: u64,
    reserved_through: Option<Variable>,
    variables: &mut BTreeSet<Variable>,
) {
    // Continuing executions normally allocate above every live identity. A
    // supplied state can have sparse identities above the counter, so preserve
    // exact membership when the bound cannot rule out a collision.
    let bound = execution_state_variable_bound(state);
    if !bound.is_some_and(|bound| bound.0 >= next_candidate && Some(bound) > reserved_through) {
        return;
    }
    crate::instrumentation::record_deterministic_work(
        state.locals.bindings.len()
            + memory_entry_count(state.memory())
            + state.resources.fact_count()
            + state.instance_field_scope.fact_count()
            + usize::from(state.body_field_view.is_some()),
    );
    collect_execution_state_bitvector_variables(state, variables);
}

/// The bitvector variables of `proposition`, with those of the ranges the
/// calls and loops recently behind each state it loads from wrote.
///
/// Like [`collect_proposition_connection_variables`], this is for a planner
/// choosing which facts a derivation may need.
pub(crate) fn collect_proposition_frame_variables(
    proposition: &Proposition,
    variables: &mut BTreeSet<Variable>,
) {
    struct Scope(bool, std::collections::HashSet<(u32, u32)>);
    impl Drop for Scope {
        fn drop(&mut self) {
            COLLECTING_HAVOC_RANGES.with(|flag| flag.set(self.0));
            FRAME_STATES.with(|seen| *seen.borrow_mut() = std::mem::take(&mut self.1));
        }
    }
    let _scope = Scope(
        COLLECTING_HAVOC_RANGES.with(|flag| flag.replace(true)),
        FRAME_STATES.with(|seen| std::mem::take(&mut *seen.borrow_mut())),
    );
    collect_proposition_connection_variables(proposition, variables);
}

/// Every variable through which `proposition` can be related to another
/// fact: its bitvector variables, and also the algebraic-value and
/// pointer-offset variables the bitvector collectors deliberately leave out.
///
/// This is for a planner choosing which facts a derivation may need. It is
/// not a free-variable set for freshness or substitution.
pub(crate) fn collect_proposition_connection_variables(
    proposition: &Proposition,
    variables: &mut BTreeSet<Variable>,
) {
    struct Scope(bool);
    impl Drop for Scope {
        fn drop(&mut self) {
            CONNECTION_VARIABLES.with(|flag| flag.set(self.0));
        }
    }
    let _scope = Scope(CONNECTION_VARIABLES.with(|flag| flag.replace(true)));
    collect_proposition_bitvector_variables(proposition, variables);
}

pub(in crate::kernel) fn bitvector_same_base_nonzero_const_offset(
    left: &OldMachineTerm,
    right: &OldMachineTerm,
) -> bool {
    if let Some((left_base, left_addend)) = left.add_const_parts() {
        if &left_base == right {
            return left_addend != 0;
        }
        if let Some((right_base, right_addend)) = right.add_const_parts() {
            return left_base == right_base && left_addend != right_addend;
        }
    }

    if let Some((right_base, right_addend)) = right.add_const_parts() {
        return &right_base == left && right_addend != 0;
    }

    false
}

pub(crate) fn collect_proposition_bitvector_variables(
    proposition: &Proposition,
    variables: &mut BTreeSet<Variable>,
) {
    let mut depth = 0;
    let mut current = proposition;
    while let Proposition::Implies(_, body) = current {
        depth += 1;
        current = body;
    }
    if depth > 128 {
        let mut pending = vec![proposition];
        while let Some(proposition) = pending.pop() {
            match proposition {
                Proposition::And(left, right)
                | Proposition::Or(left, right)
                | Proposition::Implies(left, right) => {
                    pending.push(right);
                    pending.push(left);
                }
                Proposition::Not(body)
                | Proposition::ForAll { body, .. }
                | Proposition::Exists { body, .. } => pending.push(body),
                proposition => collect_proposition_bitvector_variables_one(proposition, variables),
            }
        }
        return;
    }
    collect_proposition_bitvector_variables_one(proposition, variables);
}

fn collect_proposition_bitvector_variables_one(
    proposition: &Proposition,
    variables: &mut BTreeSet<Variable>,
) {
    match proposition {
        Proposition::VolatileAccess(event) => {
            collect_pointer_bitvector_variables(&event.pointer, variables);
            collect_expression_value_bitvector_variables(event.value.value(), variables);
        }
        Proposition::Equal(left, right) => {
            collect_term_bitvector_variables(left, variables);
            collect_term_bitvector_variables(right, variables);
        }
        Proposition::SequenceMembership { element, sequence } => {
            collect_expression_value_bitvector_variables(element.value(), variables);
            collect_sequence_bitvector_variables(sequence, variables);
        }
        Proposition::ConditionIs(condition, _) => {
            collect_stored_condition_bitvector_variables(condition, variables);
        }
        Proposition::Predicate { arguments, .. } => {
            for argument in arguments {
                collect_term_bitvector_variables(argument, variables);
            }
        }
        Proposition::ProgramExpressionEvaluates {
            state,
            expression,
            outcome,
        } => {
            collect_execution_state_bitvector_variables(state, variables);
            collect_program_expression_bitvector_variables(expression, variables);
            collect_program_expression_outcome_bitvector_variables(outcome, variables);
        }
        Proposition::ProgramConditionEvaluates {
            state, condition, ..
        } => {
            collect_execution_state_bitvector_variables(state, variables);
            collect_program_expression_bitvector_variables(condition, variables);
        }
        Proposition::ProgramStatementVerifies {
            state,
            statement,
            outcome,
        } => {
            collect_execution_state_bitvector_variables(state, variables);
            collect_execution_statement_bitvector_variables(statement, variables);
            collect_execution_statement_outcome_bitvector_variables(outcome, variables);
        }
        Proposition::ProgramFunctionVerifies {
            state,
            arguments,
            function,
            outcome,
        } => {
            collect_execution_state_bitvector_variables(state, variables);
            for argument in arguments {
                collect_program_expression_bitvector_variables(argument, variables);
            }
            collect_program_function_bitvector_variables(function, variables);
            collect_program_function_outcome_bitvector_variables(outcome, variables);
        }
        Proposition::ProgramFunctionPartiallySatisfiesSpecification {
            function,
            specification,
        } => {
            collect_program_function_bitvector_variables(function, variables);
            collect_program_function_specification_bitvector_variables(specification, variables);
        }
        Proposition::MemoryLoads {
            memory,
            pointer,
            outcome,
            ..
        } => {
            collect_memory_bitvector_variables(memory, variables);
            collect_pointer_bitvector_variables(pointer, variables);
            collect_program_expression_outcome_bitvector_variables(outcome, variables);
        }
        Proposition::MemoryReadDefined {
            memory, pointer, ..
        }
        | Proposition::MemoryCanStore {
            memory, pointer, ..
        } => {
            collect_memory_bitvector_variables(memory, variables);
            collect_pointer_bitvector_variables(pointer, variables);
        }
        Proposition::MemoryLoadable {
            memory,
            base,
            bytes,
            ..
        } => {
            collect_memory_bitvector_variables(memory, variables);
            collect_pointer_bitvector_variables(base, variables);
            collect_expression_value_bitvector_variables(bytes.value(), variables);
        }
        Proposition::ResourceSeparate { left, right } => {
            collect_resource_bitvector_variables(left, variables);
            collect_resource_bitvector_variables(right, variables);
        }
        Proposition::ResourceComposition(resources) => {
            collect_resource_context_bitvector_variables(resources, variables);
        }
        Proposition::ResourceViewable {
            memory, resource, ..
        } => {
            collect_memory_bitvector_variables(memory, variables);
            collect_resource_bitvector_variables(resource, variables);
        }
        Proposition::ResourceContains { parent, child } => {
            collect_resource_bitvector_variables(parent, variables);
            collect_resource_bitvector_variables(child, variables);
        }
        Proposition::And(left, right)
        | Proposition::Or(left, right)
        | Proposition::Implies(left, right) => {
            collect_proposition_bitvector_variables(left, variables);
            collect_proposition_bitvector_variables(right, variables);
        }
        Proposition::Not(body) => collect_proposition_bitvector_variables(body, variables),
        Proposition::ForAll { var, body, .. } | Proposition::Exists { var, body, .. } => {
            collect_proposition_bitvector_variables(body, variables);
            variables.remove(var);
        }
    }
}

/// Plain arithmetic can reuse its syntax index across queries. Control terms,
/// conversions, and reads need the current query's guard, binder and state rules.
fn collect_machine_term_variables(
    operand: MachineOperandView<'_>,
    ceiling_only: bool,
    variables: &mut BTreeSet<Variable>,
) {
    if let Some(leaf) = operand.written_leaf() {
        if let crate::kernel::WrittenMachineLeaf::Variable(variable) = leaf {
            collect_machine_variable(&variable, variables);
        }
        return;
    }
    let root = match operand {
        MachineOperandView::Old(word) => {
            return collect_written_bitvector_variables(word, variables);
        }
        MachineOperandView::Shared(root) => root,
    };
    if !root.is_shared_machine_operand()
        || root.has_machine_conversions()
        || root.has_machine_reads()
    {
        variables.extend(
            retained_folds::common_variables(
                root,
                retained_folds::FoldVariableRead::ExpressionFree,
                &mut Default::default(),
            )
            .iter()
            .copied(),
        );
        return;
    }
    visit_machine_operand_carrier_leaves_selected(operand, true, ceiling_only, |leaf| {
        collect_operand_bitvector_variables(leaf, variables)
    });
}

/// Arithmetic nodes introduce no binders. Walk their shared operands once
/// and accumulate leaves in the caller's set, including registered loads.
fn collect_comparison_variables(
    operands: [MachineOperandView<'_>; 2],
    variables: &mut BTreeSet<Variable>,
) {
    let [left, right] = operands;
    let mut pending = vec![right, left];
    let mut seen = std::collections::HashSet::new();
    while let Some(operand) = pending.pop() {
        let root = match operand {
            MachineOperandView::Shared(root) => root,
            MachineOperandView::Old(word) => {
                collect_bitvector_variables(word, variables);
                continue;
            }
        };
        if root.plain_word_depth().is_some()
            && matches!(
                root.node(),
                KernelTermNode::MachineBinary { .. } | KernelTermNode::MachineUnary { .. }
            )
        {
            let names = root.cached_machine_syntax_variables().or_else(|| {
                crate::kernel::shared_machine_syntax_variables(root, || {
                    !checked_collection_checkpoint()
                })
            });
            let Some(names) = names else { return };
            variables.extend(names.iter().copied());
            continue;
        }
        match root.node() {
            KernelTermNode::Variable(var) => collect_machine_variable(var, variables),
            KernelTermNode::MachineLiteral(_) => {}
            KernelTermNode::MachineBinary { arguments, .. } => {
                if seen.insert(root.id()) {
                    if checked_collection_checkpoint() {
                        return;
                    }
                    pending.extend(arguments.iter().rev().map(MachineOperandView::Shared));
                }
            }
            KernelTermNode::MachineUnary { operand, .. }
            | KernelTermNode::MachineCast { operand, .. } => {
                if seen.insert(root.id()) {
                    if checked_collection_checkpoint() {
                        return;
                    }
                    pending.push(MachineOperandView::Shared(operand));
                }
            }
            KernelTermNode::MemoryLoad {
                point,
                address,
                kind,
                ..
            } => {
                if seen.insert(root.id()) {
                    collect_machine_read_variables(
                        point,
                        address.written().expect("retained read address"),
                        *kind,
                        variables,
                    );
                }
            }
            KernelTermNode::Call { .. } => {
                if collecting_connection_variables() && seen.insert(root.id()) {
                    let leaf = conversion_leaf(root).expect("machine call operand");
                    collect_application_connection_variables(
                        leaf.arguments().expect("machine call operand"),
                        variables,
                    );
                }
            }
            _ if seen.insert(root.id()) => {
                if let Some(word) = root
                    .retained_machine_input()
                    .or_else(|| root.written_machine_input())
                {
                    collect_bitvector_variables(word, variables);
                } else {
                    collect_machine_term_variables(operand, false, variables);
                }
            }
            _ => {}
        }
    }
}

pub(in crate::kernel) fn collect_term_bitvector_variables(
    term: &Term,
    variables: &mut BTreeSet<Variable>,
) {
    match term {
        Term::Condition(condition) => {
            collect_stored_condition_bitvector_variables(condition, variables)
        }
        Term::Bitvector32(bits) => {
            collect_machine_term_variables(bits.operand_view(), false, variables)
        }
        Term::Integer(integer) => {
            if !integer.root().is_some_and(|root| {
                retained_folds::collect_integer_scope_variables(
                    root,
                    retained_folds::FoldVariableRead::ExpressionFree,
                    variables,
                )
            }) {
                collect_integer_variables(integer.old_form(), variables);
            }
        }
        Term::PointerOffset(offset) => {
            let root = offset.root();
            root.visit_root_in_order(false, |node| match node {
                crate::kernel::KernelAddressOffset::Variable(variable)
                    if collecting_connection_variables()
                        || COORDINATE_VARIABLES.with(std::cell::Cell::get) =>
                {
                    variables.insert(*variable);
                }
                node => {
                    if let Some(index) = node.index() {
                        visit_machine_operand_carrier_leaves(
                            MachineOperandView::Shared(index),
                            |leaf| {
                                collect_operand_bitvector_variables(leaf, variables);
                            },
                        );
                    }
                }
            });
        }
        Term::ProgramValue(value) => {
            collect_expression_value_bitvector_variables(value.value(), variables)
        }
        Term::Sequence(sequence) => collect_sequence_bitvector_variables(sequence, variables),
        Term::Algebraic(term) => {
            collect_algebraic_term_bitvector_variables(term.old_form(), variables)
        }
        // A point names a place, not a term: it contributes no variables
        // beyond its mark to a freshness ceiling.
        Term::ArrayReadPoint(point) => collect_read_point(&point.seen_memory(), variables),
        Term::ExecutionState(state) => {
            collect_execution_state_bitvector_variables(state, variables)
        }
    }
}

/// A condition inside an algebraic conditional, carried as the scalar
/// conditional `if condition { 1 } else { 0 }`: a walker reaches its terms as
/// it reaches any scalar conditional's.
fn condition_carrier(condition: &StoredConditionTerm) -> AlgebraicValue {
    AlgebraicValue::Program(crate::kernel::int32(OldMachineTerm::If {
        condition: condition.clone(),
        then_term: Box::new(OldMachineTerm::constant(1)),
        else_term: Box::new(OldMachineTerm::constant(0)),
    }))
}

/// Pass the selected algebraic read to the existing native leaf collectors.
fn algebraic_read_word(
    point: &crate::kernel::ProgramPoint,
    pointer: &crate::kernel::Address,
    algebraic_type: &crate::kernel::AlgebraicType,
) -> OldMachineTerm {
    AlgebraicTermNode::written_memory_read(point, pointer, algebraic_type).into_word()
}

fn collect_algebraic_term_bitvector_variables(
    term: &AlgebraicTerm,
    variables: &mut BTreeSet<Variable>,
) {
    match &term.node {
        AlgebraicTermNode::Variable(variable) => {
            if collecting_connection_variables() {
                variables.insert(*variable);
            }
        }
        AlgebraicTermNode::Constructor { fields, .. } => {
            for field in fields {
                collect_algebraic_value_bitvector_variables(field, variables);
            }
        }
        AlgebraicTermNode::MemoryLoad {
            point: memory,
            pointer,
        } => {
            let read =
                AlgebraicTermNode::written_memory_read(memory, pointer, &term.algebraic_type);
            let (point, pointer, kind) = read.written_read_parts();
            collect_machine_read_variables(point, pointer, kind, variables);
        }
        AlgebraicTermNode::If {
            condition,
            then_term,
            else_term,
        } => {
            collect_algebraic_value_bitvector_variables(&condition_carrier(condition), variables);
            collect_algebraic_term_bitvector_variables(then_term, variables);
            collect_algebraic_term_bitvector_variables(else_term, variables);
        }
        AlgebraicTermNode::Match { scrutinee, arms } => {
            collect_algebraic_term_bitvector_variables(scrutinee, variables);
            for arm in arms {
                for binding in &arm.bindings {
                    collect_algebraic_value_bitvector_variables(binding, variables);
                }
                collect_algebraic_term_bitvector_variables(&arm.body, variables);
            }
        }
        AlgebraicTermNode::PureFunctionApplication { arguments, .. } => {
            for argument in arguments {
                match argument {
                    PureFunctionArgument::SharedMachine(value) => {
                        collect_machine_bitvector_variables(value, variables)
                    }
                    PureFunctionArgument::Value(value) => {
                        collect_program_value_bitvector_variables(value, variables)
                    }
                    PureFunctionArgument::Algebraic(value) => {
                        collect_algebraic_term_bitvector_variables(value, variables)
                    }
                    PureFunctionArgument::Integer(value) => {
                        collect_shared_integer_term_variables(value, variables)
                    }
                    PureFunctionArgument::ArrayRef {
                        point: memory,
                        pointer,
                        ..
                    } => {
                        // The array's point names where it is read; it is
                        // no term, so it contributes only its mark to a
                        // freshness ceiling.
                        if let Some(point) = memory {
                            collect_read_point(&point.seen_memory(), variables);
                        }
                        collect_program_value_bitvector_variables(pointer, variables);
                    }
                }
            }
        }
    }
}

fn collect_algebraic_value_bitvector_variables<'a>(
    value: impl Into<ResourceFieldValue<'a>>,
    variables: &mut BTreeSet<Variable>,
) {
    match value.into() {
        ResourceFieldValue::Program(value) => {
            collect_program_value_bitvector_variables(value, variables)
        }
        ResourceFieldValue::Integer(value) => collect_integer_variables(value, variables),
        ResourceFieldValue::Algebraic(value) => {
            collect_algebraic_term_bitvector_variables(value, variables)
        }
    }
}

fn collect_sequence_bitvector_variables(
    sequence: &SequenceTerm,
    variables: &mut BTreeSet<Variable>,
) {
    match sequence.node.as_ref() {
        SequenceTermNode::Literal(values) => {
            for index in 0..values.len() {
                if let Some(value) = values.retained_value_ref(index) {
                    collect_expression_value_bitvector_variables(value, variables);
                } else {
                    collect_program_value_bitvector_variables(
                        values.get(index).unwrap(),
                        variables,
                    );
                }
            }
        }
        SequenceTermNode::Concat(left, right) => {
            collect_sequence_bitvector_variables(left, variables);
            collect_sequence_bitvector_variables(right, variables);
        }
    }
}

pub(in crate::kernel) fn collect_program_expression_bitvector_variables(
    expression: &ProgramExpression,
    variables: &mut BTreeSet<Variable>,
) {
    match expression {
        ProgramExpression::Value(value) => {
            collect_expression_value_bitvector_variables(value.value(), variables)
        }
        ProgramExpression::Variable(_)
        | ProgramExpression::StringLiteral(_)
        | ProgramExpression::FunctionAddress(_)
        | ProgramExpression::StepResult { .. } => {}
        ProgramExpression::Cast { expression, .. } => {
            collect_program_expression_bitvector_variables(expression, variables)
        }
        ProgramExpression::EnumConstruct { fields, .. } => {
            for field in fields {
                collect_program_expression_bitvector_variables(field, variables);
            }
        }
        ProgramExpression::Ternary {
            condition,
            then_branch,
            else_branch,
        } => {
            collect_program_expression_bitvector_variables(condition, variables);
            collect_program_expression_bitvector_variables(then_branch, variables);
            collect_program_expression_bitvector_variables(else_branch, variables);
        }
        ProgramExpression::Negate(expression)
        | ProgramExpression::FloatNegate(expression)
        | ProgramExpression::FloatClassification { expression, .. }
        | ProgramExpression::EnumField {
            value: expression, ..
        }
        | ProgramExpression::EnumIs {
            value: expression, ..
        }
        | ProgramExpression::SliceLength(expression)
        | ProgramExpression::SliceData(expression) => {
            collect_program_expression_bitvector_variables(expression, variables)
        }
        ProgramExpression::AddressOf(body)
        | ProgramExpression::CheckedObjectAddress(body)
        | ProgramExpression::Not(body)
        | ProgramExpression::Load(body) => {
            collect_program_expression_bitvector_variables(body, variables);
        }
        ProgramExpression::PointerOffsetBytes { pointer, .. }
        | ProgramExpression::Subobject { pointer, .. } => {
            collect_program_expression_bitvector_variables(pointer, variables);
        }
        ProgramExpression::TypedLoad { pointer, .. } => {
            collect_program_expression_bitvector_variables(pointer, variables);
        }
        crate::kernel::binary_c_expression!(left, right)
        | ProgramExpression::SliceFromRawParts {
            data: left,
            count: right,
        } => {
            collect_program_expression_bitvector_variables(left, variables);
            collect_program_expression_bitvector_variables(right, variables);
        }
        ProgramExpression::BitwiseNot(expression) => {
            collect_program_expression_bitvector_variables(expression, variables);
        }
    }
}

pub(in crate::kernel) fn collect_execution_statement_bitvector_variables(
    statement: &ProgramStatement,
    variables: &mut BTreeSet<Variable>,
) {
    match statement {
        ProgramStatement::ThrowOpaque(_)
        | ProgramStatement::BuiltinConstantP { .. }
        | ProgramStatement::Skip
        | ProgramStatement::EndAutomaticLifetimes { .. }
        | ProgramStatement::Break
        | ProgramStatement::Continue
        | ProgramStatement::Goto { .. }
        | ProgramStatement::DeclareAggregate { .. } => {}

        ProgramStatement::Declare {
            initializer,
            zero_fill,
            ..
        } => {
            for expression in initializer
                .iter()
                .chain(zero_fill.iter().flat_map(ZeroFill::expressions))
            {
                collect_program_expression_bitvector_variables(expression, variables);
            }
        }
        ProgramStatement::Assign { expression, .. }
        | ProgramStatement::Return(expression)
        | ProgramStatement::Throw(expression)
        | ProgramStatement::Assert {
            condition: expression,
            ..
        }
        | ProgramStatement::LoopTest {
            condition: expression,
            ..
        }
        | ProgramStatement::StepValue { expression, .. } => {
            collect_program_expression_bitvector_variables(expression, variables);
        }
        ProgramStatement::CreateClosure {
            captures: arguments,
            ..
        }
        | ProgramStatement::CallConstruct { arguments, .. } => {
            for argument in arguments {
                collect_program_expression_bitvector_variables(argument, variables);
            }
        }
        ProgramStatement::Call { arguments, .. }
        | ProgramStatement::CallResult { arguments, .. } => {
            for argument in arguments {
                collect_program_expression_bitvector_variables(argument, variables);
            }
        }
        ProgramStatement::HeapAllocate { bytes, .. } => {
            collect_program_expression_bitvector_variables(bytes, variables);
        }
        ProgramStatement::HeapFree { pointer } => {
            collect_program_expression_bitvector_variables(pointer, variables);
        }
        ProgramStatement::Seq(statements) => {
            for statement in statements.iter() {
                collect_execution_statement_bitvector_variables(statement, variables);
            }
        }
        ProgramStatement::TryCatchInt32 {
            try_body, handler, ..
        }
        | ProgramStatement::UnwindCleanup {
            body: try_body,
            cleanup: handler,
        } => {
            collect_execution_statement_bitvector_variables(try_body, variables);
            collect_execution_statement_bitvector_variables(handler, variables);
        }
        ProgramStatement::Store { pointer, value } => {
            collect_program_expression_bitvector_variables(pointer, variables);
            collect_program_expression_bitvector_variables(value, variables);
        }
        ProgramStatement::TypedStore { pointer, value, .. } => {
            collect_program_expression_bitvector_variables(pointer, variables);
            collect_program_expression_bitvector_variables(value, variables);
        }
        ProgramStatement::CopyAggregate { target, source, .. }
        | ProgramStatement::InitializeScalarArray { target, source, .. } => {
            collect_program_expression_bitvector_variables(target, variables);
            collect_program_expression_bitvector_variables(source, variables);
        }
        ProgramStatement::Update {
            target, operand, ..
        } => {
            collect_program_expression_bitvector_variables(target, variables);
            collect_program_expression_bitvector_variables(operand, variables);
        }
        ProgramStatement::If {
            condition,
            then_branch,
            else_branch,
        } => {
            collect_program_expression_bitvector_variables(condition, variables);
            collect_execution_statement_bitvector_variables(then_branch, variables);
            collect_execution_statement_bitvector_variables(else_branch, variables);
        }
        ProgramStatement::Loop {
            test: loop_test,
            update,
            invariant,
            invariant_checks,
            effect_checks,
            ranking_measures,
            body,
            ..
        } => {
            let condition = loop_test.source_condition();
            let test = loop_test.source_region();
            if let Some(condition) = condition {
                collect_program_expression_bitvector_variables(condition, variables);
            }
            for proposition in invariant {
                collect_proposition_bitvector_variables(proposition, variables);
            }
            for check in invariant_checks {
                collect_spec_proposition_bitvector_variables(check.proposition(), variables);
            }
            for check in effect_checks {
                collect_loop_effect_bitvector_variables(check.effect(), variables);
            }
            // A `decreases` component is read at the loop head like an
            // invariant is, and substitution rewrites it like one, so the
            // variables it already names are reserved like an invariant
            // check's. Skipping them would let a fresh execution variable be
            // handed out with a name the measure already uses.
            for measure in ranking_measures {
                collect_ranking_component_variables(measure, variables);
            }
            collect_execution_statement_bitvector_variables(body, variables);
            if let Some(test) = test {
                collect_execution_statement_bitvector_variables(&test.statement, variables);
            }
            if let Some(update) = update {
                collect_execution_statement_bitvector_variables(update, variables);
            }
        }
        ProgramStatement::Switch { expression, cases } => {
            collect_program_expression_bitvector_variables(expression, variables);
            for case in cases {
                collect_execution_statement_bitvector_variables(&case.body, variables);
            }
        }
    }
}

/// The variables one declared `decreases` component already names.
///
/// A component is read at the states the kernel picks and substitution
/// rewrites it, so its variables are reserved wherever it travels: on a loop
/// head, and on the recursion anchor of the function that declared it.
pub(in crate::kernel) fn collect_ranking_component_variables(
    component: &RankingComponent,
    variables: &mut BTreeSet<Variable>,
) {
    match component {
        RankingComponent::ProgramExpression(expression) => {
            collect_program_expression_bitvector_variables(expression, variables);
        }
        RankingComponent::Pure { expression, .. } => {
            collect_spec_expression_bitvector_variables(expression, variables);
        }
        RankingComponent::PureInteger { expression, .. } => {
            collect_spec_integer_variables(expression, variables);
        }
    }
}

/// Collects the free variables of a specification subtree, for premise
/// indexing.
///
/// A quantifier's variable is removed once its body is collected; fold and
/// match binders are kept. Arguments of every application result type are
/// visited, including mathematical Integer arguments. A specification memory is an execution
/// state: its blocks and cells are opaque to lexical variable collection,
/// and only the explicit pointer and expression payloads beside it are
/// visited.
fn collect_spec_bitvector_variables(root: SpecNode<'_>, variables: &mut BTreeSet<Variable>) {
    walk_spec::<()>(root, WalkBudget::Unmetered, |node| {
        use SpecNode as N;
        match node {
            N::Resource(SpecResource::Value(resource)) => {
                collect_resource_bitvector_variables(resource, variables)
            }
            N::Expression(SpecExpression::Value(value)) => {
                collect_expression_value_bitvector_variables(value.value(), variables);
            }
            N::Expression(SpecExpression::ProgramExpression(expression)) => {
                collect_program_expression_bitvector_variables(expression, variables);
            }
            N::Integer(SpecIntegerExpression::Term(term)) => {
                collect_shared_integer_term_variables(term, variables);
            }
            N::Proposition(proposition) => {
                if let Some((variable, body)) = proposition.quantifier() {
                    collect_spec_bitvector_variables(N::Proposition(body), variables);
                    variables.remove(&variable);
                    return Visit::Skip;
                }
            }
            _ => {}
        }
        Visit::Descend
    });
}

pub(in crate::kernel) fn collect_spec_expression_bitvector_variables(
    expression: &SpecExpression,
    variables: &mut BTreeSet<Variable>,
) {
    collect_spec_bitvector_variables(SpecNode::Expression(expression), variables);
}

pub(in crate::kernel) fn collect_spec_proposition_bitvector_variables(
    proposition: &SpecProposition,
    variables: &mut BTreeSet<Variable>,
) {
    collect_spec_bitvector_variables(SpecNode::Proposition(proposition), variables);
}

pub(crate) fn collect_spec_integer_variables(
    expression: &SpecIntegerExpression,
    variables: &mut BTreeSet<Variable>,
) {
    collect_spec_bitvector_variables(SpecNode::Integer(expression), variables);
}

/// Collect every variable identity reachable from a specification-side
/// Integer expression, including identities introduced by Integer and C
/// range-fold binders.
///
/// [`collect_spec_integer_variables`] is intentionally a free-variable
/// collector: premise indexing must not connect a fact outside a binder to a
/// variable that is local to that binder.  Fresh lowering has the opposite
/// requirement.  A newly allocated binder must be fresh from all identities
/// already present in a captured value, including bound identities and
/// mathematical Integers nested in machine payloads.  Keep that distinction
/// here, next to the term-level collectors, rather than duplicating a partial
/// specification walk in the surface elaborator.
pub(crate) fn collect_spec_integer_bound_variables(
    expression: &SpecIntegerExpression,
    variables: &mut BTreeSet<Variable>,
) {
    collect_spec_integer_variables(expression, variables);
    let mut integer_seen = SeenTerms::default();
    collect_spec_bound_identities(SpecNode::Integer(expression), variables, &mut integer_seen);
}

fn collect_integer_bound_identities(
    term: &IntegerTerm,
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    match term {
        IntegerTerm::Constant(_) => {}
        IntegerTerm::Variable(variable) => {
            variables.insert(*variable);
        }
        IntegerTerm::Machine(value) => {
            collect_bitvector_integer_variables(value.operand_view_preserving_casts(), variables);
        }
        IntegerTerm::PureFunctionApplication(application) => {
            for argument in application.arguments() {
                collect_pure_argument_bound_identities(argument, variables, integer_seen);
            }
        }
        IntegerTerm::Negate(value) => {
            collect_shared_integer_bound_identities(value, variables, integer_seen);
        }
        crate::kernel::binary_integer_term!(left, right) => {
            collect_shared_integer_bound_identities(left, variables, integer_seen);
            collect_shared_integer_bound_identities(right, variables, integer_seen);
        }
        IntegerTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            retained_folds::collect_boolean_variables(
                condition.variable_collection_view(),
                retained_folds::FoldVariableRead::IntegerFree,
                variables,
            );
            collect_shared_integer_bound_identities(then_term, variables, integer_seen);
            collect_shared_integer_bound_identities(else_term, variables, integer_seen);
        }
        IntegerTerm::AlgebraicMatch { scrutinee, arms } => {
            collect_algebraic_term_bound_identities(scrutinee, variables, integer_seen);
            for arm in arms {
                for binding in &arm.bindings {
                    collect_algebraic_value_bound_identities(binding, variables, integer_seen);
                }
                collect_shared_integer_bound_identities(&arm.body, variables, integer_seen);
            }
        }
        IntegerTerm::RangeFold {
            index,
            initial,
            accumulator,
            item,
            body,
        } => {
            variables.insert(*accumulator);
            variables.insert(*item);
            match index {
                IntegerRangeFoldIndex::Int32 { start, end }
                | IntegerRangeFoldIndex::UInt64 { start, end } => {
                    collect_bitvector_integer_variables(
                        start.machine_operand().operand_view(),
                        variables,
                    );
                    collect_bitvector_integer_variables(
                        end.machine_operand().operand_view(),
                        variables,
                    );
                }
                IntegerRangeFoldIndex::Integer { start, end } => {
                    collect_shared_integer_bound_identities(start, variables, integer_seen);
                    collect_shared_integer_bound_identities(end, variables, integer_seen);
                }
            }
            collect_shared_integer_bound_identities(initial, variables, integer_seen);
            collect_shared_integer_bound_identities(body, variables, integer_seen);
        }
    }
}

fn collect_shared_integer_bound_identities(
    term: &SharedIntegerTerm,
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    if integer_seen.insert(term.id()) {
        collect_integer_bound_identities(term.as_ref(), variables, integer_seen);
    }
}

fn collect_pure_argument_bound_identities(
    argument: &PureFunctionArgument,
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    match argument {
        PureFunctionArgument::SharedMachine(value) => {
            collect_bitvector_integer_variables(value.operand_view_preserving_casts(), variables);
        }
        PureFunctionArgument::Value(value) => {
            collect_program_value_bound_identities(value, variables, integer_seen);
        }
        PureFunctionArgument::Integer(value) => {
            collect_shared_integer_bound_identities(value, variables, integer_seen);
        }
        PureFunctionArgument::Algebraic(value) => {
            collect_algebraic_term_bound_identities(value, variables, integer_seen);
        }
        PureFunctionArgument::ArrayRef { pointer, .. } => {
            collect_program_value_bound_identities(pointer, variables, integer_seen);
        }
    }
}

fn collect_algebraic_term_bound_identities(
    term: &AlgebraicTerm,
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    match &term.node {
        AlgebraicTermNode::Variable(variable) => {
            variables.insert(*variable);
        }
        AlgebraicTermNode::Constructor { fields, .. } => {
            for field in fields {
                collect_algebraic_value_bound_identities(field, variables, integer_seen);
            }
        }
        AlgebraicTermNode::MemoryLoad {
            point: memory,
            pointer,
        } => {
            collect_bitvector_integer_variables(
                &algebraic_read_word(memory, pointer, &term.algebraic_type),
                variables,
            );
        }
        AlgebraicTermNode::If {
            condition,
            then_term,
            else_term,
        } => {
            collect_algebraic_value_bound_identities(
                &condition_carrier(condition),
                variables,
                integer_seen,
            );
            collect_algebraic_term_bound_identities(then_term, variables, integer_seen);
            collect_algebraic_term_bound_identities(else_term, variables, integer_seen);
        }
        AlgebraicTermNode::Match { scrutinee, arms } => {
            collect_algebraic_term_bound_identities(scrutinee, variables, integer_seen);
            for arm in arms {
                for binding in &arm.bindings {
                    collect_algebraic_value_bound_identities(binding, variables, integer_seen);
                }
                collect_algebraic_term_bound_identities(&arm.body, variables, integer_seen);
            }
        }
        AlgebraicTermNode::PureFunctionApplication { arguments, .. } => {
            for argument in arguments {
                collect_pure_argument_bound_identities(argument, variables, integer_seen);
            }
        }
    }
}

fn collect_algebraic_value_bound_identities(
    value: &AlgebraicValue,
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    match value {
        AlgebraicValue::Program(value) => {
            collect_program_value_bound_identities(value, variables, integer_seen);
        }
        AlgebraicValue::Integer(value) => {
            collect_integer_bound_identities(value, variables, integer_seen);
        }
        AlgebraicValue::Algebraic(value) => {
            collect_algebraic_term_bound_identities(value, variables, integer_seen);
        }
    }
}

fn collect_program_value_bound_identities(
    value: &ProgramValue,
    variables: &mut BTreeSet<Variable>,
    _integer_seen: &mut SeenTerms,
) {
    match value {
        ProgramValue::PointerInteger(record) => {
            collect_program_value_bound_identities(&record.numeric, variables, _integer_seen);
            collect_program_value_bound_identities(
                &ProgramValue::Pointer(*record.pointer.clone()),
                variables,
                _integer_seen,
            );
        }
        ProgramValue::Parameter(term) => {
            collect_algebraic_term_bound_identities(term, variables, _integer_seen)
        }
        ProgramValue::Void => {}
        ProgramValue::Pointer(pointer) => {
            for address in pointer.pointers() {
                if let AddressBase::PureFunctionApplication(application) = &address.base
                    && _integer_seen.pointers.insert(application.id())
                {
                    for argument in application.arguments() {
                        collect_pure_argument_bound_identities(argument, variables, _integer_seen);
                    }
                }
            }
            for count in pointer.metadata_operands() {
                collect_bitvector_integer_variables(count, variables);
            }
        }
        value @ (ProgramValue::Int8(_)
        | ProgramValue::UInt8(_)
        | ProgramValue::Int16(_)
        | ProgramValue::UInt16(_)
        | ProgramValue::Int32(_)
        | ProgramValue::UInt32(_)
        | ProgramValue::Int64(_)
        | ProgramValue::UInt64(_)
        | ProgramValue::Int128(_)
        | ProgramValue::UInt128(_)) => {
            let (_, operand) = value
                .written_integer_operand()
                .expect("retained integer operand");
            collect_bitvector_integer_variables(operand, variables);
        }
        ProgramValue::Bool(bits) => {
            collect_bitvector_integer_variables(bits.operand_view(), variables);
        }
        ProgramValue::Float32(bits) => {
            collect_float_variables(
                bits.root(),
                retained_folds::FoldVariableRead::IntegerFree,
                variables,
            );
        }
        ProgramValue::Float64(bits) => {
            collect_float_variables(
                bits.root(),
                retained_folds::FoldVariableRead::IntegerFree,
                variables,
            );
        }
    }
}

fn collect_stored_expression_bound_identities(
    value: &StoredProgramValue,
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    if let Some((_, word)) = value.value().written_machine() {
        collect_bitvector_integer_variables(word, variables);
    } else {
        collect_program_value_bound_identities(value.old_form(), variables, integer_seen);
    }
}

fn collect_program_expression_bound_identities(
    expression: &ProgramExpression,
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    match expression {
        ProgramExpression::Value(value) => {
            collect_stored_expression_bound_identities(value, variables, integer_seen);
        }
        ProgramExpression::Variable(_)
        | ProgramExpression::StringLiteral(_)
        | ProgramExpression::FunctionAddress(_)
        | ProgramExpression::StepResult { .. } => {}
        ProgramExpression::Cast { expression, .. }
        | ProgramExpression::Negate(expression)
        | ProgramExpression::FloatNegate(expression)
        | ProgramExpression::FloatClassification { expression, .. }
        | ProgramExpression::EnumField {
            value: expression, ..
        }
        | ProgramExpression::EnumIs {
            value: expression, ..
        }
        | ProgramExpression::SliceLength(expression)
        | ProgramExpression::SliceData(expression)
        | ProgramExpression::AddressOf(expression)
        | ProgramExpression::CheckedObjectAddress(expression)
        | ProgramExpression::Not(expression)
        | ProgramExpression::Load(expression)
        | ProgramExpression::TypedLoad {
            pointer: expression,
            ..
        }
        | ProgramExpression::BitwiseNot(expression) => {
            collect_program_expression_bound_identities(expression, variables, integer_seen);
        }
        ProgramExpression::EnumConstruct { fields, .. } => {
            for field in fields {
                collect_program_expression_bound_identities(field, variables, integer_seen);
            }
        }
        ProgramExpression::Ternary {
            condition,
            then_branch,
            else_branch,
        } => {
            collect_program_expression_bound_identities(condition, variables, integer_seen);
            collect_program_expression_bound_identities(then_branch, variables, integer_seen);
            collect_program_expression_bound_identities(else_branch, variables, integer_seen);
        }
        ProgramExpression::PointerOffsetBytes { pointer, .. }
        | ProgramExpression::Subobject { pointer, .. } => {
            collect_program_expression_bound_identities(pointer, variables, integer_seen);
        }
        crate::kernel::binary_c_expression!(left, right)
        | ProgramExpression::SliceFromRawParts {
            data: left,
            count: right,
        } => {
            collect_program_expression_bound_identities(left, variables, integer_seen);
            collect_program_expression_bound_identities(right, variables, integer_seen);
        }
    }
}

/// Collects every variable identity in a specification subtree, bound or
/// free, for freshness. Quantifier, Integer fold and Integer match-arm
/// binders count; a specification memory is a captured execution state,
/// not lexical input, so only the explicit pointer and expression payloads
/// beside it are visited.
fn collect_spec_bound_identities(
    root: SpecNode<'_>,
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    walk_spec::<()>(root, WalkBudget::Unmetered, |node| {
        use SpecNode as N;
        match node {
            N::Resource(SpecResource::Value(resource)) => {
                collect_resource_bitvector_variables(resource, variables)
            }
            N::Expression(SpecExpression::Value(value)) => {
                collect_stored_expression_bound_identities(value, variables, integer_seen)
            }
            N::Expression(SpecExpression::ProgramExpression(expression)) => {
                collect_program_expression_bound_identities(expression, variables, integer_seen);
            }
            // A projection names its instance, an identity of another sort
            // than the values this set reserves.
            N::Expression(SpecExpression::ResourceField { .. })
            | N::Integer(SpecIntegerExpression::ResourceField(_)) => {}
            N::Integer(SpecIntegerExpression::Term(term)) => {
                collect_integer_bound_identities(term, variables, integer_seen);
            }
            N::Integer(SpecIntegerExpression::AlgebraicMatch { arms, .. }) => {
                variables.extend(
                    arms.iter()
                        .flat_map(|arm| arm.binding_variables.iter().flatten().copied()),
                );
            }
            N::Integer(SpecIntegerExpression::RangeFold {
                accumulator, item, ..
            }) => variables.extend([*accumulator, *item]),
            N::Algebraic(SpecAlgebraicExpression {
                node: SpecAlgebraicExpressionNode::Variable(variable),
                ..
            }) => {
                variables.insert(*variable);
            }
            N::Proposition(proposition) => {
                if let Some((variable, _)) = proposition.quantifier() {
                    variables.insert(variable);
                }
            }
            _ => {}
        }
        Visit::Descend
    });
}

#[cfg(test)]
pub(crate) fn collect_spec_algebraic_expression_bitvector_variables(
    expression: &SpecAlgebraicExpression,
    variables: &mut BTreeSet<Variable>,
) {
    collect_spec_bitvector_variables(SpecNode::Algebraic(expression), variables);
}

pub(in crate::kernel) fn collect_loop_effect_bitvector_variables(
    effect: &LoopEffect,
    variables: &mut BTreeSet<Variable>,
) {
    match effect {
        LoopEffect::Mutable(segments) => {
            for segment in segments {
                collect_program_expression_bitvector_variables(&segment.base, variables);
                collect_program_expression_bitvector_variables(&segment.start, variables);
                collect_program_expression_bitvector_variables(&segment.end, variables);
            }
        }
    }
}

pub(in crate::kernel) fn collect_program_expression_outcome_bitvector_variables(
    outcome: &ExpressionOutcome<crate::kernel::StoredProgramValue>,
    variables: &mut BTreeSet<Variable>,
) {
    if let ExpressionOutcome::Value(value) = outcome {
        collect_expression_value_bitvector_variables(value.value(), variables);
    }
}

pub(in crate::kernel) fn collect_execution_statement_outcome_bitvector_variables(
    outcome: &StatementOutcome,
    variables: &mut BTreeSet<Variable>,
) {
    match outcome {
        StatementOutcome::Normal(state) => {
            collect_execution_state_bitvector_variables(state, variables)
        }
        StatementOutcome::LoopTestFalse(state)
        | StatementOutcome::Break(state)
        | StatementOutcome::Continue(state)
        | StatementOutcome::Jump { state, .. } => {
            collect_execution_state_bitvector_variables(state, variables)
        }
        StatementOutcome::Return { value, state } | StatementOutcome::Throw { value, state } => {
            collect_expression_value_bitvector_variables(value, variables);
            collect_execution_state_bitvector_variables(state, variables);
        }
        StatementOutcome::VerificationDiverges
        | StatementOutcome::UndefinedBehavior(_)
        | StatementOutcome::RuntimeError(_) => {}
    }
}

pub(in crate::kernel) fn collect_program_function_outcome_bitvector_variables(
    outcome: &FunctionOutcome,
    variables: &mut BTreeSet<Variable>,
) {
    match outcome {
        FunctionOutcome::Return { value, state } | FunctionOutcome::Throw { value, state } => {
            collect_expression_value_bitvector_variables(value, variables);
            collect_execution_state_bitvector_variables(state, variables);
        }
        FunctionOutcome::VerificationDiverges
        | FunctionOutcome::UndefinedBehavior(_)
        | FunctionOutcome::RuntimeError(_) => {}
    }
}

pub(in crate::kernel) fn collect_execution_state_bitvector_variables(
    state: &ExecutionState,
    variables: &mut BTreeSet<Variable>,
) {
    if let Some(destination) = &state.aggregate_destination {
        collect_pointer_bitvector_variables(&destination.pointer, variables);
    }
    for binding in state.locals.bindings.values() {
        match binding {
            LocalBinding::Object { value, .. } => {
                collect_expression_value_bitvector_variables(value, variables)
            }
            LocalBinding::UninitializedObject { .. } => {}
            LocalBinding::GlobalObject { .. } => {}
            LocalBinding::ArrayObject { .. } => {}
            LocalBinding::AggregateObject { .. } => {}
        }
    }
    collect_memory_bitvector_variables(state.memory(), variables);
    collect_resource_context_bitvector_variables(&state.resources, variables);
    collect_resource_context_bitvector_variables(&state.instance_field_scope, variables);
    if let Some(view) = &state.body_field_view {
        collect_instance_bitvector_variables(view, variables);
    }
}

pub(in crate::kernel) fn collect_resource_context_bitvector_variables(
    resources: &ResourceContext,
    variables: &mut BTreeSet<Variable>,
) {
    for resource in resources.facts() {
        collect_resource_fact_bitvector_variables(resource, variables);
    }
}

#[cfg(test)]
thread_local! {
    /// Resource facts collected, for the composition ceiling regression.
    pub(in crate::kernel) static COLLECTED_RESOURCE_FACTS: std::cell::Cell<usize> =
        const { std::cell::Cell::new(0) };
}

pub(in crate::kernel) fn collect_resource_fact_bitvector_variables(
    resource: &ResourceFact,
    variables: &mut BTreeSet<Variable>,
) {
    #[cfg(test)]
    COLLECTED_RESOURCE_FACTS.with(|count| count.set(count.get() + 1));
    collect_resource_bitvector_variables(resource.resource(), variables);
}

fn collect_instance_bitvector_variables(
    instance: &ResourceInstance,
    variables: &mut BTreeSet<Variable>,
) {
    collect_resource_field_bitvector_variables(&instance.arguments, variables);
    collect_resource_field_bitvector_variables(&instance.fields, variables);
    crate::kernel::ResourceReference::visit_captured_values(
        instance.resource_arguments(),
        |value| {
            collect_algebraic_value_bitvector_variables(value, variables);
        },
    );
}

pub(in crate::kernel) fn collect_resource_bitvector_variables(
    resource: &Resource,
    variables: &mut BTreeSet<Variable>,
) {
    match resource {
        Resource::Star(pair) => {
            collect_resource_bitvector_variables(&pair.0, variables);
            collect_resource_bitvector_variables(&pair.1, variables);
        }
        Resource::Footprint(_) | Resource::Parameter(_) | Resource::Emp => {}
        Resource::PopulationAuthority(description) => {
            description.visit_values(|value| {
                collect_algebraic_value_bitvector_variables(value, variables)
            });
        }
        Resource::MutexUse(identity) => {
            if let Some(p) = &identity.protected {
                p.visit_values(|v| collect_algebraic_value_bitvector_variables(v, variables));
            }
            if identity.binding.is_none() {
                collect_pointer_bitvector_variables(&identity.mutex, variables);
            }
        }
        Resource::ConditionalMutexGuard(carrier) => {
            collect_stored_condition_bitvector_variables(&carrier.held, variables)
        }
        Resource::MutexGuard(identity) | Resource::MutexLive(identity) => {
            if identity.epoch.is_none() {
                let pointer = &identity.mutex;
                collect_pointer_bitvector_variables(pointer, variables);
            }
        }
        Resource::Publication(right) => {
            right
                .payload
                .visit_values(|v| collect_algebraic_value_bitvector_variables(v, variables));
            collect_pointer_bitvector_variables(&right.flag, variables);
            if let Some(value) = &right.observed {
                collect_expression_value_bitvector_variables(value.value(), variables);
            }
        }
        Resource::Instance(instance) => collect_instance_bitvector_variables(instance, variables),
        Resource::Memory(range) => collect_memory_range_bitvector_variables(range, variables),
        Resource::Iterated(iterated) => {
            for pointer in iterated.pointers() {
                collect_pointer_bitvector_variables(pointer, variables);
            }
            for term in iterated.operands() {
                collect_bitvector_variables(term, variables);
            }
        }
        Resource::Composite { arguments, .. } | Resource::Token { arguments, .. } => {
            collect_resource_field_bitvector_variables(arguments, variables);
        }
    }
}

pub(in crate::kernel) fn collect_program_function_bitvector_variables(
    function: &ProgramFunction,
    variables: &mut BTreeSet<Variable>,
) {
    collect_program_function_contract_interface_bitvector_variables(
        function.contract_interface(),
        variables,
    );
    collect_execution_statement_bitvector_variables(function.body(), variables);
}

/// Collects variables from the body-independent contract interface only.
/// Named callback application uses this collector so unrelated template
/// statements, globals, and storage cannot affect fresh identities or
/// callback behavior.
pub(in crate::kernel) fn collect_program_function_contract_interface_bitvector_variables(
    interface: &FunctionContractInterface,
    variables: &mut BTreeSet<Variable>,
) {
    for resource in interface
        .proof_parameters()
        .iter()
        .chain(interface.resource_requires())
        .chain(interface.resource_ensures())
        .chain(interface.resource_constructors())
    {
        collect_resource_spec_bitvector_variables(resource, variables);
    }
    for proposition in interface
        .contract_requires()
        .iter()
        .chain(interface.contract_ensures())
        .chain(interface.exceptional_ensures())
    {
        collect_spec_proposition_bitvector_variables(proposition, variables);
    }
    for segment in interface.contract_mutable() {
        collect_program_expression_bitvector_variables(&segment.base, variables);
        collect_program_expression_bitvector_variables(&segment.start, variables);
        collect_program_expression_bitvector_variables(&segment.end, variables);
        if let Some(guard) = segment.guard() {
            collect_spec_proposition_bitvector_variables(guard, variables);
        }
    }
    for measure in interface.recursion_measure().unwrap_or_default() {
        collect_ranking_component_variables(measure, variables);
    }
}

pub(in crate::kernel) fn collect_resource_spec_bitvector_variables(
    resource: &ResourceSpec,
    variables: &mut BTreeSet<Variable>,
) {
    if let Some((_, lo, hi)) = resource.view_iteration.as_deref() {
        collect_program_expression_bitvector_variables(lo, variables);
        collect_program_expression_bitvector_variables(hi, variables);
    }
    match resource.term() {
        ResourceTerm::Instance { resource, .. } => {
            collect_resource_term_bitvector_variables(resource, variables)
        }
        ResourceTerm::PopulationAuthority { protected, .. } => {
            collect_resource_spec_bitvector_variables(&protected.resource, variables)
        }
        ResourceTerm::MutexGuard { mutex, .. } | ResourceTerm::MutexLive { mutex, .. } => {
            collect_program_expression_bitvector_variables(mutex, variables)
        }
        ResourceTerm::MutexUse {
            mutex, protected, ..
        } => {
            collect_program_expression_bitvector_variables(mutex, variables);
            if let Some(p) = protected {
                collect_resource_spec_bitvector_variables(&p.resource, variables);
            }
        }
        ResourceTerm::Publication { flag, payload, .. } => {
            collect_program_expression_bitvector_variables(flag, variables);
            collect_resource_spec_bitvector_variables(&payload.resource, variables);
        }
        ResourceTerm::Memory(segment) => {
            collect_program_expression_bitvector_variables(&segment.base, variables);
            collect_program_expression_bitvector_variables(&segment.start, variables);
            collect_program_expression_bitvector_variables(&segment.end, variables);
            if let Some(guard) = segment.guard() {
                collect_spec_proposition_bitvector_variables(guard, variables);
            }
        }
        ResourceTerm::Iterated(spec) => {
            for expression in spec.expressions() {
                collect_program_expression_bitvector_variables(expression, variables);
            }
        }
        ResourceTerm::Composite { arguments, .. } | ResourceTerm::Token { arguments, .. } => {
            for argument in arguments {
                collect_spec_expression_bitvector_variables(argument, variables);
            }
        }
    }
    if let ResourceQuantity::Count(quantity) = resource.quantity() {
        collect_program_expression_bitvector_variables(quantity, variables);
    }
}

fn collect_resource_term_bitvector_variables(
    resource: &ResourceTerm,
    variables: &mut BTreeSet<Variable>,
) {
    match resource {
        ResourceTerm::Instance { resource, .. } => {
            collect_resource_term_bitvector_variables(resource, variables)
        }
        ResourceTerm::PopulationAuthority { protected, .. } => {
            collect_resource_spec_bitvector_variables(&protected.resource, variables)
        }
        ResourceTerm::MutexGuard { mutex, .. } | ResourceTerm::MutexLive { mutex, .. } => {
            collect_program_expression_bitvector_variables(mutex, variables)
        }
        ResourceTerm::MutexUse {
            mutex, protected, ..
        } => {
            collect_program_expression_bitvector_variables(mutex, variables);
            if let Some(p) = protected {
                collect_resource_spec_bitvector_variables(&p.resource, variables);
            }
        }
        ResourceTerm::Publication { flag, payload, .. } => {
            collect_program_expression_bitvector_variables(flag, variables);
            collect_resource_spec_bitvector_variables(&payload.resource, variables);
        }
        ResourceTerm::Memory(segment) => {
            collect_program_expression_bitvector_variables(&segment.base, variables);
            collect_program_expression_bitvector_variables(&segment.start, variables);
            collect_program_expression_bitvector_variables(&segment.end, variables);
            if let Some(guard) = segment.guard() {
                collect_spec_proposition_bitvector_variables(guard, variables);
            }
        }
        ResourceTerm::Iterated(spec) => {
            for expression in spec.expressions() {
                collect_program_expression_bitvector_variables(expression, variables);
            }
        }
        ResourceTerm::Composite { arguments, .. } | ResourceTerm::Token { arguments, .. } => {
            for argument in arguments {
                collect_spec_expression_bitvector_variables(argument, variables);
            }
        }
    }
}

pub(in crate::kernel) fn collect_program_function_specification_bitvector_variables(
    specification: &FunctionSpecification,
    variables: &mut BTreeSet<Variable>,
) {
    collect_execution_state_bitvector_variables(specification.state(), variables);
    for argument in specification.arguments() {
        collect_program_expression_bitvector_variables(argument, variables);
    }
    for requirement in specification.requires() {
        collect_proposition_bitvector_variables(requirement, variables);
    }
    collect_program_function_outcome_bitvector_variables(specification.outcome(), variables);
}

pub(in crate::kernel) fn collect_assumption_variables(
    assumptions: &PureFactContext,
    variables: &mut BTreeSet<Variable>,
) {
    for proposition in assumptions.pure_facts() {
        collect_proposition_bitvector_variables(&proposition, variables);
    }
}

#[cfg(test)]
pub(in crate::kernel) fn collect_execution_environment_variables(
    environment: &ExecutionEnvironment,
    variables: &mut BTreeSet<Variable>,
) {
    variables.extend(
        execution_environment_variable_index(environment)
            .iter()
            .copied(),
    );
}

/// The variables `environment` reserves. Its own parts and each verified
/// loop rule are indexed separately, each once for every clone sharing it:
/// a proof's `loop` tactic adds one rule to an environment holding all the
/// earlier ones, and must not collect those again.
pub(in crate::kernel) fn execution_environment_variable_index(
    environment: &ExecutionEnvironment,
) -> crate::kernel::ReservedVariableSets {
    let mut sets =
        crate::kernel::ReservedVariableSets::from(environment.variable_index.get_or_init(|| {
            let mut variables = BTreeSet::new();
            collect_execution_environment_variables_uncached(environment, &mut variables);
            variables
        }));
    if let Some(rules) = environment.verified_loop_rules.reserved_variables() {
        sets.push_lazy(rules);
    }
    sets
}

/// At least the greatest execution-range variable a verified loop rule
/// reserves, without collecting its prerequisite context: that context
/// keeps such a bound as its facts are filed, and only the rule's
/// loop-local parts are read here, once per rule.
pub(in crate::kernel) fn verified_loop_rule_execution_bound(
    rule: &crate::kernel::VerifiedLoopRule,
) -> Option<Variable> {
    rule.variable_index.execution_bound(|| {
        let (local, _) = execution_variable_ceiling(None, |variables| {
            collect_verified_loop_rule_local_variables(rule, variables);
        });
        local.max(rule.required_assumptions.execution_variable_ceiling())
    })
}

/// Every variable a verified loop rule reserves, collected once and shared
/// by the rule's clones. Its prerequisite context is the whole path context
/// at its loop, so this is linear in everything before the loop.
pub(in crate::kernel) fn verified_loop_rule_variables(
    rule: &crate::kernel::VerifiedLoopRule,
) -> std::sync::Arc<BTreeSet<Variable>> {
    rule.variable_index.get_or_init(|| {
        let mut variables = BTreeSet::new();
        collect_verified_loop_rule_variables(rule, &mut variables);
        variables
    })
}

/// The variables of a rule's prerequisite context: its facts' free and
/// bound variables. Execution-range binders are never minted (every binder
/// producer has its own range), so the context's execution ceiling bounds
/// the execution-range variables collected here.
pub(in crate::kernel) fn collect_assumption_reserved_variables(
    assumptions: &PureFactContext,
    variables: &mut BTreeSet<Variable>,
) {
    collect_assumption_variables(assumptions, variables);
    for fact in assumptions.pure_facts() {
        collect_proposition_bound_variables(&fact, variables);
    }
}

fn collect_execution_environment_variables_uncached(
    environment: &ExecutionEnvironment,
    variables: &mut BTreeSet<Variable>,
) {
    for function in environment.functions.values().chain(
        environment
            .cpp_virtual_rules
            .values()
            .chain(environment.reference_binding_rules.values())
            .map(|rule| &rule.function),
    ) {
        collect_program_function_bitvector_variables(function, variables);
        collect_program_function_bound_variables(function, variables);
    }
    for contract in environment.function_contracts.values() {
        collect_program_function_contract_interface_bitvector_variables(
            contract.interface(),
            variables,
        );
        collect_program_function_contract_interface_bound_variables(
            contract.interface(),
            variables,
        );
    }
    for rule in environment.verified_function_rules.values() {
        collect_program_function_bitvector_variables(&rule.function, variables);
        collect_program_function_bound_variables(&rule.function, variables);
    }
    // The anchor holds the certified function's measure read at its entry.
    // Its variables are named by later call steps, so a fresh identity must
    // not be handed out on top of one, exactly as for a loop head's measure.
    if let Some(anchor) = environment.recursion_anchor() {
        for measure in anchor.measure() {
            match measure {
                RankingMeasureValue::Machine(term)
                | RankingMeasureValue::Unsigned32(term)
                | RankingMeasureValue::Unsigned64(term)
                | RankingMeasureValue::Signed64(term) => {
                    collect_bitvector_variables(term.operand_view(), variables)
                }
                // An Integer measure's reserved names are the C carriers it
                // reads plus its own Integer binders; both are named by later
                // call steps.
                RankingMeasureValue::Integer(term) => {
                    collect_integer_capture_bitvector_variables(term, variables);
                    collect_integer_variables(term, variables);
                }
            }
        }
        for component in anchor.components() {
            collect_ranking_component_variables(component, variables);
        }
        // A structural anchor holds the entry instance whose model later call
        // steps compare against, so the values it holds are reserved like a
        // measure's. Its identity is an instance's, not a value's.
        if let Some(entry) = anchor.structural_entry() {
            for value in entry.arguments.iter() {
                collect_algebraic_value_bitvector_variables(value, variables);
            }
            for index in 0..entry.fields.len() {
                if let Some(value) = entry.fields.retained_program(index) {
                    collect_expression_value_bitvector_variables(value, variables);
                } else {
                    collect_algebraic_value_bitvector_variables(
                        entry.fields.get(index).expect("field index"),
                        variables,
                    );
                }
            }
        }
        for obligation in anchor.entry_obligations() {
            collect_proposition_bitvector_variables(obligation.proposition(), variables);
            collect_proposition_bound_variables(obligation.proposition(), variables);
        }
    }
}

fn collect_verified_loop_rule_variables(
    rule: &crate::kernel::VerifiedLoopRule,
    variables: &mut BTreeSet<Variable>,
) {
    collect_verified_loop_rule_local_variables(rule, variables);
    collect_assumption_reserved_variables(&rule.required_assumptions, variables);
}

/// A rule's variables other than its prerequisite context's: its entry
/// state, loop statement and certified paths.
fn collect_verified_loop_rule_local_variables(
    rule: &crate::kernel::VerifiedLoopRule,
    variables: &mut BTreeSet<Variable>,
) {
    collect_execution_state_bitvector_variables(&rule.symbolic_entry_state, variables);
    collect_execution_state_bound_variables(&rule.symbolic_entry_state, variables);
    collect_execution_statement_bitvector_variables(&rule.loop_statement, variables);
    collect_execution_statement_bound_variables(&rule.loop_statement, variables);
    for path in &rule.paths {
        collect_execution_statement_outcome_bitvector_variables(&path.outcome, variables);
        collect_statement_outcome_bound_variables(&path.outcome, variables);
        for fact in &path.facts {
            collect_proposition_bitvector_variables(fact.proposition(), variables);
            collect_proposition_bound_variables(fact.proposition(), variables);
        }
        for obligation in &path.obligations {
            collect_proposition_bitvector_variables(obligation.proposition(), variables);
            collect_proposition_bound_variables(obligation.proposition(), variables);
        }
    }
}

pub(in crate::kernel) fn collect_memory_range_bitvector_variables(
    range: &MemoryRange,
    variables: &mut BTreeSet<Variable>,
) {
    for fact in range.formation_coverage.iter() {
        collect_proposition_bitvector_variables(fact, variables);
    }
    collect_pointer_bitvector_variables(&range.base, variables);
    let (start, end) = range.retained_bounds();
    collect_machine_term_variables(start.operand_view(), false, variables);
    collect_machine_term_variables(end.operand_view(), false, variables);
}

pub(crate) fn resource_context_has_read(
    resources: &ResourceContext,
    pointer: &Address,
    byte_width: u32,
    assumptions: &PureFactContext,
) -> bool {
    // Resource-backed reads are loadability checks too: a view retained
    // across an opaque effect may name its bounds with load atoms from the
    // pre-effect state, while the expression being loaded names the same
    // cells at the current state. Keep the state-DAG bridge scoped to
    // this resource-backed access query, just as `proves_memory_loadable`
    // does for proposition-backed loadability facts.
    crate::kernel::api::with_extended_dag_bridging(|| {
        resources.permits_memory_read(pointer, byte_width, assumptions)
    })
}

/// Charge one collector node and report whether the checked fold analysis has
/// already exhausted its deterministic budget.  The instrumentation scope is
/// inactive for legacy callers, so those callers retain their existing work
/// accounting while the checked constructors can stop before descending into
/// another payload.
#[inline]
pub(super) fn checked_collection_checkpoint() -> bool {
    #[cfg(test)]
    crate::instrumentation::record_checked_collection_attempt();
    crate::instrumentation::record_deterministic_work(1);
    crate::instrumentation::checked_collection_exhausted()
}

thread_local! {
    // Condition-index insertion reads syntax, never state contents. A
    // state-dependent fact is indexed lazily by the ordinary collector.
    static DEFER_CONDITION_STATES: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

struct ConditionStateDeferral(Option<bool>);

impl Drop for ConditionStateDeferral {
    fn drop(&mut self) {
        DEFER_CONDITION_STATES.with(|state| state.set(self.0));
    }
}

fn defer_condition_state() -> bool {
    DEFER_CONDITION_STATES.with(|state| {
        if state.get().is_some() {
            state.set(Some(true));
            true
        } else {
            false
        }
    })
}

thread_local! {
    static COORDINATE_VARIABLES: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Equality-source dependencies include byte-offset variables as well as
/// machine-value variables. Preserve the ordinary state deferral policy.
pub(in crate::kernel) fn collect_condition_coordinate_index_variables(
    condition: &crate::kernel::StoredConditionTerm,
    variables: &mut BTreeSet<Variable>,
) -> bool {
    struct Scope(bool);
    impl Drop for Scope {
        fn drop(&mut self) {
            COORDINATE_VARIABLES.with(|flag| flag.set(self.0));
        }
    }
    let _scope = Scope(COORDINATE_VARIABLES.with(|flag| flag.replace(true)));
    collect_stored_condition_index_variables(condition, variables)
}

/// Collect the ordinary condition variables, stopping at each state.
/// Returns whether a state was encountered. If so, the caller must defer
/// the whole fact to the complete collector to preserve its connections.
pub(in crate::kernel) fn collect_stored_condition_index_variables(
    condition: &StoredConditionTerm,
    variables: &mut BTreeSet<Variable>,
) -> bool {
    with_deferred_condition_states(|| {
        collect_boolean_bitvector_variables(condition.variable_collection_view(), variables)
    })
}

fn with_deferred_condition_states(collect: impl FnOnce()) -> bool {
    let prior = DEFER_CONDITION_STATES.with(|state| state.replace(Some(false)));
    let _scope = ConditionStateDeferral(prior);
    collect();
    DEFER_CONDITION_STATES.with(|state| state.get() == Some(true))
}

fn collect_stored_condition_bitvector_variables(
    condition: &StoredConditionTerm,
    variables: &mut BTreeSet<Variable>,
) {
    // Machine observations already have mode-aware readers for shared
    // prefixes, registered loads and state deferral.
    let view = condition.variable_collection_view();
    if let Some((_, operands)) =
        crate::kernel::machine_integer::comparison::written_integer_comparison_roots(view)
        && operands.iter().all(|operand| {
            matches!(
                operand.node(),
                KernelTermNode::MachineObservation { .. } | KernelTermNode::IntegerLiteral(_)
            )
        })
    {
        collect_boolean_bitvector_variables(view, variables);
        return;
    }
    if let Some((_, _, operands)) = view.comparison() {
        collect_comparison_variables(operands, variables);
        return;
    }
    retained_folds::collect_boolean_variables(
        condition.operand_view(),
        retained_folds::FoldVariableRead::ExpressionFree,
        variables,
    );
}

pub(in crate::kernel) fn collect_boolean_bitvector_variables(
    view: crate::kernel::BooleanOperandView<'_>,
    variables: &mut BTreeSet<Variable>,
) {
    let mut read = |leaf: crate::kernel::BooleanOperandView<'_>| {
        if leaf.call_name().is_some() {
            if collecting_connection_variables() {
                let call = leaf.written_call().expect("Boolean call");
                collect_application_connection_variables(call.arguments(), variables);
            }
        } else if let Some(variable) = leaf.variable() {
            if collecting_connection_variables() {
                variables.insert(*variable);
            }
        } else if matches!(leaf, crate::kernel::BooleanOperandView::Shared(_))
            && let Some((_, operands)) =
                crate::kernel::machine_integer::comparison::written_integer_comparison(leaf)
        {
            for operand in &operands {
                collect_integer_root_variables(
                    operand.root(),
                    variables,
                    &mut SeenTerms::default(),
                );
            }
        } else if let Some((_, _, operands)) = leaf.comparison() {
            collect_comparison_variables(operands, variables);
        } else if let Some((_, _, operands)) = leaf.overflow() {
            for operand in operands {
                collect_machine_term_variables(operand, false, variables);
            }
        } else if let Some(root) = pointer_equality_root(leaf) {
            retained_folds::collect_boolean_variables(
                BooleanOperandView::Shared(root),
                retained_folds::FoldVariableRead::ExpressionFree,
                variables,
            );
        } else if let Some(predicate) = leaf.float_predicate() {
            for operand in predicate.operands() {
                if let crate::kernel::FloatOperandView::Shared(root) = operand
                    && let KernelTermNode::Match(matched) = root.node()
                {
                    retained_matches::collect_match_variables(
                        matched,
                        retained_folds::FoldVariableRead::ExpressionFree,
                        variables,
                    );
                } else {
                    collect_bitvector_variables(
                        operand.written_operand().expect("float operand"),
                        variables,
                    );
                }
            }
        } else if let Some(sides) = leaf.written_algebraic_equality() {
            for side in sides {
                collect_algebraic_term_bitvector_variables(side, variables);
            }
        }
    };
    if view.is_bool_value_form() {
        view.for_each_dependency_leaf(read);
    } else {
        read(view);
    }
}

fn collect_application_integer_variables(
    arguments: &[PureFunctionArgument],
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    for argument in arguments {
        if crate::instrumentation::checked_collection_exhausted() {
            return;
        }
        collect_pure_argument_integer_variables(argument, variables, seen);
    }
}

fn collect_application_capture_variables(
    arguments: &[PureFunctionArgument],
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    for argument in arguments {
        if crate::instrumentation::checked_collection_exhausted() {
            return;
        }
        collect_capture_variables_in_pure_argument(argument, variables, integer_seen);
    }
}

fn collect_application_scope_summary(
    arguments: &[PureFunctionArgument],
    summaries: &mut ScopeSummaries,
) -> IntegerScopeSummary {
    let mut summary = IntegerScopeSummary::default();
    for argument in arguments {
        if crate::instrumentation::checked_collection_exhausted() {
            return IntegerScopeSummary::default();
        }
        summary.merge(collect_scope_summary_in_argument(argument, summaries));
    }
    summary
}

fn collect_application_binder_variables(
    arguments: &[PureFunctionArgument],
    integer_variables: &mut BTreeSet<Variable>,
    bitvector_variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    for argument in arguments {
        if crate::instrumentation::checked_collection_exhausted() {
            return;
        }
        collect_binder_variables_in_pure_argument(
            argument,
            integer_variables,
            bitvector_variables,
            integer_seen,
        );
    }
}

/// An application's arguments are not free bitvector variables of the
/// term, but a fact about one of them is related to it.
fn collect_application_connection_variables(
    arguments: &[PureFunctionArgument],
    variables: &mut BTreeSet<Variable>,
) {
    if !collecting_connection_variables() {
        return;
    }
    for argument in arguments {
        match argument {
            PureFunctionArgument::SharedMachine(value) => {
                collect_machine_bitvector_variables(value, variables)
            }
            PureFunctionArgument::Value(value) => {
                collect_program_value_bitvector_variables(value, variables)
            }
            PureFunctionArgument::Algebraic(value) => {
                collect_algebraic_term_bitvector_variables(value, variables)
            }
            PureFunctionArgument::Integer(value) => {
                collect_shared_integer_term_variables(value, variables)
            }
            PureFunctionArgument::ArrayRef { pointer, .. } => {
                collect_program_value_bitvector_variables(pointer, variables)
            }
        }
    }
}

pub(crate) fn collect_integer_variables(term: &IntegerTerm, variables: &mut BTreeSet<Variable>) {
    let mut seen = SeenTerms::default();
    collect_integer_variables_seen(term, variables, &mut seen);
}

/// [`collect_integer_variables`] for a shared term, read from its kernel
/// root without building its native form.
pub(crate) fn collect_shared_integer_term_variables(
    term: &SharedIntegerTerm,
    variables: &mut BTreeSet<Variable>,
) {
    collect_shared_integer_variables(term, variables, &mut SeenTerms::default());
}

/// Collect variables used as mathematical Integer binders, excluding C
/// variables embedded in `IntegerTerm::Machine` nodes.  Integer-to-machine
/// payloads nested inside those C terms remain visible because they carry a
/// mathematical Integer expression of their own.
pub(crate) fn collect_integer_carrier_variables(
    term: &IntegerTerm,
    variables: &mut BTreeSet<Variable>,
) {
    let mut seen = SeenTerms::default();
    collect_integer_carrier_variables_seen(term, variables, &mut seen);
}

fn collect_integer_carrier_variables_seen(
    term: &IntegerTerm,
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    match term {
        IntegerTerm::Constant(_) => {}
        IntegerTerm::Machine(value) => visit_machine_carrier_leaves(value, |leaf| {
            collect_operand_integer_variables_seen(leaf, variables, seen)
        }),
        IntegerTerm::Variable(variable) => {
            variables.insert(*variable);
        }
        IntegerTerm::PureFunctionApplication(application) => {
            for argument in application.arguments() {
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                if let PureFunctionArgument::Integer(value) = argument {
                    collect_shared_integer_carrier_variables_seen(value, variables, seen);
                }
            }
        }
        IntegerTerm::Negate(value) => {
            collect_shared_integer_carrier_variables_seen(value, variables, seen)
        }
        crate::kernel::binary_integer_term!(left, right) => {
            collect_shared_integer_carrier_variables_seen(left, variables, seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_shared_integer_carrier_variables_seen(right, variables, seen);
        }
        IntegerTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            retained_folds::collect_boolean_variables(
                condition.variable_collection_view(),
                retained_folds::FoldVariableRead::IntegerFree,
                variables,
            );
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_shared_integer_carrier_variables_seen(then_term, variables, seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_shared_integer_carrier_variables_seen(else_term, variables, seen);
        }
        IntegerTerm::AlgebraicMatch { scrutinee, arms } => {
            collect_algebraic_integer_variables(scrutinee, variables, seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            for arm in arms {
                for binding in &arm.bindings {
                    if crate::instrumentation::checked_collection_exhausted() {
                        return;
                    }
                    collect_algebraic_value_integer_variables(binding, variables, seen);
                }
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_shared_integer_carrier_variables_seen(&arm.body, variables, seen);
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
            }
        }
        IntegerTerm::RangeFold {
            index,
            initial,
            accumulator,
            item,
            body,
        } => {
            match index {
                IntegerRangeFoldIndex::Integer { start, end } => {
                    collect_shared_integer_carrier_variables_seen(start, variables, seen);
                    if crate::instrumentation::checked_collection_exhausted() {
                        return;
                    }
                    collect_shared_integer_carrier_variables_seen(end, variables, seen);
                }
                IntegerRangeFoldIndex::Int32 { start, end }
                | IntegerRangeFoldIndex::UInt64 { start, end } => {
                    for endpoint in [start, end] {
                        visit_machine_carrier_leaves(endpoint.machine_operand(), |leaf| {
                            collect_operand_integer_variables_seen(leaf, variables, seen);
                        });
                        if crate::instrumentation::checked_collection_exhausted() {
                            return;
                        }
                    }
                }
            }
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_shared_integer_carrier_variables_seen(initial, variables, seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_shared_integer_carrier_variables_seen(body, variables, seen);
            variables.insert(*accumulator);
            if matches!(index, IntegerRangeFoldIndex::Integer { .. }) {
                variables.insert(*item);
            }
        }
    }
}

fn collect_shared_integer_carrier_variables_seen(
    term: &SharedIntegerTerm,
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    if crate::instrumentation::checked_collection_exhausted() {
        return;
    }
    if seen.insert(term.id()) {
        collect_integer_carrier_variables_seen(term.as_ref(), variables, seen);
    }
}

/// Collect mathematical Integer variables nested in a machine term.  SymbolicMemory
/// states are intentionally opaque here: only the address payload of a
/// load can carry a variable relevant to a lexical substitution, and that
/// payload is a machine term with no Integer carrier.
pub(crate) fn collect_bitvector_integer_variables<'a>(
    term: impl Into<MachineOperandView<'a>>,
    variables: &mut BTreeSet<Variable>,
) {
    // Distinct conversion leaves may share an Integer payload.
    let mut seen = SeenTerms::default();
    let operand = term.into();
    if let Some(call) = operand.counted_application() {
        collect_application_integer_variables(call.arguments(), variables, &mut seen);
    } else {
        visit_machine_operand_carrier_leaves(operand, |leaf| {
            collect_operand_integer_variables_seen(leaf, variables, &mut seen);
        });
    }
}

fn collect_bitvector_integer_variables_seen(
    term: &OldMachineTerm,
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    match term {
        OldMachineTerm::SharedLeaf(_) => {}
        OldMachineTerm::RetainedLiteral(_) | OldMachineTerm::RetainedVariable(_) => {}
        OldMachineTerm::MemoryLoad(_, pointer, _) => {
            collect_pointer_integer_variables(pointer.address(), variables, seen)
        }
        OldMachineTerm::IntegerAddress(pointer, _) => {
            collect_pointer_integer_variables(pointer, variables, seen)
        }
        OldMachineTerm::IntegerToMachine { value, .. } => {
            collect_shared_integer_variables_seen(value, variables, seen);
        }
        crate::kernel::binary_machine_term!(left, right) => {
            collect_bitvector_integer_variables_seen(left, variables, seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_bitvector_integer_variables_seen(right, variables, seen);
        }
        term @ (crate::kernel::OldMachineTerm::Cast { .. }
        | crate::kernel::OldMachineTerm::RetainedUnary(_)) => {
            let (_, value) = term.as_unary().expect("unary word operand");
            collect_bitvector_integer_variables_seen(value, variables, seen)
        }
        OldMachineTerm::FloatArithmetic(operation) => {
            for operand in operation.written_operands() {
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_bitvector_integer_variables_seen(operand, variables, seen);
            }
        }
        OldMachineTerm::BoolCast { value, .. } => {
            collect_stored_condition_integer_variables(value, variables);
        }
        OldMachineTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            collect_stored_condition_integer_variables(condition, variables);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_bitvector_integer_variables_seen(then_term, variables, seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_bitvector_integer_variables_seen(else_term, variables, seen);
        }
        OldMachineTerm::RangeFold {
            start,
            end,
            initial,
            body,
            ..
        } => {
            collect_bitvector_integer_variables_seen(start, variables, seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_bitvector_integer_variables_seen(end, variables, seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_bitvector_integer_variables_seen(initial, variables, seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_bitvector_integer_variables_seen(body, variables, seen);
        }
        OldMachineTerm::PureFunctionApplication { arguments, .. } => {
            for argument in arguments {
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_bitvector_integer_variables_seen(argument, variables, seen);
            }
        }
        OldMachineTerm::PureApplicationCount(application) => {
            collect_application_integer_variables(application.arguments(), variables, seen)
        }
        OldMachineTerm::ClickFunctionApplication { arguments, .. } => {
            collect_application_integer_variables(arguments, variables, seen)
        }
        OldMachineTerm::AlgebraicMatch { scrutinee, arms } => {
            collect_algebraic_integer_variables(scrutinee, variables, seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            for arm in arms {
                for binding in &arm.bindings {
                    if crate::instrumentation::checked_collection_exhausted() {
                        return;
                    }
                    collect_algebraic_value_integer_variables(binding, variables, seen);
                }
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_bitvector_integer_variables_seen(&arm.body, variables, seen);
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
            }
        }
    }
}

fn collect_pointer_integer_variables(
    pointer: &Address,
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    if let AddressBase::PureFunctionApplication(application) = &pointer.base
        && seen.pointers.insert(application.id())
    {
        for argument in application.arguments() {
            collect_pure_argument_integer_variables(argument, variables, seen);
        }
    }
    collect_pointer_offset_integer_variables(&pointer.offset, variables, seen);
}

fn collect_pointer_offset_integer_variables(
    offset: &AddressOffset,
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    match offset.view() {
        OffsetView::Constant(_) | OffsetView::Variable(_) => {}
        OffsetView::Add(left, right) => {
            collect_pointer_offset_integer_variables(left, variables, seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_pointer_offset_integer_variables(right, variables, seen);
        }
        OffsetView::Int32Scaled { index, .. } | OffsetView::Int64Scaled { index, .. } => {
            visit_machine_carrier_leaves(&index, |leaf| {
                collect_operand_integer_variables_seen(leaf, variables, seen)
            });
        }
    }
}

fn collect_shared_integer_variables_seen(
    term: &SharedIntegerTerm,
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    if seen.insert(term.id()) {
        collect_integer_free_variables_seen(term.as_ref(), variables, seen);
    }
}

fn collect_integer_free_variables_seen(
    term: &IntegerTerm,
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    if retained_folds::collect_native_fold_variables(
        term,
        retained_folds::FoldVariableRead::IntegerFree,
        variables,
    ) {
        return;
    }

    if checked_collection_checkpoint() {
        return;
    }
    match term {
        IntegerTerm::Constant(_) => {}
        IntegerTerm::Machine(value) => visit_machine_carrier_leaves(value, |leaf| {
            collect_operand_integer_variables_seen(leaf, variables, seen)
        }),
        IntegerTerm::Variable(variable) => {
            variables.insert(*variable);
        }
        IntegerTerm::PureFunctionApplication(application) => {
            for argument in application.arguments() {
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                match argument {
                    PureFunctionArgument::Integer(value) => {
                        collect_shared_integer_variables_seen(value, variables, seen)
                    }
                    PureFunctionArgument::Algebraic(value) => {
                        collect_algebraic_free_integer_variables(value, variables, seen)
                    }
                    PureFunctionArgument::SharedMachine(value) => {
                        visit_machine_carrier_leaves(value, |leaf| {
                            collect_operand_integer_variables_seen(leaf, variables, seen);
                        });
                    }
                    PureFunctionArgument::Value(value) => {
                        collect_program_value_integer_variables(value, variables, seen)
                    }
                    PureFunctionArgument::ArrayRef { pointer, .. } => {
                        collect_program_value_integer_variables(pointer, variables, seen)
                    }
                }
            }
        }
        IntegerTerm::Negate(value) => collect_shared_integer_variables_seen(value, variables, seen),
        crate::kernel::binary_integer_term!(left, right) => {
            collect_shared_integer_variables_seen(left, variables, seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_shared_integer_variables_seen(right, variables, seen);
        }
        IntegerTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            retained_folds::collect_boolean_variables(
                condition.variable_collection_view(),
                retained_folds::FoldVariableRead::IntegerFree,
                variables,
            );
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_shared_integer_variables_seen(then_term, variables, seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_shared_integer_variables_seen(else_term, variables, seen);
        }
        IntegerTerm::AlgebraicMatch { scrutinee, arms } => {
            collect_algebraic_free_integer_variables(scrutinee, variables, seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            for arm in arms {
                let mut body_variables = BTreeSet::new();
                collect_shared_integer_variables_seen(
                    &arm.body,
                    &mut body_variables,
                    &mut SeenTerms::default(),
                );
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                for binding in &arm.bindings {
                    if let AlgebraicValue::Integer(value) = binding
                        && let IntegerTerm::Variable(variable) = value
                    {
                        body_variables.remove(variable);
                    }
                }
                variables.extend(body_variables);
            }
        }
        IntegerTerm::RangeFold {
            index,
            initial,
            accumulator,
            item,
            body,
        } => {
            match index {
                IntegerRangeFoldIndex::Integer { start, end } => {
                    collect_shared_integer_variables_seen(start, variables, seen);
                    if crate::instrumentation::checked_collection_exhausted() {
                        return;
                    }
                    collect_shared_integer_variables_seen(end, variables, seen);
                }
                IntegerRangeFoldIndex::Int32 { start, end }
                | IntegerRangeFoldIndex::UInt64 { start, end } => {
                    for endpoint in [start, end] {
                        visit_machine_carrier_leaves(endpoint.machine_operand(), |leaf| {
                            collect_operand_integer_variables_seen(leaf, variables, seen);
                        });
                        if crate::instrumentation::checked_collection_exhausted() {
                            return;
                        }
                    }
                }
            }
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_shared_integer_variables_seen(initial, variables, seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            let mut body_variables = BTreeSet::new();
            collect_shared_integer_variables_seen(
                body,
                &mut body_variables,
                &mut SeenTerms::default(),
            );
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            body_variables.remove(accumulator);
            if matches!(index, IntegerRangeFoldIndex::Integer { .. }) {
                body_variables.remove(item);
            }
            variables.extend(body_variables);
        }
    }
}

fn collect_algebraic_free_integer_variables(
    term: &AlgebraicTerm,
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    match &term.node {
        AlgebraicTermNode::Variable(_) => {}
        AlgebraicTermNode::Constructor { fields, .. } => {
            for field in fields {
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                match field {
                    AlgebraicValue::Program(value) => {
                        collect_program_value_integer_variables(value, variables, seen)
                    }
                    AlgebraicValue::Integer(value) => {
                        collect_integer_free_variables_seen(value, variables, seen)
                    }
                    AlgebraicValue::Algebraic(value) => {
                        collect_algebraic_free_integer_variables(value, variables, seen)
                    }
                }
            }
        }
        AlgebraicTermNode::MemoryLoad {
            point: memory,
            pointer,
        } => {
            let word = algebraic_read_word(memory, pointer, &term.algebraic_type);
            if !checked_collection_checkpoint() && !checked_collection_checkpoint() {
                collect_bitvector_integer_variables_seen(&word, variables, seen);
            }
        }
        AlgebraicTermNode::If {
            condition,
            then_term,
            else_term,
        } => {
            collect_algebraic_value_integer_variables(
                &condition_carrier(condition),
                variables,
                seen,
            );
            collect_algebraic_free_integer_variables(then_term, variables, seen);
            collect_algebraic_free_integer_variables(else_term, variables, seen);
        }
        AlgebraicTermNode::Match { scrutinee, arms } => {
            collect_algebraic_free_integer_variables(scrutinee, variables, seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            for arm in arms {
                for binding in &arm.bindings {
                    if crate::instrumentation::checked_collection_exhausted() {
                        return;
                    }
                    match binding {
                        AlgebraicValue::Program(value) => {
                            collect_program_value_integer_variables(value, variables, seen)
                        }
                        AlgebraicValue::Integer(value) => {
                            collect_integer_free_variables_seen(value, variables, seen)
                        }
                        AlgebraicValue::Algebraic(value) => {
                            collect_algebraic_free_integer_variables(value, variables, seen)
                        }
                    }
                }
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_algebraic_free_integer_variables(&arm.body, variables, seen);
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
            }
        }
        AlgebraicTermNode::PureFunctionApplication { arguments, .. } => {
            for argument in arguments {
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                match argument {
                    PureFunctionArgument::SharedMachine(value) => {
                        visit_machine_carrier_leaves(value, |leaf| {
                            collect_operand_integer_variables_seen(leaf, variables, seen);
                        });
                    }
                    PureFunctionArgument::Value(value) => {
                        collect_program_value_integer_variables(value, variables, seen)
                    }
                    PureFunctionArgument::Integer(value) => {
                        collect_shared_integer_variables_seen(value, variables, seen)
                    }
                    PureFunctionArgument::Algebraic(value) => {
                        collect_algebraic_free_integer_variables(value, variables, seen)
                    }
                    PureFunctionArgument::ArrayRef { pointer, .. } => {
                        collect_program_value_integer_variables(pointer, variables, seen)
                    }
                }
            }
        }
    }
}

/// Collect free mathematical Integer variables, preserving the Integer/C
/// carrier boundary through pure and algebraic arguments.
pub(crate) fn collect_integer_free_variables(
    term: &IntegerTerm,
    variables: &mut BTreeSet<Variable>,
) {
    let mut seen = SeenTerms::default();
    collect_integer_free_variables_seen(term, variables, &mut seen);
}

fn collect_stored_condition_integer_variables(
    condition: &StoredConditionTerm,
    variables: &mut BTreeSet<Variable>,
) {
    retained_folds::collect_boolean_variables(
        condition.variable_collection_view(),
        retained_folds::FoldVariableRead::IntegerFree,
        variables,
    );
}

fn collect_pure_argument_integer_variables(
    argument: &PureFunctionArgument,
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    match argument {
        PureFunctionArgument::Integer(value) => {
            collect_shared_integer_variables_seen(value, variables, seen)
        }
        PureFunctionArgument::Algebraic(value) => {
            collect_algebraic_integer_variables(value, variables, seen)
        }
        PureFunctionArgument::SharedMachine(value) => {
            visit_machine_carrier_leaves(value, |leaf| {
                collect_operand_integer_variables_seen(leaf, variables, seen);
            });
        }
        PureFunctionArgument::Value(value) => {
            collect_program_value_integer_variables(value, variables, seen)
        }
        PureFunctionArgument::ArrayRef { pointer, .. } => {
            collect_program_value_integer_variables(pointer, variables, seen)
        }
    }
}

fn collect_program_value_integer_variables(
    value: &ProgramValue,
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    match value {
        ProgramValue::PointerInteger(record) => {
            collect_program_value_integer_variables(&record.numeric, variables, seen);
            collect_program_value_integer_variables(
                &ProgramValue::Pointer(*record.pointer.clone()),
                variables,
                seen,
            );
        }
        ProgramValue::Void => {}
        value @ (ProgramValue::Int8(_)
        | ProgramValue::UInt8(_)
        | ProgramValue::Int16(_)
        | ProgramValue::UInt16(_)
        | ProgramValue::Int32(_)
        | ProgramValue::UInt32(_)
        | ProgramValue::Int64(_)
        | ProgramValue::UInt64(_)
        | ProgramValue::Int128(_)
        | ProgramValue::UInt128(_)) => {
            let (_, operand) = value
                .written_integer_operand()
                .expect("retained integer operand");
            if let Some(call) = operand.counted_application() {
                collect_application_integer_variables(call.arguments(), variables, seen);
            } else {
                visit_machine_operand_carrier_leaves(operand, |leaf| {
                    collect_operand_integer_variables_seen(leaf, variables, seen);
                });
            }
        }
        ProgramValue::Bool(value) => {
            if let Some((_, condition)) = value.operand_view().boolean_conversion() {
                if !checked_collection_checkpoint() {
                    collect_stored_condition_integer_variables(&condition, variables);
                }
            } else {
                collect_bitvector_integer_variables_seen(value.old_form(), variables, seen);
            }
        }
        ProgramValue::Float32(value) => {
            collect_float_variables(
                value.root(),
                retained_folds::FoldVariableRead::IntegerFree,
                variables,
            );
        }
        ProgramValue::Float64(value) => {
            collect_float_variables(
                value.root(),
                retained_folds::FoldVariableRead::IntegerFree,
                variables,
            );
        }
        ProgramValue::Pointer(_) | ProgramValue::Parameter(_) => {}
    }
}

fn collect_algebraic_integer_variables(
    term: &AlgebraicTerm,
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    match &term.node {
        AlgebraicTermNode::Variable(_) => {}
        AlgebraicTermNode::Constructor { fields, .. } => {
            for field in fields {
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_algebraic_value_integer_variables(field, variables, seen);
            }
        }
        AlgebraicTermNode::MemoryLoad {
            point: memory,
            pointer,
        } => {
            let word = algebraic_read_word(memory, pointer, &term.algebraic_type);
            if !checked_collection_checkpoint() && !checked_collection_checkpoint() {
                collect_bitvector_integer_variables_seen(&word, variables, seen);
            }
        }
        AlgebraicTermNode::If {
            condition,
            then_term,
            else_term,
        } => {
            collect_stored_condition_integer_variables(condition, variables);
            collect_algebraic_integer_variables(then_term, variables, seen);
            collect_algebraic_integer_variables(else_term, variables, seen);
        }
        AlgebraicTermNode::Match { scrutinee, arms } => {
            collect_algebraic_integer_variables(scrutinee, variables, seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            for arm in arms {
                for binding in &arm.bindings {
                    if crate::instrumentation::checked_collection_exhausted() {
                        return;
                    }
                    collect_algebraic_value_integer_variables(binding, variables, seen);
                }
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_algebraic_integer_variables(&arm.body, variables, seen);
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
            }
        }
        AlgebraicTermNode::PureFunctionApplication { arguments, .. } => {
            for argument in arguments {
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_pure_argument_integer_variables(argument, variables, seen);
            }
        }
    }
}

fn collect_algebraic_value_integer_variables(
    value: &AlgebraicValue,
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    match value {
        AlgebraicValue::Program(value) => {
            collect_program_value_integer_variables(value, variables, seen)
        }
        AlgebraicValue::Integer(value) => {
            collect_integer_carrier_variables_seen(value, variables, seen)
        }
        AlgebraicValue::Algebraic(value) => {
            collect_algebraic_integer_variables(value, variables, seen)
        }
    }
}

fn collect_integer_variables_seen(
    term: &IntegerTerm,
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    if retained_folds::collect_native_fold_variables(
        term,
        retained_folds::FoldVariableRead::ExpressionFree,
        variables,
    ) {
        return;
    }

    crate::instrumentation::record_deterministic_work(1);
    match term {
        IntegerTerm::Constant(_) => {}
        IntegerTerm::PureFunctionApplication(application) => {
            collect_integer_call_argument_variables(application.arguments(), variables, seen)
        }
        IntegerTerm::Machine(value) => collect_machine_term_variables(
            value.operand_view_preserving_casts(),
            EXECUTION_CEILING_ONLY.with(std::cell::Cell::get),
            variables,
        ),
        IntegerTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            collect_stored_condition_bitvector_variables(condition, variables);
            collect_shared_integer_variables(then_term, variables, seen);
            collect_shared_integer_variables(else_term, variables, seen);
        }
        IntegerTerm::AlgebraicMatch { scrutinee, arms } => {
            collect_algebraic_term_bitvector_variables(scrutinee, variables);
            for arm in arms {
                collect_shared_integer_variables(&arm.body, variables, seen);
            }
        }
        IntegerTerm::Variable(variable) => {
            variables.insert(*variable);
        }
        IntegerTerm::Negate(value) => collect_shared_integer_variables(value, variables, seen),
        crate::kernel::binary_integer_term!(left, right) => {
            collect_shared_integer_variables(left, variables, seen);
            collect_shared_integer_variables(right, variables, seen);
        }
        IntegerTerm::RangeFold {
            index,
            initial,
            accumulator,
            item,
            body,
        } => {
            match index {
                crate::kernel::IntegerRangeFoldIndex::Int32 { start, end }
                | crate::kernel::IntegerRangeFoldIndex::UInt64 { start, end } => {
                    collect_integer_variables_seen(
                        &IntegerTerm::Machine(start.machine_operand().clone()),
                        variables,
                        seen,
                    );
                    collect_integer_variables_seen(
                        &IntegerTerm::Machine(end.machine_operand().clone()),
                        variables,
                        seen,
                    );
                }
                crate::kernel::IntegerRangeFoldIndex::Integer { start, end } => {
                    collect_shared_integer_variables(start, variables, seen);
                    collect_shared_integer_variables(end, variables, seen);
                }
            }
            collect_shared_integer_variables(initial, variables, seen);
            let mut body_variables = BTreeSet::new();
            collect_shared_integer_variables(body, &mut body_variables, &mut SeenTerms::default());
            body_variables.remove(accumulator);
            body_variables.remove(item);
            variables.extend(body_variables);
        }
    }
}

fn collect_integer_call_argument_variables(
    arguments: &[PureFunctionArgument],
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    for argument in arguments {
        match argument {
            PureFunctionArgument::SharedMachine(value) => {
                collect_machine_bitvector_variables(value, variables)
            }
            PureFunctionArgument::Value(value) => {
                collect_program_value_bitvector_variables(value, variables)
            }
            PureFunctionArgument::Integer(value) => {
                collect_shared_integer_variables(value, variables, seen)
            }
            PureFunctionArgument::Algebraic(value) => {
                collect_algebraic_term_bitvector_variables(value, variables)
            }
            PureFunctionArgument::ArrayRef {
                point: memory,
                pointer,
                ..
            } => {
                // The array's point names where it is read; it is no term,
                // so it contributes only its mark to a freshness ceiling.
                if let Some(point) = memory {
                    collect_read_point(&point.seen_memory(), variables);
                }
                collect_program_value_bitvector_variables(pointer, variables);
            }
        }
    }
}

/// The variables of an Integer root, read from its nodes with the native
/// walk's arms (`collect_integer_variables_seen`) and never through a native
/// reading of the root. Each node is visited once per `seen`.
fn collect_integer_root_variables(
    root: &KernelTerm,
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    if !seen.insert(SharedIntegerTerm::from_root(root.clone()).id()) {
        return;
    }
    if retained_folds::collect_integer_scope_variables(
        root,
        retained_folds::FoldVariableRead::ExpressionFree,
        variables,
    ) {
        return;
    }
    crate::instrumentation::record_deterministic_work(1);
    match root.node() {
        KernelTermNode::Variable(variable) => {
            variables.insert(*variable);
        }
        KernelTermNode::IntegerOperation { arguments, .. } => {
            for argument in arguments.iter() {
                collect_integer_root_variables(argument, variables, seen);
            }
        }
        KernelTermNode::MachineObservation { .. } => {
            let observation = root
                .exact_shared_integer_observation()
                .expect("Integer observation operand");
            collect_machine_term_variables(
                observation.operand_view_preserving_casts(),
                EXECUTION_CEILING_ONLY.with(std::cell::Cell::get),
                variables,
            );
        }
        KernelTermNode::IntegerIf {
            arguments: [guard, yes, no],
        } => {
            let condition =
                StoredConditionTerm::from_root(guard.clone()).expect("Integer conditional guard");
            collect_stored_condition_bitvector_variables(&condition, variables);
            collect_integer_root_variables(yes, variables, seen);
            collect_integer_root_variables(no, variables, seen);
        }
        KernelTermNode::Call { .. } => {
            if root.integer_application().is_some()
                && let Some(application) = root.captured_machine_application()
            {
                collect_integer_call_argument_variables(application.arguments(), variables, seen);
            }
        }
        _ => {}
    }
}

fn collect_shared_integer_variables(
    term: &SharedIntegerTerm,
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    if !seen.insert(term.id()) {
        return;
    }
    use crate::kernel::IntegerNode;
    let node = term.node();
    if let IntegerNode::Fold(_) | IntegerNode::Match(_) = node {
        assert!(retained_folds::collect_integer_scope_variables(
            term.root(),
            retained_folds::FoldVariableRead::ExpressionFree,
            variables,
        ));
        return;
    }
    crate::instrumentation::record_deterministic_work(1);
    match node {
        IntegerNode::Constant(_) => {}
        IntegerNode::Application(application) => {
            collect_integer_call_argument_variables(application.arguments(), variables, seen)
        }
        IntegerNode::Machine(value) => collect_machine_term_variables(
            value.operand_view_preserving_casts(),
            EXECUTION_CEILING_ONLY.with(std::cell::Cell::get),
            variables,
        ),
        IntegerNode::If {
            guard,
            then_term,
            else_term,
        } => {
            collect_stored_condition_bitvector_variables(
                &crate::kernel::StoredConditionTerm::from_root(guard.clone())
                    .expect("Integer conditional guard"),
                variables,
            );
            collect_shared_integer_variables(&then_term, variables, seen);
            collect_shared_integer_variables(&else_term, variables, seen);
        }
        IntegerNode::Variable(variable) => {
            variables.insert(variable);
        }
        IntegerNode::Negate(value) => collect_shared_integer_variables(&value, variables, seen),
        IntegerNode::Binary(_, left, right) => {
            collect_shared_integer_variables(&left, variables, seen);
            collect_shared_integer_variables(&right, variables, seen);
        }
        IntegerNode::Fold(_) | IntegerNode::Match(_) => unreachable!("handled above"),
    }
}

fn collect_stored_load_connection_variables(
    memory: &SharedMemory,
    pointer: &Address,
    variables: &mut BTreeSet<Variable>,
) {
    if collecting_connection_variables() {
        // A written load depends on the value at its exact address,
        // rather than every value stored in the same state.
        struct Depth(usize);
        impl Drop for Depth {
            fn drop(&mut self) {
                CONNECTION_LOAD_DEPTH.with(|depth| depth.set(self.0));
            }
        }
        let depth = CONNECTION_LOAD_DEPTH.with(std::cell::Cell::get);
        if depth < HAVOC_RANGE_HOPS {
            let _scope = Depth(depth);
            CONNECTION_LOAD_DEPTH.with(|current| current.set(depth + 1));
            crate::instrumentation::record_deterministic_work(1);
            if let Some(value) = memory.memory().cells.explicitly_stored_value(pointer) {
                collect_program_value_bitvector_variables(value, variables);
            }
        }
    }
}

/// What a read's point contributes: no variables. A connection walk and a
/// condition that defers states stop at it as they stop at a state.
/// Two counts still need what the state at the point holds, and take one
/// bound for it rather than its variables (`design/point-named-reads.md`,
/// 4g):
///
/// - an execution-variable ceiling ([`execution_variable_ceiling`]), which
///   must exceed every identity reachable through the read;
/// - the counts of a state that holds the read
///   ([`shared_memory_variable_counts`]), which carry that bound so a
///   ceiling of the outer state covers the inner one.
///
/// The bound is the point's state's own remembered ceiling, read from the
/// per-state index: it depends on the state's content alone, never on what
/// the session ran before. A read at a state whose counting is under way
/// (a state holding a read at itself) adds nothing: its variables are the
/// counts being built.
fn collect_read_point(memory: &SharedMemory, variables: &mut BTreeSet<Variable>) {
    if collecting_connection_variables() || defer_condition_state() {
        return;
    }
    if !EXECUTION_CEILING_ONLY.with(std::cell::Cell::get)
        && COUNTING_STATES.with(|states| states.borrow().is_empty())
    {
        return;
    }
    if COUNTING_STATES.with(|states| states.borrow().contains(&memory.arena_id())) {
        return;
    }
    crate::instrumentation::record_deterministic_work(1);
    variables.extend(memory_execution_variable_bound(memory, WholeCount::Charged));
}

thread_local! {
    /// The states whose counts are being built, innermost last
    /// ([`shared_memory_variable_counts`]).
    static COUNTING_STATES: std::cell::RefCell<Vec<(u32, u32)>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

pub(in crate::kernel) fn collect_machine_read_variables(
    point: &crate::kernel::ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
    variables: &mut BTreeSet<Variable>,
) {
    // A read is a leaf: its point contributes no variables of the state it
    // stands at, only its address does (`design/point-named-reads.md`, 4g).
    // The connection and framing heuristics below still look at that state.
    let memory = point.seen_memory();
    collect_read_point(&point.seen_memory(), variables);
    collect_pointer_bitvector_variables(pointer, variables);
    collect_stored_load_connection_variables(&memory, pointer, variables);
    collect_state_havoc_ranges(&memory, variables);
    if COLLECTING_HAVOC_RANGES.with(std::cell::Cell::get)
        && let Some(origin) = crate::kernel::eval::scalar_read_origin_for_cell(point, pointer, kind)
        && origin != memory
    {
        // A structural version can precede the live DAG whose changed
        // ranges the framing query needs.
        collect_state_havoc_ranges(&origin, variables);
    }
}

fn collect_machine_variable(variable: &Variable, variables: &mut BTreeSet<Variable>) {
    let newly_seen = variables.insert(*variable);
    if collecting_connection_variables() && !newly_seen {
        return;
    }
    // A load variable denotes its load, so the variables
    // of that load's address (a bound index, a loop counter) are
    // free in the term: a case split or substitution keyed on the
    // term's variables must see them. The load's point is a place, not a
    // term, and contributes none (`design/point-named-reads.md`, 4g).
    if crate::kernel::is_load_variable(variable)
        && let Some((memory, pointer)) = crate::kernel::eval::registered_load_for_variable(variable)
    {
        collect_read_point(&memory, variables);
        collect_pointer_bitvector_variables(&pointer, variables);
        collect_stored_load_connection_variables(&memory, &pointer, variables);
        collect_state_havoc_ranges(&memory, variables);
        if COLLECTING_HAVOC_RANGES.with(std::cell::Cell::get)
            && let Some((origin, _)) =
                crate::kernel::eval::registered_load_origin_point_for_variable(variable)
        {
            // The canonical state may be a jumped placeholder.
            // Frame dependencies belong to the live origin DAG.
            collect_state_havoc_ranges(&origin.seen_memory(), variables);
        }
    }
}

pub(crate) fn collect_bitvector_variables<'a>(
    operand: impl Into<MachineOperandView<'a>>,
    variables: &mut BTreeSet<Variable>,
) {
    collect_machine_term_variables(operand.into(), false, variables);
}

fn collect_written_bitvector_variables(term: &OldMachineTerm, variables: &mut BTreeSet<Variable>) {
    match term {
        OldMachineTerm::SharedLeaf(_) => {}
        OldMachineTerm::RetainedLiteral(_) => {}
        OldMachineTerm::RetainedVariable(leaf) => {
            collect_machine_variable(leaf.variable(), variables)
        }
        OldMachineTerm::FloatArithmetic(operation) => {
            for operand in operation.written_operands() {
                collect_written_bitvector_variables(operand, variables);
            }
        }
        crate::kernel::binary_machine_term!(left, right) => {
            collect_written_bitvector_variables(left, variables);
            collect_written_bitvector_variables(right, variables);
        }
        term @ (crate::kernel::OldMachineTerm::Cast { .. }
        | crate::kernel::OldMachineTerm::RetainedUnary(_)) => {
            let (_, value) = term.as_unary().expect("unary word operand");
            collect_written_bitvector_variables(value, variables);
        }
        OldMachineTerm::BoolCast { value, .. } => {
            collect_stored_condition_bitvector_variables(value, variables)
        }
        OldMachineTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            collect_boolean_bitvector_variables(condition.variable_collection_view(), variables);
            collect_written_bitvector_variables(then_term, variables);
            collect_written_bitvector_variables(else_term, variables);
        }
        OldMachineTerm::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } => {
            collect_written_bitvector_variables(start, variables);
            collect_written_bitvector_variables(end, variables);
            collect_written_bitvector_variables(initial, variables);
            let mut body_variables = BTreeSet::new();
            collect_written_bitvector_variables(body, &mut body_variables);
            body_variables.remove(accumulator);
            body_variables.remove(item);
            variables.extend(body_variables);
        }
        OldMachineTerm::PureFunctionApplication { arguments, .. } => {
            for argument in arguments {
                collect_written_bitvector_variables(argument, variables);
            }
        }
        OldMachineTerm::PureApplicationCount(application) => {
            collect_application_connection_variables(application.arguments(), variables)
        }
        OldMachineTerm::ClickFunctionApplication { arguments, .. } => {
            collect_application_connection_variables(arguments, variables)
        }
        OldMachineTerm::AlgebraicMatch {
            scrutinee, arms, ..
        } => {
            if collecting_connection_variables() {
                collect_algebraic_term_bitvector_variables(scrutinee, variables);
            }
            for arm in arms {
                collect_written_bitvector_variables(&arm.body, variables);
            }
        }
        OldMachineTerm::MemoryLoad(memory, pointer, kind) => {
            collect_machine_read_variables(memory, pointer, *kind, variables);
        }
        OldMachineTerm::IntegerAddress(pointer, _) => {
            collect_pointer_bitvector_variables(pointer, variables);
        }
        OldMachineTerm::IntegerToMachine { value, .. } => {
            let mut seen = SeenTerms::default();
            collect_shared_integer_variables(value, variables, &mut seen);
        }
    }
}

/// Variables that can be captured by a machine callback binder, including
/// arguments of opaque applications and the address of a registered read.
pub(super) fn machine_capture_variables(operand: MachineOperandView<'_>) -> BTreeSet<Variable> {
    let mut variables = BTreeSet::new();
    collect_machine_capture_variables_seen(operand, &mut variables, &mut SeenTerms::default());
    variables
}

fn collect_machine_capture_variables_seen(
    operand: MachineOperandView<'_>,
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    match operand {
        MachineOperandView::Shared(root) => {
            if let KernelTermNode::ApplicationCount(count) = root.node() {
                collect_application_capture_variables(
                    count.application.arguments(),
                    variables,
                    seen,
                );
            } else {
                variables.extend(
                    retained_folds::common_variables(
                        root,
                        retained_folds::FoldVariableRead::MachineCapture,
                        &mut Default::default(),
                    )
                    .iter()
                    .copied(),
                );
            }
        }
        MachineOperandView::Old(word) => {
            collect_bitvector_capture_variables_seen(word, variables, seen)
        }
    }
}

fn collect_machine_capture_variable(
    variable: &Variable,
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    variables.insert(*variable);
    if crate::kernel::is_load_variable(variable)
        && let Some((_, pointer)) = crate::kernel::eval::registered_load_for_variable(variable)
    {
        collect_pointer_capture_variables(&pointer, variables, seen);
    }
}

fn collect_bitvector_capture_variables_seen(
    term: &OldMachineTerm,
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    match term {
        OldMachineTerm::SharedLeaf(_) => {}
        OldMachineTerm::RetainedLiteral(_) => {}
        OldMachineTerm::RetainedVariable(leaf) => {
            collect_machine_capture_variable(leaf.variable(), variables, integer_seen);
        }
        OldMachineTerm::FloatArithmetic(operation) => {
            for operand in operation.written_operands() {
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_bitvector_capture_variables_seen(operand, variables, integer_seen);
            }
        }
        crate::kernel::binary_machine_term!(left, right) => {
            collect_bitvector_capture_variables_seen(left, variables, integer_seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_bitvector_capture_variables_seen(right, variables, integer_seen);
        }
        term @ (crate::kernel::OldMachineTerm::Cast { .. }
        | crate::kernel::OldMachineTerm::RetainedUnary(_)) => {
            let (_, value) = term.as_unary().expect("unary word operand");
            collect_bitvector_capture_variables_seen(value, variables, integer_seen)
        }
        OldMachineTerm::BoolCast { value, .. } => collect_condition_capture_variables(
            value.variable_collection_view(),
            variables,
            integer_seen,
        ),
        OldMachineTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            collect_condition_capture_variables(
                condition.variable_collection_view(),
                variables,
                integer_seen,
            );
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_bitvector_capture_variables_seen(then_term, variables, integer_seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_bitvector_capture_variables_seen(else_term, variables, integer_seen);
        }
        OldMachineTerm::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } => {
            collect_bitvector_capture_variables_seen(start, variables, integer_seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_bitvector_capture_variables_seen(end, variables, integer_seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_bitvector_capture_variables_seen(initial, variables, integer_seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            let mut body_variables = BTreeSet::new();
            collect_bitvector_capture_variables_seen(
                body,
                &mut body_variables,
                &mut SeenTerms::default(),
            );
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            body_variables.remove(accumulator);
            body_variables.remove(item);
            variables.extend(body_variables);
        }
        OldMachineTerm::PureFunctionApplication { arguments, .. } => {
            for argument in arguments {
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_bitvector_capture_variables_seen(argument, variables, integer_seen);
            }
        }
        OldMachineTerm::PureApplicationCount(application) => {
            collect_application_capture_variables(application.arguments(), variables, integer_seen)
        }
        OldMachineTerm::ClickFunctionApplication { arguments, .. } => {
            collect_application_capture_variables(arguments, variables, integer_seen)
        }
        OldMachineTerm::AlgebraicMatch { scrutinee, arms } => {
            collect_capture_variables_in_algebraic_term(scrutinee, variables, integer_seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            for arm in arms {
                for binding in &arm.bindings {
                    if crate::instrumentation::checked_collection_exhausted() {
                        return;
                    }
                    collect_capture_variables_in_algebraic_value(binding, variables, integer_seen);
                }
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_bitvector_capture_variables_seen(&arm.body, variables, integer_seen);
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
            }
        }
        OldMachineTerm::MemoryLoad(_, pointer, _) => {
            collect_pointer_capture_variables(pointer.address(), variables, integer_seen)
        }
        OldMachineTerm::IntegerAddress(pointer, _) => {
            collect_pointer_capture_variables(pointer, variables, integer_seen)
        }
        OldMachineTerm::IntegerToMachine { value, .. } => {
            collect_shared_integer_bitvector_capture_variables(value, variables, integer_seen)
        }
    }
}

/// The address-base and bitvector variables a proposition captures,
/// including the pointers inside pure-function arguments, which the plain
/// bitvector collection does not descend into. Conditions and their
/// connectives are traversed with the capture walk; any other proposition
/// shape falls back to [`collect_proposition_bitvector_variables`].
pub(in crate::kernel) fn collect_proposition_capture_variables(
    proposition: &Proposition,
    variables: &mut BTreeSet<Variable>,
) {
    let mut integer_seen = SeenTerms::default();
    let mut condition_summaries = Default::default();
    let mut pending = vec![proposition];
    while let Some(proposition) = pending.pop() {
        match proposition {
            Proposition::ConditionIs(condition, _) => {
                if let Some(root) = condition.root() {
                    variables.extend(
                        retained_folds::common_variables(
                            root,
                            retained_folds::FoldVariableRead::MachineCapture,
                            &mut condition_summaries,
                        )
                        .iter()
                        .copied(),
                    );
                } else {
                    collect_condition_capture_variables(
                        condition.variable_collection_view(),
                        variables,
                        &mut integer_seen,
                    );
                }
            }
            Proposition::And(left, right)
            | Proposition::Or(left, right)
            | Proposition::Implies(left, right) => {
                pending.push(right);
                pending.push(left);
            }
            Proposition::Not(body) => pending.push(body),
            proposition => collect_proposition_bitvector_variables(proposition, variables),
        }
    }
}

pub(super) enum ConditionInput<'a> {
    Variable(Variable),
    IntegerOperands([&'a SharedIntegerTerm; 2]),
    MachineOperands([MachineOperandView<'a>; 2]),
    PointerEquality(&'a KernelTerm),
    FloatOperand(&'a OldMachineTerm),
    AlgebraicOperand(&'a AlgebraicTerm),
    Argument(&'a PureFunctionArgument),
}

/// Visit each logical node under the checked collection budget. Keep argument
/// descriptors intact for the capture, binder and scope readers.
pub(super) fn visit_checked_condition_inputs(
    view: BooleanOperandView<'_>,
    mut visit: impl FnMut(ConditionInput<'_>),
) -> bool {
    let enter = || {
        if checked_collection_checkpoint() {
            Err(())
        } else {
            Ok(())
        }
    };
    let mut read = |leaf: BooleanOperandView<'_>| {
        if leaf.constant().is_some() {
            return Ok(());
        }
        if let Some(call) = leaf.written_call() {
            for argument in call.arguments() {
                if crate::instrumentation::checked_collection_exhausted() {
                    return Err(());
                }
                visit(ConditionInput::Argument(argument));
            }
        } else if let Some(variable) = leaf.variable() {
            visit(ConditionInput::Variable(*variable));
        } else if let BooleanOperandView::Shared(root) = leaf
            && let Some((_, operands)) =
                crate::kernel::machine_integer::comparison::integer_comparison_field(root)
        {
            visit(ConditionInput::IntegerOperands(operands.each_ref()));
        } else if let (BooleanOperandView::Shared(_), Some((_, operands))) =
            (leaf, leaf.machine_arguments())
        {
            visit(ConditionInput::MachineOperands(operands));
        } else if let Some(root) = pointer_equality_root(leaf) {
            visit(ConditionInput::PointerEquality(root));
            if crate::instrumentation::checked_collection_exhausted() {
                return Err(());
            }
        } else if let Some(predicate) = leaf.float_predicate() {
            for operand in predicate.operands() {
                if crate::instrumentation::checked_collection_exhausted() {
                    return Err(());
                }
                visit(ConditionInput::FloatOperand(
                    operand.written_operand().expect("float operand"),
                ));
            }
        } else if let Some(sides) = leaf.written_algebraic_equality() {
            for side in sides {
                if crate::instrumentation::checked_collection_exhausted() {
                    return Err(());
                }
                visit(ConditionInput::AlgebraicOperand(side));
            }
        }
        Ok(())
    };
    if view.is_bool_value_form() {
        view.try_visit_dependency_leaves(enter, read).is_ok()
    } else {
        enter().and_then(|()| read(view)).is_ok()
    }
}

fn collect_condition_capture_variables(
    view: BooleanOperandView<'_>,
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    visit_checked_condition_inputs(view, |input| match input {
        ConditionInput::Variable(variable) => {
            variables.insert(variable);
        }
        ConditionInput::IntegerOperands(operands) => {
            collect_integer_comparison_capture_variables(operands, variables, integer_seen)
        }
        ConditionInput::MachineOperands(operands) => {
            collect_machine_predicate_capture_variables(operands, variables, integer_seen);
        }
        ConditionInput::PointerEquality(root) => {
            retained_pointers::collect_equality_capture_variables(root, variables, integer_seen)
        }
        ConditionInput::FloatOperand(value) => {
            collect_bitvector_capture_variables_seen(value, variables, integer_seen)
        }
        ConditionInput::AlgebraicOperand(value) => {
            collect_capture_variables_in_algebraic_term(value, variables, integer_seen)
        }
        ConditionInput::Argument(value) => {
            collect_capture_variables_in_pure_argument(value, variables, integer_seen)
        }
    });
}

fn collect_integer_comparison_capture_variables(
    [left, right]: [&SharedIntegerTerm; 2],
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    collect_shared_integer_bitvector_capture_variables(left, variables, integer_seen);
    if crate::instrumentation::checked_collection_exhausted() {
        return;
    }
    collect_shared_integer_bitvector_capture_variables(right, variables, integer_seen);
}

fn collect_machine_predicate_capture_variables(
    operands: [MachineOperandView<'_>; 2],
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    let mut summaries = Default::default();
    for operand in operands {
        match operand {
            MachineOperandView::Old(word) => {
                collect_bitvector_capture_variables_seen(word, variables, integer_seen)
            }
            MachineOperandView::Shared(root) => variables.extend(
                retained_folds::common_variables(
                    root,
                    retained_folds::FoldVariableRead::MachineCapture,
                    &mut summaries,
                )
                .iter()
                .copied(),
            ),
        }
        if crate::instrumentation::checked_collection_exhausted() {
            return;
        }
    }
}

fn collect_pointer_offset_capture_variables(
    offset: &AddressOffset,
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    match offset.view() {
        OffsetView::Constant(_) | OffsetView::Variable(_) => {}
        OffsetView::Add(left, right) => {
            collect_pointer_offset_capture_variables(left, variables, integer_seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_pointer_offset_capture_variables(right, variables, integer_seen);
        }
        OffsetView::Int32Scaled { index, .. } | OffsetView::Int64Scaled { index, .. } => {
            collect_machine_operand_capture_variables(
                index.operand_view_preserving_casts(),
                variables,
                integer_seen,
            );
        }
    }
}

fn collect_machine_operand_capture_variables(
    operand: MachineOperandView<'_>,
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    let root = match operand {
        MachineOperandView::Old(word) => {
            return collect_bitvector_capture_variables_seen(word, variables, integer_seen);
        }
        MachineOperandView::Shared(root) => root,
    };
    if let Some(leaves) =
        shared_machine_conversion_leaves(root, || !checked_collection_checkpoint())
    {
        for (_, leaf) in leaves.iter() {
            let operand = MachineOperandView::Shared(leaf);
            if let Some((_, integer)) = operand.stored_integer_conversion() {
                collect_shared_integer_bitvector_capture_variables(
                    &integer,
                    variables,
                    integer_seen,
                );
            } else if let Some((_, guard)) = operand.boolean_conversion() {
                collect_condition_capture_variables(
                    guard.variable_collection_view(),
                    variables,
                    integer_seen,
                );
            } else if let KernelTermNode::Match(fold) = leaf.node() {
                retained_matches::collect_match_variables(
                    fold,
                    retained_folds::FoldVariableRead::MachineCapture,
                    variables,
                );
            } else if let KernelTermNode::Fold(fold) = leaf.node() {
                retained_folds::collect_fold_variables(
                    fold,
                    retained_folds::FoldVariableRead::MachineCapture,
                    variables,
                );
            } else if matches!(leaf.node(), KernelTermNode::FloatConvert { .. }) {
                variables.extend(
                    retained_folds::common_variables(
                        leaf,
                        retained_folds::FoldVariableRead::MachineCapture,
                        &mut Default::default(),
                    )
                    .iter()
                    .copied(),
                );
            } else if let Some(word) = leaf.retained_machine_input() {
                collect_bitvector_capture_variables_seen(word, variables, integer_seen);
            } else {
                let leaf = conversion_leaf(leaf).expect("conversion leaf");
                if checked_collection_checkpoint() {
                    continue;
                }
                match &leaf {
                    ConversionLeaf::Address(pointer) => {
                        collect_pointer_capture_variables(pointer, variables, integer_seen)
                    }
                    _ => collect_application_capture_variables(
                        leaf.arguments().expect("application"),
                        variables,
                        integer_seen,
                    ),
                }
            }
        }
    }
    if let Some(reads) = shared_machine_read_leaves(root, || !checked_collection_checkpoint()) {
        for (_, read) in reads.iter() {
            let (_, pointer, _) = MachineOperandView::Shared(read).read().expect("read leaf");
            collect_pointer_capture_variables(pointer, variables, integer_seen);
        }
    }
    if let Some(written) =
        shared_machine_syntax_variables(root, || !checked_collection_checkpoint())
    {
        for variable in written.iter() {
            if checked_collection_checkpoint() {
                return;
            }
            // A registered load's pointer can capture the binder.
            // Keep the ordinary leaf rule after traversing the DAG.
            collect_bitvector_capture_variables_seen(
                &OldMachineTerm::var(*variable),
                variables,
                integer_seen,
            );
        }
    }
}

fn collect_address_base_capture_variables(
    base: &AddressBase,
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    match base {
        AddressBase::PureFunctionApplication(application) => {
            if integer_seen.pointers.insert(application.id()) {
                for argument in application.arguments() {
                    collect_capture_variables_in_pure_argument(argument, variables, integer_seen);
                }
            }
        }
        AddressBase::Symbolic(variable)
        | AddressBase::FunctionSymbolic(variable)
        | AddressBase::ExternalObject(variable) => {
            variables.insert(*variable);
        }
        AddressBase::ContractResult | AddressBase::ContractException | AddressBase::AggregateReturn { .. } | AddressBase::StaticObject { .. } | AddressBase::AutomaticLocal { .. } | AddressBase::ReferenceCarrier { .. } | AddressBase::Concrete(_)
        | AddressBase::StringLiteral { .. }
        | AddressBase::Function(_)
        | AddressBase::ExternalArgument
        // The identity is opaque here, like a scalar load name. The equality
        // graph separately indexes its defining address exactly once.
        | AddressBase::Load(_)
        | AddressBase::SliceData(_)
        | AddressBase::Heap(_)
        | AddressBase::Temporary(_) => {}
    }
}

fn collect_pointer_capture_variables(
    pointer: &Address,
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    collect_address_base_capture_variables(&pointer.base, variables, integer_seen);
    if crate::instrumentation::checked_collection_exhausted() {
        return;
    }
    collect_pointer_offset_capture_variables(&pointer.offset, variables, integer_seen);
}

fn collect_capture_variables_in_program_value(
    value: &ProgramValue,
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    match value {
        ProgramValue::PointerInteger(record) => {
            collect_capture_variables_in_program_value(&record.numeric, variables, integer_seen);
            collect_capture_variables_in_program_value(
                &ProgramValue::Pointer(*record.pointer.clone()),
                variables,
                integer_seen,
            );
        }
        ProgramValue::Parameter(term) => {
            collect_capture_variables_in_algebraic_term(term, variables, integer_seen)
        }
        ProgramValue::Void => {}
        value @ (ProgramValue::Int8(_)
        | ProgramValue::UInt8(_)
        | ProgramValue::Int16(_)
        | ProgramValue::UInt16(_)
        | ProgramValue::Int32(_)
        | ProgramValue::UInt32(_)
        | ProgramValue::Int64(_)
        | ProgramValue::UInt64(_)
        | ProgramValue::Int128(_)
        | ProgramValue::UInt128(_)) => {
            let (_, operand) = value
                .written_integer_operand()
                .expect("retained integer operand");
            collect_machine_capture_variables_seen(operand, variables, integer_seen)
        }
        ProgramValue::Bool(bits) => {
            if let Some((_, condition)) = bits.operand_view().boolean_conversion() {
                if !checked_collection_checkpoint() {
                    collect_condition_capture_variables(
                        condition.variable_collection_view(),
                        variables,
                        integer_seen,
                    );
                }
            } else {
                collect_bitvector_capture_variables_seen(bits.old_form(), variables, integer_seen);
            }
        }
        ProgramValue::Float32(bits) => {
            collect_float_variables(
                bits.root(),
                retained_folds::FoldVariableRead::MachineCapture,
                variables,
            );
        }
        ProgramValue::Float64(bits) => {
            collect_float_variables(
                bits.root(),
                retained_folds::FoldVariableRead::MachineCapture,
                variables,
            );
        }
        ProgramValue::Pointer(pointer) => {
            for address in pointer.pointers() {
                collect_pointer_capture_variables(address, variables, integer_seen);
            }
            for count in pointer.metadata_operands() {
                collect_machine_capture_variables_seen(count, variables, integer_seen);
            }
        }
    }
}

pub(super) fn application_arguments_exclude_variable(
    application: &SharedPureApplication,
    from: Variable,
) -> bool {
    let mut seen = SeenTerms::default();
    let mut variables = BTreeSet::new();
    for argument in application.arguments() {
        collect_capture_variables_in_pure_argument(argument, &mut variables, &mut seen);
        if variables.contains(&from) || crate::instrumentation::checked_collection_exhausted() {
            return false;
        }
    }
    true
}

fn collect_capture_variables_in_pure_argument(
    argument: &PureFunctionArgument,
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    match argument {
        PureFunctionArgument::SharedMachine(value) => {
            collect_integer_bitvector_capture_variables(
                &IntegerTerm::Machine(value.clone()),
                variables,
                integer_seen,
            );
        }
        PureFunctionArgument::Value(value) => {
            collect_capture_variables_in_program_value(value, variables, integer_seen)
        }
        PureFunctionArgument::Integer(value) => {
            collect_shared_integer_bitvector_capture_variables(value, variables, integer_seen)
        }
        PureFunctionArgument::Algebraic(value) => {
            collect_capture_variables_in_algebraic_term(value, variables, integer_seen)
        }
        PureFunctionArgument::ArrayRef { pointer, .. } => {
            collect_capture_variables_in_program_value(pointer, variables, integer_seen)
        }
    }
}

fn collect_capture_variables_in_algebraic_term(
    term: &AlgebraicTerm,
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    match &term.node {
        AlgebraicTermNode::Variable(_) => {}
        AlgebraicTermNode::Constructor { fields, .. } => {
            for field in fields {
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_capture_variables_in_algebraic_value(field, variables, integer_seen);
            }
        }
        AlgebraicTermNode::MemoryLoad {
            point: memory,
            pointer,
        } => {
            let word = algebraic_read_word(memory, pointer, &term.algebraic_type);
            if !checked_collection_checkpoint() && !checked_collection_checkpoint() {
                collect_bitvector_capture_variables_seen(&word, variables, integer_seen);
            }
        }
        AlgebraicTermNode::If {
            condition,
            then_term,
            else_term,
        } => {
            collect_condition_capture_variables(
                condition.variable_collection_view(),
                variables,
                integer_seen,
            );
            collect_capture_variables_in_algebraic_term(then_term, variables, integer_seen);
            collect_capture_variables_in_algebraic_term(else_term, variables, integer_seen);
        }
        AlgebraicTermNode::Match { scrutinee, arms } => {
            collect_capture_variables_in_algebraic_term(scrutinee, variables, integer_seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            for arm in arms {
                for binding in &arm.bindings {
                    if crate::instrumentation::checked_collection_exhausted() {
                        return;
                    }
                    collect_capture_variables_in_algebraic_value(binding, variables, integer_seen);
                }
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_capture_variables_in_algebraic_term(&arm.body, variables, integer_seen);
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
            }
        }
        AlgebraicTermNode::PureFunctionApplication { arguments, .. } => {
            for argument in arguments {
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_capture_variables_in_pure_argument(argument, variables, integer_seen);
            }
        }
    }
}

fn collect_capture_variables_in_algebraic_value(
    value: &AlgebraicValue,
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    match value {
        AlgebraicValue::Program(value) => {
            collect_capture_variables_in_program_value(value, variables, integer_seen)
        }
        AlgebraicValue::Integer(value) => {
            collect_integer_bitvector_capture_variables(value, variables, integer_seen)
        }
        AlgebraicValue::Algebraic(value) => {
            collect_capture_variables_in_algebraic_term(value, variables, integer_seen)
        }
    }
}

fn collect_shared_integer_bitvector_capture_variables(
    term: &SharedIntegerTerm,
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    if crate::instrumentation::checked_collection_exhausted() {
        return;
    }
    if integer_seen.insert(term.id()) {
        collect_integer_bitvector_capture_variables(term.as_ref(), variables, integer_seen);
    }
}

fn collect_integer_bitvector_capture_variables(
    term: &IntegerTerm,
    variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    if retained_folds::collect_native_fold_variables(
        term,
        retained_folds::FoldVariableRead::MachineCapture,
        variables,
    ) {
        return;
    }

    if checked_collection_checkpoint() {
        return;
    }
    match term {
        IntegerTerm::Constant(_) | IntegerTerm::Variable(_) => {}
        IntegerTerm::Machine(value) => collect_machine_operand_capture_variables(
            value.operand_view_preserving_casts(),
            variables,
            integer_seen,
        ),
        IntegerTerm::PureFunctionApplication(application) => {
            for argument in application.arguments() {
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_capture_variables_in_pure_argument(argument, variables, integer_seen);
            }
        }
        IntegerTerm::Negate(value) => {
            collect_shared_integer_bitvector_capture_variables(value, variables, integer_seen)
        }
        crate::kernel::binary_integer_term!(left, right) => {
            collect_shared_integer_bitvector_capture_variables(left, variables, integer_seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_shared_integer_bitvector_capture_variables(right, variables, integer_seen);
        }
        IntegerTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            collect_condition_capture_variables(
                condition.variable_collection_view(),
                variables,
                integer_seen,
            );
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_shared_integer_bitvector_capture_variables(then_term, variables, integer_seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_shared_integer_bitvector_capture_variables(else_term, variables, integer_seen);
        }
        IntegerTerm::AlgebraicMatch { scrutinee, arms } => {
            collect_capture_variables_in_algebraic_term(scrutinee, variables, integer_seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            for arm in arms {
                for binding in &arm.bindings {
                    if crate::instrumentation::checked_collection_exhausted() {
                        return;
                    }
                    collect_capture_variables_in_algebraic_value(binding, variables, integer_seen);
                }
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_shared_integer_bitvector_capture_variables(
                    &arm.body,
                    variables,
                    integer_seen,
                );
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
            }
        }
        IntegerTerm::RangeFold {
            index,
            initial,
            item,
            body,
            ..
        } => {
            match index {
                IntegerRangeFoldIndex::Int32 { start, end }
                | IntegerRangeFoldIndex::UInt64 { start, end } => {
                    collect_integer_bitvector_capture_variables(
                        &IntegerTerm::Machine(start.machine_operand().clone()),
                        variables,
                        integer_seen,
                    );
                    if crate::instrumentation::checked_collection_exhausted() {
                        return;
                    }
                    collect_integer_bitvector_capture_variables(
                        &IntegerTerm::Machine(end.machine_operand().clone()),
                        variables,
                        integer_seen,
                    );
                }
                IntegerRangeFoldIndex::Integer { start, end } => {
                    collect_shared_integer_bitvector_capture_variables(
                        start,
                        variables,
                        integer_seen,
                    );
                    if crate::instrumentation::checked_collection_exhausted() {
                        return;
                    }
                    collect_shared_integer_bitvector_capture_variables(
                        end,
                        variables,
                        integer_seen,
                    );
                }
            }
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_shared_integer_bitvector_capture_variables(initial, variables, integer_seen);
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            if index.machine_item_type().is_some() {
                let mut body_variables = BTreeSet::new();
                collect_shared_integer_bitvector_capture_variables(
                    body,
                    &mut body_variables,
                    &mut SeenTerms::default(),
                );
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                body_variables.remove(item);
                variables.extend(body_variables);
            } else {
                collect_shared_integer_bitvector_capture_variables(body, variables, integer_seen);
            }
        }
    }
}

/// Collect C-carrier variables nested in an Integer term without descending
/// into memory states.  Machine conversions and opaque pure arguments are
/// part of the lexical expression and therefore remain visible to capture
/// analysis.
pub(crate) fn collect_integer_capture_bitvector_variables(
    term: &IntegerTerm,
    variables: &mut BTreeSet<Variable>,
) {
    let mut integer_seen = SeenTerms::default();
    collect_integer_bitvector_capture_variables(term, variables, &mut integer_seen);
}

/// The carrier-separated free-variable summary used by capture-avoiding
/// Integer rewrites.  `max` includes both free variables and nested fold
/// binders, so a fresh binder cannot collide with a name that is protected
/// deeper in the same DAG.
#[derive(Clone, Debug, Default)]
struct IntegerScopeSummary {
    max: u64,
}

impl IntegerScopeSummary {
    fn merge(&mut self, other: Self) {
        self.max = self.max.max(other.max);
    }

    fn integer_variable(variable: Variable) -> Self {
        Self { max: variable.0 }
    }

    fn bitvector_variable(variable: Variable) -> Self {
        Self { max: variable.0 }
    }

    fn reserve(&mut self, variable: Variable) {
        self.max = self.max.max(variable.0);
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum ScopeNode {
    Integer(u64),
    MachineMatch(u64),
}

type ScopeSummaries = HashMap<ScopeNode, IntegerScopeSummary>;

/// The maxima needed for freshening folds, memoized across the selected
/// body and its nested folds. Native input leaves retain their own identities.
#[derive(Default)]
pub(crate) struct RetainedIntegerScopeSummaries {
    retained: HashMap<u64, IntegerScopeSummary>,
    native: ScopeSummaries,
}

impl RetainedIntegerScopeSummaries {
    pub(crate) fn maximum(&mut self, root: &KernelTerm) -> Option<u64> {
        use KernelTermNode as Node;
        let mut pending = vec![(root, false)];
        let mut export = KernelTermExport::default();
        while let Some((term, finish)) = pending.pop() {
            if checked_collection_checkpoint() {
                return None;
            }
            if self.retained.contains_key(&term.id()) {
                continue;
            }

            let children = match term.node() {
                Node::IntegerOperation { .. }
                | Node::IntegerIf { .. }
                | Node::IntegerCompare { .. }
                | Node::BoolIf { .. }
                | Node::BoolEqual { .. }
                | Node::Call { .. }
                    if matches!(term.ty(), KernelType::Integer | KernelType::Bool) =>
                {
                    Some(term.children())
                }
                Node::Fold(fold) if term.ty() == &KernelType::Integer => match fold.index {
                    KernelFoldIndex::Integer => Some(fold.arguments.as_slice()),
                    KernelFoldIndex::Int32 | KernelFoldIndex::UInt64 => Some(&fold.arguments[2..]),
                },
                Node::Match(_) if term.ty() == &KernelType::Integer => Some(term.children()),
                _ => None,
            };
            let declarations = match term.node() {
                Node::Match(matched) if term.ty() == &KernelType::Integer => {
                    matched.arms.as_slice()
                }
                _ => &[],
            };
            let bindings = || declarations.iter().flat_map(|arm| &arm.bindings);
            let operands = || children.into_iter().flatten().chain(bindings());
            if !finish && children.is_some() {
                pending.push((term, true));
                pending.extend(operands().rev().map(|child| (child, false)));
                continue;
            }

            let mut summary = match term.node() {
                Node::IntegerLiteral(_) | Node::BoolLiteral(_) => IntegerScopeSummary::default(),
                Node::Variable(variable)
                    if matches!(term.ty(), KernelType::Integer | KernelType::Bool) =>
                {
                    IntegerScopeSummary::integer_variable(*variable)
                }
                Node::MemoryLoad { .. }
                    if let Some((_, address, _)) =
                        MachineOperandView::Shared(term).written_read_parts() =>
                {
                    collect_pointer_scope_summary(address, &mut self.native)
                }
                Node::MachineObservation { format, operand } => {
                    if let Some(machine) =
                        SharedMachineIntegerTerm::from_shared(*format, operand.clone())
                    {
                        collect_machine_scope_summary(&machine, &mut self.native)
                    } else {
                        collect_bitvector_scope_summary(
                            &KernelTermExport::machine(operand).ok()?,
                            &mut self.native,
                        )
                    }
                }
                Node::Fold(fold) if term.ty() == &KernelType::Integer => {
                    let mut summary = IntegerScopeSummary::default();
                    summary.reserve(fold.accumulator);
                    summary.reserve(fold.item);
                    if fold.index != KernelFoldIndex::Integer {
                        for endpoint in &fold.arguments[..2] {
                            let operand =
                                SharedIntegerRangeEndpoint::from_shared(endpoint.clone())?;
                            summary.merge(collect_machine_scope_summary(
                                operand.machine_operand(),
                                &mut self.native,
                            ));
                        }
                    }
                    summary
                }
                Node::MachineObservationInput { .. }
                | Node::ApplicationCount(_)
                | Node::WrittenMachine(_) => collect_bitvector_scope_summary(
                    term.retained_machine_input()?,
                    &mut self.native,
                ),
                Node::ImportedScalar(input) => {
                    collect_bitvector_scope_summary(input.value(), &mut self.native)
                }
                Node::NativeDescriptor(_) | Node::ObservedArgument(_) | Node::CallArgument(_) => {
                    collect_scope_summary_in_argument(term.written_argument()?, &mut self.native)
                }
                _ if children.is_some() => IntegerScopeSummary::default(),
                // Existing native readers preserve the scope of C pointer
                // metadata, registered loads and mixed algebraic arguments.
                _ if term.ty() == &KernelType::Bool => collect_condition_scope_summary(
                    BooleanOperandView::Shared(term),
                    &mut self.native,
                ),
                _ => collect_scope_summary_in_argument(
                    &export.argument(term).ok()?,
                    &mut self.native,
                ),
            };
            for child in operands() {
                if checked_collection_checkpoint() {
                    return None;
                }
                summary.merge(self.retained[&child.id()].clone());
            }
            if crate::instrumentation::checked_collection_exhausted() {
                return None;
            }
            self.retained.insert(term.id(), summary);
        }
        Some(self.retained[&root.id()].max)
    }
}

fn collect_integer_scope_summary_shared(
    term: &SharedIntegerTerm,
    summaries: &mut ScopeSummaries,
) -> IntegerScopeSummary {
    if crate::instrumentation::checked_collection_exhausted() {
        return IntegerScopeSummary::default();
    }
    if let Some(summary) = summaries.get(&ScopeNode::Integer(term.id())) {
        return summary.clone();
    }
    let summary = collect_integer_scope_summary(term.as_ref(), summaries);
    summaries.insert(ScopeNode::Integer(term.id()), summary.clone());
    summary
}

fn collect_machine_scope_summary(
    machine: &SharedMachineIntegerTerm,
    summaries: &mut ScopeSummaries,
) -> IntegerScopeSummary {
    collect_machine_operand_scope_summary(machine.operand_view_preserving_casts(), summaries)
}

fn collect_machine_operand_scope_summary(
    operand: MachineOperandView<'_>,
    summaries: &mut ScopeSummaries,
) -> IntegerScopeSummary {
    let MachineOperandView::Shared(root) = operand else {
        let MachineOperandView::Old(term) = operand else {
            unreachable!()
        };
        return collect_bitvector_scope_summary(term, summaries);
    };
    if let Some(variable) = operand.variable() {
        return collect_bitvector_scope_summary(&OldMachineTerm::var(*variable), summaries);
    }
    if let Some((_, pointer, _)) = operand.read() {
        return collect_pointer_scope_summary(pointer, summaries);
    }
    if operand.literal().is_some() {
        return IntegerScopeSummary::default();
    }
    if let Some(summary) = scoped_leaf_summary(operand, summaries) {
        return summary;
    }
    if let Some(summary) = conversion_leaf_scope_summary(root, summaries) {
        return summary;
    }
    if let KernelTermNode::Fold(fold) = root.node() {
        return collect_fold_scope_summary(fold, summaries);
    }
    if matches!(root.node(), KernelTermNode::FloatConvert { .. }) {
        return collect_bitvector_scope_summary(
            &KernelTermExport::machine(root).expect("float conversion"),
            summaries,
        );
    }
    let mut summary = IntegerScopeSummary::default();
    if let Some(leaves) =
        shared_machine_conversion_leaves(root, || !checked_collection_checkpoint())
    {
        for (_, leaf) in leaves.iter() {
            if checked_collection_checkpoint() {
                return IntegerScopeSummary::default();
            }
            summary.merge(
                if let Some(summary) =
                    scoped_leaf_summary(MachineOperandView::Shared(leaf), summaries)
                {
                    summary
                } else if let KernelTermNode::Fold(fold) = leaf.node() {
                    collect_fold_scope_summary(fold, summaries)
                } else if matches!(leaf.node(), KernelTermNode::FloatConvert { .. }) {
                    collect_bitvector_scope_summary(
                        &KernelTermExport::machine(leaf).expect("float conversion"),
                        summaries,
                    )
                } else {
                    conversion_leaf_scope_summary(leaf, summaries).expect("conversion leaf")
                },
            );
        }
    }
    if let Some(reads) = shared_machine_read_leaves(root, || !checked_collection_checkpoint()) {
        for (_, read) in reads.iter() {
            let (_, pointer, _) = MachineOperandView::Shared(read).read().expect("read leaf");
            summary.merge(collect_pointer_scope_summary(pointer, summaries));
        }
    }
    if let Some(written) =
        shared_machine_syntax_variables(root, || !checked_collection_checkpoint())
    {
        // The caller needs one maximum, not every arithmetic variable. Growing
        // prefixes must not repeatedly enumerate their complete variable sets.
        // The greatest ordinary variable: the fresh variables this maximum
        // keeps clear of are ordinary, and other origins sort after them.
        if let Some(variable) = written.get_less_than(&Variable::FIRST_NON_ORDINARY) {
            summary.reserve(*variable);
        }
        let range = crate::kernel::eval::LOAD_VARIABLE_RANGE;
        let mut previous = Variable(range.start - 1);
        while let Some(variable) = written.get_greater_than(&previous) {
            if !crate::kernel::eval::is_load_variable(variable) || checked_collection_checkpoint() {
                break;
            }
            summary.merge(collect_bitvector_scope_summary(
                &OldMachineTerm::var(*variable),
                summaries,
            ));
            previous = *variable;
        }
    }
    summary
}

/// The summary of a conversion leaf, read from its own node rather than
/// from a compatibility machine term.
fn conversion_leaf_scope_summary(
    root: &KernelTerm,
    summaries: &mut ScopeSummaries,
) -> Option<IntegerScopeSummary> {
    Some(match root.node() {
        KernelTermNode::ApplicationCount(count) => {
            collect_application_scope_summary(count.application.arguments(), summaries)
        }
        KernelTermNode::IntegerAddress { address, .. } => collect_pointer_scope_summary(
            address.written().expect("address observation"),
            summaries,
        ),
        KernelTermNode::Call { arguments, .. }
            if matches!(root.ty(), crate::kernel::KernelType::Program(ty)
                if MachineIntegerType::from_program_type(*ty).is_some()) =>
        {
            collect_application_scope_summary(
                &KernelTermExport::default().machine_call_arguments(arguments),
                summaries,
            )
        }
        KernelTermNode::BoolCast { operand, .. } => collect_condition_scope_summary(
            StoredConditionTerm::from_root(operand.clone())
                .expect("Boolean cast")
                .variable_collection_view(),
            summaries,
        ),
        KernelTermNode::IntegerToMachine { operand, .. } => collect_integer_scope_summary_shared(
            &KernelTermExport::default()
                .integer(operand)
                .expect("Integer conversion operand"),
            summaries,
        ),
        _ => {
            return root
                .retained_machine_input()
                .map(|word| collect_bitvector_scope_summary(word, summaries));
        }
    })
}

fn scoped_leaf_summary(
    operand: MachineOperandView<'_>,
    summaries: &mut ScopeSummaries,
) -> Option<IntegerScopeSummary> {
    if let Some(application) = operand.counted_application() {
        return Some(collect_application_scope_summary(
            application.arguments(),
            summaries,
        ));
    }
    if let MachineOperandView::Shared(root) = operand
        && let KernelTermNode::Match(matched) = root.node()
    {
        let key = ScopeNode::MachineMatch(root.id());
        if let Some(summary) = summaries.get(&key) {
            return Some(summary.clone());
        }
        let summary = retained_matches::machine_scope_summary(matched, summaries);
        if !crate::instrumentation::checked_collection_exhausted() {
            summaries.insert(key, summary.clone());
        }
        return Some(summary);
    }
    if let Some((_, value)) = operand.stored_integer_conversion() {
        return Some(collect_integer_scope_summary_shared(&value, summaries));
    }
    let (_, guard) = operand.boolean_conversion()?;
    Some(collect_condition_scope_summary(
        guard.variable_collection_view(),
        summaries,
    ))
}

fn collect_fold_scope_summary(
    fold: &KernelFold,
    summaries: &mut ScopeSummaries,
) -> IntegerScopeSummary {
    let mut result = IntegerScopeSummary::default();
    for child in &fold.arguments {
        let value = SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, child.clone())
            .expect("machine fold operand");
        result.merge(collect_machine_scope_summary(&value, summaries));
    }
    result.reserve(fold.accumulator);
    result.reserve(fold.item);
    result
}

fn collect_integer_scope_summary(
    term: &IntegerTerm,
    summaries: &mut ScopeSummaries,
) -> IntegerScopeSummary {
    if checked_collection_checkpoint() {
        return IntegerScopeSummary::default();
    }
    match term {
        IntegerTerm::Constant(_) => IntegerScopeSummary::default(),
        IntegerTerm::Variable(variable) => IntegerScopeSummary::integer_variable(*variable),
        IntegerTerm::Machine(value) => collect_machine_scope_summary(value, summaries),
        IntegerTerm::Negate(value) => collect_integer_scope_summary_shared(value, summaries),
        crate::kernel::binary_integer_term!(left, right) => {
            let mut summary = collect_integer_scope_summary_shared(left, summaries);
            if crate::instrumentation::checked_collection_exhausted() {
                return IntegerScopeSummary::default();
            }
            summary.merge(collect_integer_scope_summary_shared(right, summaries));
            summary
        }
        IntegerTerm::PureFunctionApplication(application) => {
            let mut summary = IntegerScopeSummary::default();
            for argument in application.arguments() {
                if crate::instrumentation::checked_collection_exhausted() {
                    return IntegerScopeSummary::default();
                }
                summary.merge(collect_scope_summary_in_argument(argument, summaries));
            }
            summary
        }
        IntegerTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            let mut summary =
                collect_condition_scope_summary(condition.variable_collection_view(), summaries);
            summary.merge(collect_integer_scope_summary_shared(then_term, summaries));
            summary.merge(collect_integer_scope_summary_shared(else_term, summaries));
            summary
        }
        IntegerTerm::AlgebraicMatch { scrutinee, arms } => {
            let mut summary = collect_algebraic_scope_summary(scrutinee, summaries);
            if crate::instrumentation::checked_collection_exhausted() {
                return IntegerScopeSummary::default();
            }
            for arm in arms {
                for binding in &arm.bindings {
                    if crate::instrumentation::checked_collection_exhausted() {
                        return IntegerScopeSummary::default();
                    }
                    summary.merge(collect_algebraic_value_scope_summary(binding, summaries));
                }
                if crate::instrumentation::checked_collection_exhausted() {
                    return IntegerScopeSummary::default();
                }
                summary.merge(collect_integer_scope_summary_shared(&arm.body, summaries));
                if crate::instrumentation::checked_collection_exhausted() {
                    return IntegerScopeSummary::default();
                }
            }
            summary
        }
        IntegerTerm::RangeFold {
            index,
            initial,
            accumulator,
            item,
            body,
        } => {
            let mut summary = match index {
                IntegerRangeFoldIndex::Int32 { start, end }
                | IntegerRangeFoldIndex::UInt64 { start, end } => {
                    let mut summary =
                        collect_machine_scope_summary(start.machine_operand(), summaries);
                    if crate::instrumentation::checked_collection_exhausted() {
                        return IntegerScopeSummary::default();
                    }
                    summary.merge(collect_machine_scope_summary(
                        end.machine_operand(),
                        summaries,
                    ));
                    summary
                }
                IntegerRangeFoldIndex::Integer { start, end } => {
                    let mut summary = collect_integer_scope_summary_shared(start, summaries);
                    if crate::instrumentation::checked_collection_exhausted() {
                        return IntegerScopeSummary::default();
                    }
                    summary.merge(collect_integer_scope_summary_shared(end, summaries));
                    summary
                }
            };
            if crate::instrumentation::checked_collection_exhausted() {
                return IntegerScopeSummary::default();
            }
            summary.merge(collect_integer_scope_summary_shared(initial, summaries));
            if crate::instrumentation::checked_collection_exhausted() {
                return IntegerScopeSummary::default();
            }
            summary.merge(collect_integer_scope_summary_shared(body, summaries));
            summary.reserve(*accumulator);
            summary.reserve(*item);
            summary
        }
    }
}

fn collect_bitvector_scope_summary(
    term: &OldMachineTerm,
    summaries: &mut ScopeSummaries,
) -> IntegerScopeSummary {
    if checked_collection_checkpoint() {
        return IntegerScopeSummary::default();
    }
    match term {
        OldMachineTerm::SharedLeaf(_) => IntegerScopeSummary::default(),
        OldMachineTerm::RetainedLiteral(_) => IntegerScopeSummary::default(),
        OldMachineTerm::RetainedVariable(variable) => {
            let variable = variable.variable();
            let mut summary = IntegerScopeSummary::bitvector_variable(*variable);
            if crate::kernel::is_load_variable(variable)
                && let Some((_, pointer)) =
                    crate::kernel::eval::registered_load_for_variable(variable)
            {
                summary.merge(collect_pointer_scope_summary(&pointer, summaries));
            }
            summary
        }
        OldMachineTerm::FloatArithmetic(operation) => {
            let mut summary = IntegerScopeSummary::default();
            for operand in operation.written_operands() {
                if crate::instrumentation::checked_collection_exhausted() {
                    return IntegerScopeSummary::default();
                }
                summary.merge(collect_bitvector_scope_summary(operand, summaries));
            }
            summary
        }
        crate::kernel::binary_machine_term!(left, right) => {
            let mut summary = collect_bitvector_scope_summary(left, summaries);
            if crate::instrumentation::checked_collection_exhausted() {
                return IntegerScopeSummary::default();
            }
            summary.merge(collect_bitvector_scope_summary(right, summaries));
            summary
        }
        term @ (crate::kernel::OldMachineTerm::Cast { .. }
        | crate::kernel::OldMachineTerm::RetainedUnary(_)) => {
            let (_, value) = term.as_unary().expect("unary word operand");
            collect_bitvector_scope_summary(value, summaries)
        }
        OldMachineTerm::BoolCast { value, .. } => {
            collect_condition_scope_summary(value.variable_collection_view(), summaries)
        }
        OldMachineTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            let mut summary =
                collect_condition_scope_summary(condition.variable_collection_view(), summaries);
            if crate::instrumentation::checked_collection_exhausted() {
                return IntegerScopeSummary::default();
            }
            summary.merge(collect_bitvector_scope_summary(then_term, summaries));
            if crate::instrumentation::checked_collection_exhausted() {
                return IntegerScopeSummary::default();
            }
            summary.merge(collect_bitvector_scope_summary(else_term, summaries));
            summary
        }
        OldMachineTerm::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } => {
            let mut summary = collect_bitvector_scope_summary(start, summaries);
            if crate::instrumentation::checked_collection_exhausted() {
                return IntegerScopeSummary::default();
            }
            summary.merge(collect_bitvector_scope_summary(end, summaries));
            if crate::instrumentation::checked_collection_exhausted() {
                return IntegerScopeSummary::default();
            }
            summary.merge(collect_bitvector_scope_summary(initial, summaries));
            if crate::instrumentation::checked_collection_exhausted() {
                return IntegerScopeSummary::default();
            }
            summary.merge(collect_bitvector_scope_summary(body, summaries));
            summary.reserve(*accumulator);
            summary.reserve(*item);
            summary
        }
        OldMachineTerm::PureFunctionApplication { arguments, .. } => {
            let mut summary = IntegerScopeSummary::default();
            for argument in arguments {
                if crate::instrumentation::checked_collection_exhausted() {
                    return IntegerScopeSummary::default();
                }
                summary.merge(collect_bitvector_scope_summary(argument, summaries));
            }
            summary
        }
        OldMachineTerm::PureApplicationCount(application) => {
            collect_application_scope_summary(application.arguments(), summaries)
        }
        OldMachineTerm::ClickFunctionApplication { arguments, .. } => {
            collect_application_scope_summary(arguments, summaries)
        }
        OldMachineTerm::AlgebraicMatch { scrutinee, arms } => {
            let mut summary = collect_algebraic_scope_summary(scrutinee, summaries);
            if crate::instrumentation::checked_collection_exhausted() {
                return IntegerScopeSummary::default();
            }
            for arm in arms {
                for binding in &arm.bindings {
                    if crate::instrumentation::checked_collection_exhausted() {
                        return IntegerScopeSummary::default();
                    }
                    summary.merge(collect_algebraic_value_scope_summary(binding, summaries));
                }
                if crate::instrumentation::checked_collection_exhausted() {
                    return IntegerScopeSummary::default();
                }
                summary.merge(collect_bitvector_scope_summary(&arm.body, summaries));
                if crate::instrumentation::checked_collection_exhausted() {
                    return IntegerScopeSummary::default();
                }
            }
            summary
        }
        OldMachineTerm::MemoryLoad(_, pointer, _) => {
            collect_pointer_scope_summary(pointer.address(), summaries)
        }
        OldMachineTerm::IntegerAddress(pointer, _) => {
            collect_pointer_scope_summary(pointer, summaries)
        }
        OldMachineTerm::IntegerToMachine { value, .. } => {
            collect_integer_scope_summary_shared(value, summaries)
        }
    }
}

fn collect_pointer_scope_summary(
    pointer: &Address,
    summaries: &mut ScopeSummaries,
) -> IntegerScopeSummary {
    if checked_collection_checkpoint() {
        return IntegerScopeSummary::default();
    }
    let mut summary = match &pointer.base {
        AddressBase::Symbolic(variable)
        | AddressBase::FunctionSymbolic(variable)
        | AddressBase::ExternalObject(variable) => {
            IntegerScopeSummary::bitvector_variable(*variable)
        }
        _ => IntegerScopeSummary::default(),
    };
    summary.merge(collect_pointer_offset_scope_summary(
        &pointer.offset,
        summaries,
    ));
    summary
}

fn collect_pointer_offset_scope_summary(
    offset: &AddressOffset,
    summaries: &mut ScopeSummaries,
) -> IntegerScopeSummary {
    if checked_collection_checkpoint() {
        return IntegerScopeSummary::default();
    }
    match offset.view() {
        OffsetView::Constant(_) | OffsetView::Variable(_) => IntegerScopeSummary::default(),
        OffsetView::Add(left, right) => {
            let mut summary = collect_pointer_offset_scope_summary(left, summaries);
            if crate::instrumentation::checked_collection_exhausted() {
                return IntegerScopeSummary::default();
            }
            summary.merge(collect_pointer_offset_scope_summary(right, summaries));
            summary
        }
        OffsetView::Int32Scaled { index, .. } | OffsetView::Int64Scaled { index, .. } => {
            collect_machine_scope_summary(&index, summaries)
        }
    }
}

fn collect_condition_scope_summary(
    view: BooleanOperandView<'_>,
    summaries: &mut ScopeSummaries,
) -> IntegerScopeSummary {
    let mut result = IntegerScopeSummary::default();
    let complete = visit_checked_condition_inputs(view, |input| {
        result.merge(match input {
            ConditionInput::Variable(variable) => IntegerScopeSummary::bitvector_variable(variable),
            ConditionInput::IntegerOperands(operands) => {
                collect_integer_comparison_scope_summary(operands, summaries)
            }
            ConditionInput::MachineOperands(operands) => {
                collect_machine_predicate_scope_summary(operands, summaries)
            }
            ConditionInput::PointerEquality(root) => {
                retained_pointers::equality_scope_summary(root, summaries)
            }
            ConditionInput::FloatOperand(value) => {
                collect_bitvector_scope_summary(value, summaries)
            }
            ConditionInput::AlgebraicOperand(value) => {
                collect_algebraic_scope_summary(value, summaries)
            }
            ConditionInput::Argument(value) => collect_scope_summary_in_argument(value, summaries),
        });
    });
    if complete {
        result
    } else {
        IntegerScopeSummary::default()
    }
}

fn collect_integer_comparison_scope_summary(
    [left, right]: [&SharedIntegerTerm; 2],
    summaries: &mut ScopeSummaries,
) -> IntegerScopeSummary {
    let mut summary = collect_integer_scope_summary_shared(left, summaries);
    if crate::instrumentation::checked_collection_exhausted() {
        return IntegerScopeSummary::default();
    }
    summary.merge(collect_integer_scope_summary_shared(right, summaries));
    summary
}

fn collect_machine_predicate_scope_summary(
    [left, right]: [MachineOperandView<'_>; 2],
    summaries: &mut ScopeSummaries,
) -> IntegerScopeSummary {
    let mut summary = collect_machine_operand_scope_summary(left, summaries);
    if crate::instrumentation::checked_collection_exhausted() {
        return IntegerScopeSummary::default();
    }
    summary.merge(collect_machine_operand_scope_summary(right, summaries));
    summary
}

fn collect_scope_summary_in_argument(
    argument: &PureFunctionArgument,
    summaries: &mut ScopeSummaries,
) -> IntegerScopeSummary {
    if checked_collection_checkpoint() {
        return IntegerScopeSummary::default();
    }
    match argument {
        PureFunctionArgument::SharedMachine(value) => {
            collect_machine_scope_summary(value, summaries)
        }
        PureFunctionArgument::Value(value) => collect_program_value_scope_summary(value, summaries),
        PureFunctionArgument::Integer(value) => {
            collect_integer_scope_summary_shared(value, summaries)
        }
        PureFunctionArgument::Algebraic(value) => collect_algebraic_scope_summary(value, summaries),
        PureFunctionArgument::ArrayRef { pointer, .. } => {
            collect_program_value_scope_summary(pointer, summaries)
        }
    }
}

fn collect_program_value_scope_summary(
    value: &ProgramValue,
    summaries: &mut ScopeSummaries,
) -> IntegerScopeSummary {
    if checked_collection_checkpoint() {
        return IntegerScopeSummary::default();
    }
    match value {
        ProgramValue::PointerInteger(record) => {
            let mut summary = collect_program_value_scope_summary(&record.numeric, summaries);
            summary.merge(collect_program_value_scope_summary(
                &ProgramValue::Pointer(*record.pointer.clone()),
                summaries,
            ));
            summary
        }
        ProgramValue::Parameter(term) => collect_algebraic_scope_summary(term, summaries),
        ProgramValue::Void => IntegerScopeSummary::default(),
        value @ (ProgramValue::Int8(_)
        | ProgramValue::UInt8(_)
        | ProgramValue::Int16(_)
        | ProgramValue::UInt16(_)
        | ProgramValue::Int32(_)
        | ProgramValue::UInt32(_)
        | ProgramValue::Int64(_)
        | ProgramValue::UInt64(_)
        | ProgramValue::Int128(_)
        | ProgramValue::UInt128(_)) => {
            let (_, operand) = value
                .written_integer_operand()
                .expect("retained integer operand");
            collect_machine_operand_scope_summary(operand, summaries)
        }
        ProgramValue::Bool(term) => {
            if let Some((_, condition)) = term.operand_view().boolean_conversion() {
                if checked_collection_checkpoint() {
                    IntegerScopeSummary::default()
                } else {
                    collect_condition_scope_summary(condition.variable_collection_view(), summaries)
                }
            } else {
                collect_bitvector_scope_summary(term.old_form(), summaries)
            }
        }
        ProgramValue::Float32(term) => collect_float_scope_summary(term.root(), summaries),
        ProgramValue::Float64(term) => collect_float_scope_summary(term.root(), summaries),
        ProgramValue::Pointer(pointer) => {
            let mut summary = IntegerScopeSummary::default();
            for address in pointer.pointers() {
                summary.merge(collect_pointer_scope_summary(address, summaries));
            }
            for count in pointer.metadata_operands() {
                summary.merge(collect_machine_operand_scope_summary(count, summaries));
            }
            summary
        }
    }
}

fn collect_algebraic_scope_summary(
    term: &AlgebraicTerm,
    summaries: &mut ScopeSummaries,
) -> IntegerScopeSummary {
    if checked_collection_checkpoint() {
        return IntegerScopeSummary::default();
    }
    match &term.node {
        AlgebraicTermNode::Variable(_) => IntegerScopeSummary::default(),
        AlgebraicTermNode::Constructor { fields, .. } => {
            let mut summary = IntegerScopeSummary::default();
            for field in fields {
                if crate::instrumentation::checked_collection_exhausted() {
                    return IntegerScopeSummary::default();
                }
                summary.merge(collect_algebraic_value_scope_summary(field, summaries));
            }
            summary
        }
        AlgebraicTermNode::MemoryLoad {
            point: memory,
            pointer,
        } => {
            let word = algebraic_read_word(memory, pointer, &term.algebraic_type);
            if checked_collection_checkpoint() || checked_collection_checkpoint() {
                IntegerScopeSummary::default()
            } else {
                collect_bitvector_scope_summary(&word, summaries)
            }
        }
        AlgebraicTermNode::If {
            condition,
            then_term,
            else_term,
        } => {
            let mut summary =
                collect_condition_scope_summary(condition.variable_collection_view(), summaries);
            summary.merge(collect_algebraic_scope_summary(then_term, summaries));
            summary.merge(collect_algebraic_scope_summary(else_term, summaries));
            summary
        }
        AlgebraicTermNode::Match { scrutinee, arms } => {
            let mut summary = collect_algebraic_scope_summary(scrutinee, summaries);
            if crate::instrumentation::checked_collection_exhausted() {
                return IntegerScopeSummary::default();
            }
            for arm in arms {
                for binding in &arm.bindings {
                    if crate::instrumentation::checked_collection_exhausted() {
                        return IntegerScopeSummary::default();
                    }
                    summary.merge(collect_algebraic_value_scope_summary(binding, summaries));
                }
                if crate::instrumentation::checked_collection_exhausted() {
                    return IntegerScopeSummary::default();
                }
                summary.merge(collect_algebraic_scope_summary(&arm.body, summaries));
                if crate::instrumentation::checked_collection_exhausted() {
                    return IntegerScopeSummary::default();
                }
            }
            summary
        }
        AlgebraicTermNode::PureFunctionApplication { arguments, .. } => {
            let mut summary = IntegerScopeSummary::default();
            for argument in arguments {
                if crate::instrumentation::checked_collection_exhausted() {
                    return IntegerScopeSummary::default();
                }
                summary.merge(collect_scope_summary_in_argument(argument, summaries));
            }
            summary
        }
    }
}

fn collect_algebraic_value_scope_summary(
    value: &AlgebraicValue,
    summaries: &mut ScopeSummaries,
) -> IntegerScopeSummary {
    if checked_collection_checkpoint() {
        return IntegerScopeSummary::default();
    }
    match value {
        AlgebraicValue::Program(value) => collect_program_value_scope_summary(value, summaries),
        AlgebraicValue::Integer(value) => collect_integer_scope_summary(value, summaries),
        AlgebraicValue::Algebraic(value) => collect_algebraic_scope_summary(value, summaries),
    }
}

/// Collect only fold binder names from an Integer expression, keeping the
/// Integer and C carriers separate.  Capture analysis must remove nested
/// binders, while fresh-name selection must reserve them: otherwise a fresh C
/// item can accidentally reuse the name of a deeper fold in the body.
pub(crate) fn collect_integer_binder_variables(
    term: &IntegerTerm,
    integer_variables: &mut BTreeSet<Variable>,
    bitvector_variables: &mut BTreeSet<Variable>,
) {
    let mut integer_seen = SeenTerms::default();
    collect_integer_binder_variables_seen(
        term,
        integer_variables,
        bitvector_variables,
        &mut integer_seen,
    );
}

fn collect_integer_binder_variables_seen(
    term: &IntegerTerm,
    integer_variables: &mut BTreeSet<Variable>,
    bitvector_variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    match term {
        IntegerTerm::Constant(_) | IntegerTerm::Variable(_) => {}
        IntegerTerm::Machine(value) => visit_machine_carrier_leaves(value, |leaf| {
            collect_operand_binder_variables_seen(
                leaf,
                integer_variables,
                bitvector_variables,
                integer_seen,
            )
        }),
        IntegerTerm::PureFunctionApplication(application) => {
            for argument in application.arguments() {
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_binder_variables_in_pure_argument(
                    argument,
                    integer_variables,
                    bitvector_variables,
                    integer_seen,
                );
            }
        }
        IntegerTerm::Negate(value) => collect_integer_binder_variables_shared(
            value,
            integer_variables,
            bitvector_variables,
            integer_seen,
        ),
        crate::kernel::binary_integer_term!(left, right) => {
            collect_integer_binder_variables_shared(
                left,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_integer_binder_variables_shared(
                right,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
        }
        IntegerTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            collect_condition_binder_variables(
                condition.variable_collection_view(),
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
            for branch in [then_term, else_term] {
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_integer_binder_variables_shared(
                    branch,
                    integer_variables,
                    bitvector_variables,
                    integer_seen,
                );
            }
        }
        IntegerTerm::AlgebraicMatch { scrutinee, arms } => {
            collect_binder_variables_in_algebraic_term(
                scrutinee,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            for arm in arms {
                for binding in &arm.bindings {
                    if crate::instrumentation::checked_collection_exhausted() {
                        return;
                    }
                    collect_binder_variables_in_algebraic_value(
                        binding,
                        integer_variables,
                        bitvector_variables,
                        integer_seen,
                    );
                }
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_integer_binder_variables_shared(
                    &arm.body,
                    integer_variables,
                    bitvector_variables,
                    integer_seen,
                );
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
            }
        }
        IntegerTerm::RangeFold {
            index,
            initial,
            accumulator,
            item,
            body,
        } => {
            integer_variables.insert(*accumulator);
            match index {
                IntegerRangeFoldIndex::Int32 { start, end }
                | IntegerRangeFoldIndex::UInt64 { start, end } => {
                    bitvector_variables.insert(*item);
                    visit_machine_carrier_leaves(start.machine_operand(), |leaf| {
                        collect_operand_binder_variables_seen(
                            leaf,
                            integer_variables,
                            bitvector_variables,
                            integer_seen,
                        )
                    });
                    if crate::instrumentation::checked_collection_exhausted() {
                        return;
                    }
                    visit_machine_carrier_leaves(end.machine_operand(), |leaf| {
                        collect_operand_binder_variables_seen(
                            leaf,
                            integer_variables,
                            bitvector_variables,
                            integer_seen,
                        )
                    });
                }
                IntegerRangeFoldIndex::Integer { start, end } => {
                    integer_variables.insert(*item);
                    collect_integer_binder_variables_shared(
                        start,
                        integer_variables,
                        bitvector_variables,
                        integer_seen,
                    );
                    if crate::instrumentation::checked_collection_exhausted() {
                        return;
                    }
                    collect_integer_binder_variables_shared(
                        end,
                        integer_variables,
                        bitvector_variables,
                        integer_seen,
                    );
                }
            }
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_integer_binder_variables_shared(
                initial,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_integer_binder_variables_shared(
                body,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
        }
    }
}

fn collect_integer_binder_variables_shared(
    term: &SharedIntegerTerm,
    integer_variables: &mut BTreeSet<Variable>,
    bitvector_variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    if crate::instrumentation::checked_collection_exhausted() {
        return;
    }
    if integer_seen.insert(term.id()) {
        collect_integer_binder_variables_seen(
            term.as_ref(),
            integer_variables,
            bitvector_variables,
            integer_seen,
        );
    }
}

fn collect_bitvector_binder_variables_seen(
    term: &OldMachineTerm,
    integer_variables: &mut BTreeSet<Variable>,
    bitvector_variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    match term {
        OldMachineTerm::SharedLeaf(_) => {}
        OldMachineTerm::RetainedLiteral(_)
        | OldMachineTerm::RetainedVariable(_)
        | OldMachineTerm::MemoryLoad(_, _, _)
        | OldMachineTerm::IntegerAddress(_, _) => {}
        OldMachineTerm::IntegerToMachine { value, .. } => {
            collect_integer_binder_variables_shared(
                value,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
        }
        OldMachineTerm::FloatArithmetic(operation) => {
            for operand in operation.written_operands() {
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_bitvector_binder_variables_seen(
                    operand,
                    integer_variables,
                    bitvector_variables,
                    integer_seen,
                );
            }
        }
        crate::kernel::binary_machine_term!(left, right) => {
            collect_bitvector_binder_variables_seen(
                left,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_bitvector_binder_variables_seen(
                right,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
        }
        term @ (crate::kernel::OldMachineTerm::Cast { .. }
        | crate::kernel::OldMachineTerm::RetainedUnary(_)) => {
            let (_, value) = term.as_unary().expect("unary word operand");
            collect_bitvector_binder_variables_seen(
                value,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
        }
        OldMachineTerm::BoolCast { value, .. } => collect_condition_binder_variables(
            value.variable_collection_view(),
            integer_variables,
            bitvector_variables,
            integer_seen,
        ),
        OldMachineTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            collect_condition_binder_variables(
                condition.variable_collection_view(),
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_bitvector_binder_variables_seen(
                then_term,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_bitvector_binder_variables_seen(
                else_term,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
        }
        OldMachineTerm::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } => {
            bitvector_variables.insert(*accumulator);
            bitvector_variables.insert(*item);
            collect_bitvector_binder_variables_seen(
                start,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_bitvector_binder_variables_seen(
                end,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_bitvector_binder_variables_seen(
                initial,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_bitvector_binder_variables_seen(
                body,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
        }
        OldMachineTerm::PureFunctionApplication { arguments, .. } => {
            for argument in arguments {
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_bitvector_binder_variables_seen(
                    argument,
                    integer_variables,
                    bitvector_variables,
                    integer_seen,
                );
            }
        }
        OldMachineTerm::PureApplicationCount(application) => collect_application_binder_variables(
            application.arguments(),
            integer_variables,
            bitvector_variables,
            integer_seen,
        ),
        OldMachineTerm::ClickFunctionApplication { arguments, .. } => {
            collect_application_binder_variables(
                arguments,
                integer_variables,
                bitvector_variables,
                integer_seen,
            )
        }
        OldMachineTerm::AlgebraicMatch { scrutinee, arms } => {
            collect_binder_variables_in_algebraic_term(
                scrutinee,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            for arm in arms {
                for binding in &arm.bindings {
                    if crate::instrumentation::checked_collection_exhausted() {
                        return;
                    }
                    collect_binder_variables_in_algebraic_value(
                        binding,
                        integer_variables,
                        bitvector_variables,
                        integer_seen,
                    );
                }
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_bitvector_binder_variables_seen(
                    &arm.body,
                    integer_variables,
                    bitvector_variables,
                    integer_seen,
                );
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
            }
        }
    }
}

fn collect_condition_binder_variables(
    view: BooleanOperandView<'_>,
    integer_variables: &mut BTreeSet<Variable>,
    bitvector_variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    visit_checked_condition_inputs(view, |input| match input {
        ConditionInput::Variable(_) => {}
        ConditionInput::IntegerOperands(operands) => collect_integer_comparison_binder_variables(
            operands,
            integer_variables,
            bitvector_variables,
            integer_seen,
        ),
        ConditionInput::MachineOperands(operands) => {
            collect_machine_predicate_binder_variables(
                operands,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
        }
        ConditionInput::PointerEquality(root) => {
            retained_folds::collect_boolean_variables(
                BooleanOperandView::Shared(root),
                retained_folds::FoldVariableRead::IntegerBinders,
                integer_variables,
            );
            if !crate::instrumentation::checked_collection_exhausted() {
                retained_folds::collect_boolean_variables(
                    BooleanOperandView::Shared(root),
                    retained_folds::FoldVariableRead::MachineBinders,
                    bitvector_variables,
                );
            }
        }
        ConditionInput::FloatOperand(value) => collect_bitvector_binder_variables_seen(
            value,
            integer_variables,
            bitvector_variables,
            integer_seen,
        ),
        ConditionInput::AlgebraicOperand(value) => collect_binder_variables_in_algebraic_term(
            value,
            integer_variables,
            bitvector_variables,
            integer_seen,
        ),
        ConditionInput::Argument(value) => collect_binder_variables_in_pure_argument(
            value,
            integer_variables,
            bitvector_variables,
            integer_seen,
        ),
    });
}

fn collect_integer_comparison_binder_variables(
    [left, right]: [&SharedIntegerTerm; 2],
    integer_variables: &mut BTreeSet<Variable>,
    bitvector_variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    collect_integer_binder_variables_shared(
        left,
        integer_variables,
        bitvector_variables,
        integer_seen,
    );
    if crate::instrumentation::checked_collection_exhausted() {
        return;
    }
    collect_integer_binder_variables_shared(
        right,
        integer_variables,
        bitvector_variables,
        integer_seen,
    );
}

fn collect_machine_predicate_binder_variables(
    operands: [MachineOperandView<'_>; 2],
    integer_variables: &mut BTreeSet<Variable>,
    bitvector_variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    use retained_folds::FoldVariableRead::{IntegerBinders, MachineBinders};
    let mut integer_summaries = Default::default();
    let mut machine_summaries = Default::default();
    for operand in operands {
        match operand {
            MachineOperandView::Old(_) => collect_operand_binder_variables_seen(
                operand,
                integer_variables,
                bitvector_variables,
                integer_seen,
            ),
            MachineOperandView::Shared(root) => {
                if root.is_shared_machine_operand()
                    && !root.has_machine_conversions()
                    && !root.has_machine_reads()
                {
                    continue;
                }
                integer_variables.extend(
                    retained_folds::common_variables(root, IntegerBinders, &mut integer_summaries)
                        .iter()
                        .copied(),
                );
                bitvector_variables.extend(
                    retained_folds::common_variables(root, MachineBinders, &mut machine_summaries)
                        .iter()
                        .copied(),
                );
            }
        }
        if crate::instrumentation::checked_collection_exhausted() {
            return;
        }
    }
}

fn collect_pointer_offset_binder_variables(
    offset: &AddressOffset,
    integer_variables: &mut BTreeSet<Variable>,
    bitvector_variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    match offset.view() {
        OffsetView::Constant(_) | OffsetView::Variable(_) => {}
        OffsetView::Add(left, right) => {
            collect_pointer_offset_binder_variables(
                left,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            collect_pointer_offset_binder_variables(
                right,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
        }
        OffsetView::Int32Scaled { index, .. } | OffsetView::Int64Scaled { index, .. } => {
            collect_machine_binder_variables_seen(
                index.operand_view(),
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
        }
    }
}

fn collect_pointer_binder_variables(
    pointer: &Address,
    integer_variables: &mut BTreeSet<Variable>,
    bitvector_variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    if let AddressBase::PureFunctionApplication(application) = &pointer.base
        && integer_seen.pointers.insert(application.id())
    {
        for argument in application.arguments() {
            collect_binder_variables_in_pure_argument(
                argument,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
        }
    }
    collect_pointer_offset_binder_variables(
        &pointer.offset,
        integer_variables,
        bitvector_variables,
        integer_seen,
    );
}

fn collect_binder_variables_in_program_value(
    value: &ProgramValue,
    integer_variables: &mut BTreeSet<Variable>,
    bitvector_variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    match value {
        ProgramValue::PointerInteger(record) => {
            collect_binder_variables_in_program_value(
                &record.numeric,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
            collect_binder_variables_in_program_value(
                &ProgramValue::Pointer(*record.pointer.clone()),
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
        }
        ProgramValue::Parameter(term) => collect_binder_variables_in_algebraic_term(
            term,
            integer_variables,
            bitvector_variables,
            integer_seen,
        ),
        ProgramValue::Void => {}
        value @ (ProgramValue::Int8(_)
        | ProgramValue::UInt8(_)
        | ProgramValue::Int16(_)
        | ProgramValue::UInt16(_)
        | ProgramValue::Int32(_)
        | ProgramValue::UInt32(_)
        | ProgramValue::Int64(_)
        | ProgramValue::UInt64(_)
        | ProgramValue::Int128(_)
        | ProgramValue::UInt128(_)) => {
            let (_, operand) = value
                .written_integer_operand()
                .expect("retained integer operand");
            collect_machine_binder_variables_seen(
                operand,
                integer_variables,
                bitvector_variables,
                integer_seen,
            )
        }
        ProgramValue::Bool(bits) => {
            if let Some((_, condition)) = bits.operand_view().boolean_conversion() {
                if !checked_collection_checkpoint() {
                    collect_condition_binder_variables(
                        condition.variable_collection_view(),
                        integer_variables,
                        bitvector_variables,
                        integer_seen,
                    );
                }
            } else {
                collect_bitvector_binder_variables_seen(
                    bits.old_form(),
                    integer_variables,
                    bitvector_variables,
                    integer_seen,
                );
            }
        }
        ProgramValue::Float32(bits) => {
            collect_float_variables(
                bits.root(),
                retained_folds::FoldVariableRead::IntegerBinders,
                integer_variables,
            );
            collect_float_variables(
                bits.root(),
                retained_folds::FoldVariableRead::MachineBinders,
                bitvector_variables,
            );
        }
        ProgramValue::Float64(bits) => {
            collect_float_variables(
                bits.root(),
                retained_folds::FoldVariableRead::IntegerBinders,
                integer_variables,
            );
            collect_float_variables(
                bits.root(),
                retained_folds::FoldVariableRead::MachineBinders,
                bitvector_variables,
            );
        }
        ProgramValue::Pointer(pointer) => {
            for address in pointer.pointers() {
                collect_pointer_binder_variables(
                    address,
                    integer_variables,
                    bitvector_variables,
                    integer_seen,
                );
            }
            for count in pointer.metadata_operands() {
                collect_machine_binder_variables_seen(
                    count,
                    integer_variables,
                    bitvector_variables,
                    integer_seen,
                );
            }
        }
    }
}

fn collect_binder_variables_in_pure_argument(
    argument: &PureFunctionArgument,
    integer_variables: &mut BTreeSet<Variable>,
    bitvector_variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    match argument {
        PureFunctionArgument::SharedMachine(value) => collect_machine_binder_variables_seen(
            value.operand_view(),
            integer_variables,
            bitvector_variables,
            integer_seen,
        ),
        PureFunctionArgument::Value(value) => collect_binder_variables_in_program_value(
            value,
            integer_variables,
            bitvector_variables,
            integer_seen,
        ),
        PureFunctionArgument::Integer(value) => collect_integer_binder_variables_shared(
            value,
            integer_variables,
            bitvector_variables,
            integer_seen,
        ),
        PureFunctionArgument::Algebraic(value) => collect_binder_variables_in_algebraic_term(
            value,
            integer_variables,
            bitvector_variables,
            integer_seen,
        ),
        PureFunctionArgument::ArrayRef { pointer, .. } => {
            collect_binder_variables_in_program_value(
                pointer,
                integer_variables,
                bitvector_variables,
                integer_seen,
            )
        }
    }
}

fn collect_binder_variables_in_algebraic_term(
    term: &AlgebraicTerm,
    integer_variables: &mut BTreeSet<Variable>,
    bitvector_variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    match &term.node {
        AlgebraicTermNode::Variable(_) => {}
        AlgebraicTermNode::Constructor { fields, .. } => {
            for field in fields {
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_binder_variables_in_algebraic_value(
                    field,
                    integer_variables,
                    bitvector_variables,
                    integer_seen,
                );
            }
        }
        AlgebraicTermNode::MemoryLoad {
            point: memory,
            pointer,
        } => {
            let word = algebraic_read_word(memory, pointer, &term.algebraic_type);
            if !checked_collection_checkpoint() && !checked_collection_checkpoint() {
                collect_bitvector_binder_variables_seen(
                    &word,
                    integer_variables,
                    bitvector_variables,
                    integer_seen,
                );
            }
        }
        AlgebraicTermNode::If {
            condition,
            then_term,
            else_term,
        } => {
            collect_condition_binder_variables(
                condition.variable_collection_view(),
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
            collect_binder_variables_in_algebraic_term(
                then_term,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
            collect_binder_variables_in_algebraic_term(
                else_term,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
        }
        AlgebraicTermNode::Match { scrutinee, arms } => {
            collect_binder_variables_in_algebraic_term(
                scrutinee,
                integer_variables,
                bitvector_variables,
                integer_seen,
            );
            if crate::instrumentation::checked_collection_exhausted() {
                return;
            }
            for arm in arms {
                for binding in &arm.bindings {
                    if crate::instrumentation::checked_collection_exhausted() {
                        return;
                    }
                    collect_binder_variables_in_algebraic_value(
                        binding,
                        integer_variables,
                        bitvector_variables,
                        integer_seen,
                    );
                }
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_binder_variables_in_algebraic_term(
                    &arm.body,
                    integer_variables,
                    bitvector_variables,
                    integer_seen,
                );
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
            }
        }
        AlgebraicTermNode::PureFunctionApplication { arguments, .. } => {
            for argument in arguments {
                if crate::instrumentation::checked_collection_exhausted() {
                    return;
                }
                collect_binder_variables_in_pure_argument(
                    argument,
                    integer_variables,
                    bitvector_variables,
                    integer_seen,
                );
            }
        }
    }
}

fn collect_binder_variables_in_algebraic_value(
    value: &AlgebraicValue,
    integer_variables: &mut BTreeSet<Variable>,
    bitvector_variables: &mut BTreeSet<Variable>,
    integer_seen: &mut SeenTerms,
) {
    if checked_collection_checkpoint() {
        return;
    }
    match value {
        AlgebraicValue::Program(value) => collect_binder_variables_in_program_value(
            value,
            integer_variables,
            bitvector_variables,
            integer_seen,
        ),
        AlgebraicValue::Integer(value) => collect_integer_binder_variables_seen(
            value,
            integer_variables,
            bitvector_variables,
            integer_seen,
        ),
        AlgebraicValue::Algebraic(value) => collect_binder_variables_in_algebraic_term(
            value,
            integer_variables,
            bitvector_variables,
            integer_seen,
        ),
    }
}

pub(in crate::kernel) fn collect_pointer_offset_bitvector_variables(
    offset: &AddressOffset,
    variables: &mut BTreeSet<Variable>,
) {
    match offset.view() {
        OffsetView::Constant(_) => {}
        OffsetView::Variable(variable) => {
            if collecting_connection_variables() || COORDINATE_VARIABLES.with(std::cell::Cell::get)
            {
                variables.insert(variable);
            }
        }
        OffsetView::Add(left, right) => {
            collect_pointer_offset_bitvector_variables(left, variables);
            collect_pointer_offset_bitvector_variables(right, variables);
        }
        OffsetView::Int32Scaled { index, .. } | OffsetView::Int64Scaled { index, .. } => {
            collect_machine_bitvector_variables(&index, variables);
        }
    }
}

pub(in crate::kernel) fn collect_pointer_bitvector_variables(
    pointer: &Address,
    variables: &mut BTreeSet<Variable>,
) {
    collect_address_base_bitvector_variables(&pointer.base, variables);
    collect_pointer_offset_bitvector_variables(&pointer.offset, variables);
}

fn collect_address_base_bitvector_variables(
    block: &AddressBase,
    variables: &mut BTreeSet<Variable>,
) {
    CONNECTION_BLOCKS.with(|blocks| {
        // ExternalArgument is the shared address arena of all formal array
        // parameters. Their offset variables identify the actual objects;
        // sharing that arena must not connect otherwise unrelated arrays.
        // Null is another shared constant: unrelated non-null assertions must
        // not connect all their objects through the null pointer.
        if let Some(blocks) = blocks.borrow_mut().as_mut()
            && !matches!(
                *block,
                AddressBase::ExternalArgument
                    | AddressBase::Symbolic(_)
                    | AddressBase::FunctionSymbolic(_)
                    | AddressBase::ExternalObject(_)
            )
            && !matches!(block, AddressBase::Concrete(name) if name == "null")
        {
            blocks.insert(block.clone());
        }
    });
    match block {
        AddressBase::PureFunctionApplication(application) => {
            for argument in application.arguments() {
                collect_capture_variables_in_pure_argument(
                    argument,
                    variables,
                    &mut SeenTerms::default(),
                );
            }
        }
        AddressBase::Symbolic(variable)
        | AddressBase::FunctionSymbolic(variable)
        | AddressBase::ExternalObject(variable) => {
            variables.insert(*variable);
        }
        // A pointer read has no variable of its own, but it is the value at
        // the address it was read from, so it depends on that address's
        // variables, as a load term depends on its address's.
        AddressBase::Load(load) | AddressBase::SliceData(load) => {
            collect_pointer_bitvector_variables(load.cell(), variables)
        }
        AddressBase::ContractResult
        | AddressBase::ContractException
        | AddressBase::AggregateReturn { .. }
        | AddressBase::StaticObject { .. }
        | AddressBase::AutomaticLocal { .. }
        | AddressBase::ReferenceCarrier { .. }
        | AddressBase::Concrete(_)
        | AddressBase::StringLiteral { .. }
        | AddressBase::Function(_)
        | AddressBase::ExternalArgument
        | AddressBase::Heap(_)
        | AddressBase::Temporary(_) => {}
    }
}

#[cfg(test)]
thread_local! {
    /// How many concrete and union cells, and how many run slots, variable
    /// collection has visited on this thread: the scaling regressions'
    /// measure of a collection, whose visits are not all charged.
    static CELLS_COLLECTED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// `operation`'s result and how many cells and run slots variable
/// collection visited while it ran.
#[cfg(test)]
pub(crate) fn count_cells_collected<R>(operation: impl FnOnce() -> R) -> (R, usize) {
    let before = CELLS_COLLECTED.with(std::cell::Cell::get);
    let result = operation();
    let after = CELLS_COLLECTED.with(std::cell::Cell::get);
    (result, after - before)
}

/// The variables a run's cells mention.
///
/// Each slot mentions its pointer's variables and its value's: the value is
/// the slot's load variable, which also mentions the memory and pointer it
/// names. Where [`run_shape_representatives`] finds every slot named at one
/// memory, the slots of one spelling shape mention the same variables except
/// their own load variables, and a representative slot per shape stands for
/// the rest. The load variables of the other slots are left out: they are in
/// the reserved load range no fresh-variable source allocates from, so no
/// caller that avoids what a memory mentions can collide with one, and every
/// term that mentions one of them also mentions the memory and pointer it
/// names, so a caller relating two terms by shared variables still meets
/// them through the variables every slot has. Where the slots have no such
/// shared variable — a run over a block no variable names — or are named at
/// different memories, every slot is visited, except in a symbolic
/// static-storage run, whose slots are never visited to collect its
/// variables ([`symbolic_storage_run_shared_variables`]).
///
/// [`run_shape_representatives`]: crate::kernel::reasoning::memory_resolution::run_shape_representatives
fn collect_cell_run_bitvector_variables(
    run: &crate::kernel::primitives::CellRun,
    variables: &mut BTreeSet<Variable>,
) {
    match run_representative_variables(run) {
        Some(shared) => variables.extend(shared),
        None => {
            for index in run.live_indexes() {
                collect_run_slot_bitvector_variables(run, index, variables);
            }
        }
    }
}

/// The variables of one slot of a run: its pointer's and its value's.
fn collect_run_slot_bitvector_variables(
    run: &crate::kernel::primitives::CellRun,
    index: u32,
    variables: &mut BTreeSet<Variable>,
) {
    #[cfg(test)]
    CELLS_COLLECTED.with(|visited| visited.set(visited.get() + 1));
    collect_pointer_bitvector_variables(&run.slot_pointer(index), variables);
    collect_program_value_bitvector_variables(&run.value(index), variables);
}

/// The variables a run's representative slots mention, when they stand for
/// the whole run (see [`collect_cell_run_bitvector_variables`]); `None` when
/// every slot has to be visited.
fn run_representative_variables(
    run: &crate::kernel::primitives::CellRun,
) -> Option<BTreeSet<Variable>> {
    match run.value_mode() {
        crate::kernel::primitives::RunValueMode::Constant(value) => {
            return Some(constant_run_variables(run, value));
        }
        crate::kernel::primitives::RunValueMode::Copy { source_base } => {
            let mut shared = symbolic_storage_run_shared_variables(run);
            collect_pointer_bitvector_variables(source_base, &mut shared);
            return Some(shared);
        }
        crate::kernel::primitives::RunValueMode::Load => {}
    }
    let representatives =
        crate::kernel::reasoning::memory_resolution::run_shape_representatives(run)?;
    let mut shared = BTreeSet::new();
    for index in &representatives {
        collect_run_slot_bitvector_variables(run, *index, &mut shared);
    }
    shared
        .iter()
        .any(|variable| !crate::kernel::is_load_variable(variable))
        .then_some(shared)
}

/// The variables every slot of a symbolic static-storage run mentions
/// besides its own load variable, found without naming any slot.
///
/// Slot `i` holds the entry value of storage the function knows nothing
/// about ([`crate::kernel::eval::symbolic_storage_cell_value`]): its own load
/// of the slot's pointer in the run's source, which holds only the storage's
/// block, spelled as a load variable (or a symbolic pointer named by one).
/// What such a value mentions is that load variable and, through it, the
/// source and the slot's pointer; every slot's pointer is the base plus a
/// constant, so the base's variables and the source's are what every slot
/// shares. They are returned here, and the slots' own load variables are
/// left out, for the reasons [`collect_cell_run_bitvector_variables`] gives
/// for a run's non-representative slots: they are in the reserved load
/// range, so no caller avoiding what a memory mentions can collide with one,
/// and a substitution of one finds its slot by the registry
/// (`run_slot_named_by_load_variable`), not by these variables. Unlike a
/// representative-backed run, a global array's slots often share no variable
/// at all, so a premise search that grows its premises by shared variables
/// does not reach this memory from a fact about one element; such a search
/// only chooses premises, so it can miss a proof but not admit one. Naming each
/// slot to collect its variable instead made every collection over a
/// million-element global array mint a million load identities, exhausting
/// the load registry at function entry, and cost the array's length per
/// collection. A slot's identity is minted when the slot is first read.
fn symbolic_storage_run_shared_variables(
    run: &crate::kernel::primitives::CellRun,
) -> BTreeSet<Variable> {
    crate::instrumentation::record_deterministic_work(1);
    let mut shared = BTreeSet::new();
    collect_pointer_bitvector_variables(run.base(), &mut shared);
    // A copied run reads its source state at its own slots: like any
    // read, the source contributes no variables of its own.
    shared
}

/// The variables every slot of a constant run mentions: its base pointer's
/// and its one value's. Each slot's pointer is the base plus a constant and
/// each holds that value, so these are exactly the variables of every slot,
/// found without visiting one.
fn constant_run_variables(
    run: &crate::kernel::primitives::CellRun,
    value: &ProgramValue,
) -> BTreeSet<Variable> {
    crate::instrumentation::record_deterministic_work(1);
    let mut shared = BTreeSet::new();
    collect_pointer_bitvector_variables(run.base(), &mut shared);
    collect_program_value_bitvector_variables(value, &mut shared);
    shared
}

/// How many of a state's entries (blocks, concrete cells, runs, union
/// cells) mention each variable. Persistent, so a state's counts share
/// every unchanged node with its derivation base's.
type VariableCounts = crate::persistent::PersistentMap<Variable, u32>;

thread_local! {
    /// The variables each interned state mentions, by arena identity, for
    /// the whole verification session, as counts per entry.
    ///
    /// A state's cells hold loads of earlier states, directly or
    /// through load variables, so the states a collection reaches are a
    /// DAG, and a later state holds every cell of the history before it.
    /// Walking each reached state whole per collection made a collection
    /// cost the whole memory, and walking the DAG as a tree cost every path
    /// to each state. Here a state's counts are its derivation base's
    /// adjusted by the entries the two differ on, which the persistent maps'
    /// diffs visit without the shared rest, so a store or an allocation costs
    /// what it changed, and each state is counted once per session.
    ///
    /// The answer is a function of the state's content and of the load
    /// registry, which never renames or drops a load variable within a
    /// session, and arena identities are never reused, so remembered counts
    /// cannot go stale. [`clear_shared_memory_variables`] empties the table
    /// at every outermost [`crate::kernel::VerificationSession`] entry, which
    /// also clears the registry and starts a fresh arena.
    static SHARED_MEMORY_VARIABLES: std::cell::RefCell<
        std::collections::HashMap<(u32, u32), VariableCounts>,
    > = std::cell::RefCell::new(std::collections::HashMap::new());
    // Pointer-read projections share heap metadata even when their selected
    // cells differ. Retain the root, so an address cannot be reused for a hit.
    static HEAP_VARIABLES: std::cell::RefCell<Option<(std::sync::Arc<crate::kernel::primitives::HeapMemory>, VariableCounts)>> = const { std::cell::RefCell::new(None) };
}

/// Forgets every state's remembered variables; see
/// [`SHARED_MEMORY_VARIABLES`].
pub(in crate::kernel) fn clear_shared_memory_variables() {
    SHARED_MEMORY_VARIABLES.with(|table| table.borrow_mut().clear());
    HEAP_VARIABLES.with(|table| *table.borrow_mut() = None);
    LOCAL_VARIABLE_BOUNDS.with(|bounds| bounds.borrow_mut().clear());
    RESOURCE_VARIABLE_BOUNDS.with(|bounds| bounds.borrow_mut().clear());
}

fn remembered_memory_variables(memory: &SharedMemory) -> Option<VariableCounts> {
    SHARED_MEMORY_VARIABLES.with(|table| table.borrow().get(&memory.arena_id()).cloned())
}

/// Read an already prepared state's variable index without walking its memory.
/// Missing metadata leaves the caller on its existing checked path.
pub(in crate::kernel) fn indexed_memory_contains_variable(
    memory: &SharedMemory,
    variable: Variable,
) -> Option<bool> {
    crate::instrumentation::record_deterministic_work(1);
    Some(remembered_memory_variables(memory)?.contains_key(&variable))
}

/// Establish the input state's index once, before individual C steps.
pub(in crate::kernel) fn prepare_memory_variable_index(memory: &SymbolicMemory) {
    let shared = crate::kernel::intern_memory_ref(memory);
    shared_memory_variable_counts(&shared, WholeCount::Charged);
}

/// Advance an established index by the exact memory delta. Unindexed
/// executions remain lazy; an indexed execution never leaves a later call
/// to pay for all preceding stores.
pub(in crate::kernel) fn advance_memory_variable_index(base: &SharedMemory, result: &SharedMemory) {
    if remembered_memory_variables(result).is_some() {
        return;
    }
    if let Some(counts) = remembered_memory_variables(base) {
        let counts = counts_from_base(counts, base.memory(), result.memory());
        SHARED_MEMORY_VARIABLES.with(|table| {
            table.borrow_mut().insert(result.arena_id(), counts);
        });
    }
}

/// [`collect_memory_bitvector_variables`] of an interned state, counted
/// once per verification session from its derivation base's counts. Counting
/// charges one unit per entry and per derivation step it visits; a state
/// already counted is an indexed lookup plus the variables it hands back.
/// Since reads became leaves (`design/point-named-reads.md`, 4g) no term
/// walk reaches a state this way; tests read a state's counts through it.
#[cfg(test)]
pub(in crate::kernel) fn collect_shared_memory_bitvector_variables(
    memory: &SharedMemory,
    variables: &mut BTreeSet<Variable>,
) {
    collect_state_havoc_ranges(memory, variables);
    if collecting_connection_variables() || defer_condition_state() {
        return;
    }

    if EXECUTION_CEILING_ONLY.with(std::cell::Cell::get) {
        variables.extend(memory_execution_variable_bound(memory, WholeCount::Charged));
    } else {
        extend_with_state_variables(memory, WholeCount::Charged, variables);
    }
}

/// While a framing query collects (`collect_proposition_frame_variables`),
/// the variables of the ranges calls, loops and stores wrote to reach
/// `memory`, up to [`HAVOC_RANGE_HOPS`] steps back: a fact about one of
/// their bounds is what frames a load across the edge. A read contributes
/// these for its point's state and nothing else of it; the walk is bounded
/// and visits each state once per query.
fn collect_state_havoc_ranges(memory: &SharedMemory, variables: &mut BTreeSet<Variable>) {
    if COLLECTING_HAVOC_RANGES.with(std::cell::Cell::get)
        && FRAME_STATES.with(|seen| seen.borrow_mut().insert(memory.arena_id()))
    {
        // The ranges a call or loop wrote to reach this state: a fact
        // about one of their bounds is what frames a load across the edge.
        let mut current = memory.clone();
        for _ in 0..HAVOC_RANGE_HOPS {
            let Some(derivation) = current.derivation() else {
                break;
            };
            crate::instrumentation::record_deterministic_work(1);
            match derivation.as_ref() {
                MemoryDerivation::Store { pointer, .. } => {
                    collect_pointer_bitvector_variables(pointer, variables);
                }
                MemoryDerivation::CallHavoc { mutable_ranges, .. } => {
                    for range in mutable_ranges {
                        collect_memory_range_bitvector_variables(range, variables);
                    }
                }
                MemoryDerivation::LoopHavoc {
                    mutable_ranges: Some(mutable_ranges),
                    ..
                } => {
                    for range in mutable_ranges {
                        collect_memory_range_bitvector_variables(range, variables);
                    }
                }
                _ => {}
            }
            current = derivation.base().clone();
        }
    }
}

/// The states a fact set already reserves, while it reserves one more
/// fact's variables (`proposition_variables_reserving`), and the states
/// that fact's collection met.
struct StateReservation {
    reserved: crate::persistent::PersistentSet<(u32, u32)>,
    met: BTreeSet<(u32, u32)>,
    /// The states whose bound variables the fact set already reserves,
    /// and those this fact's collection walked for them.
    bound_reserved: crate::persistent::PersistentSet<(u32, u32)>,
    bound_walked: BTreeSet<(u32, u32)>,
}

/// The interned states whose variables a fact set already reserves: for
/// their free variables (`variables`), and separately for their bound
/// variables (`bound`). A state reached only through another's loads is
/// counted for its free variables without its bound variables being walked,
/// so the two are kept apart.
#[derive(Clone, Default)]
pub(in crate::kernel) struct ReservedStates {
    variables: crate::persistent::PersistentSet<(u32, u32)>,
    bound: crate::persistent::PersistentSet<(u32, u32)>,
}

/// Whether the bound-variable walk of the interned state `identity` can
/// be skipped while a fact set reserves a fact's variables
/// (`proposition_variables_reserving`): the set already reserves its bound
/// variables, or this fact's collection already walked it. Marks it walked
/// otherwise. Outside a reservation nothing is skipped.
pub(in crate::kernel) fn bound_state_already_reserved(identity: (u32, u32)) -> bool {
    STATE_RESERVATION.with(|cell| {
        cell.borrow_mut().as_mut().is_some_and(|reservation| {
            reservation.bound_reserved.contains(&identity)
                || !reservation.bound_walked.insert(identity)
        })
    })
}

thread_local! {
    /// Set while `proposition_mentions_load_variable` collects: a state
    /// contributes at most one load variable, which is all that question
    /// reads of it.
    static LOAD_PRESENCE_ONLY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Collects `proposition`'s variables as `collect_proposition_bitvector_variables`
/// does, except that each interned state contributes at most one of its
/// load variables: the result names a load variable exactly when the whole
/// collection does.
pub(in crate::kernel) fn collect_proposition_variables_for_load_presence(
    proposition: &Proposition,
    variables: &mut BTreeSet<Variable>,
) {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            LOAD_PRESENCE_ONLY.with(|flag| flag.set(self.0));
        }
    }
    let _restore = Restore(LOAD_PRESENCE_ONLY.with(|flag| flag.replace(true)));
    collect_proposition_bitvector_variables(proposition, variables);
}

thread_local! {
    static STATE_RESERVATION: std::cell::RefCell<Option<StateReservation>> =
        const { std::cell::RefCell::new(None) };
}

/// How far back a state's derivation is followed for one whose
/// variables are already reserved.
const RESERVED_STATE_HOPS: usize = 64;

/// Adds `memory`'s variables, as its remembered counts list them. While a
/// fact set reserves a fact's variables, a state it already reserves adds
/// none, and one derived from such a state adds the variables of the
/// entries the two differ on: every variable of `memory` is one of those or
/// one of the reserved state's, and every one of those is `memory`'s, so
/// the reserved variables come out as they would from its whole counts.
fn extend_with_state_variables(
    memory: &SharedMemory,
    whole: WholeCount,
    variables: &mut BTreeSet<Variable>,
) {
    if LOAD_PRESENCE_ONLY.with(std::cell::Cell::get) {
        // Whether the state names a load variable is whether its counts
        // hold one: the first one stands for them all.
        let counts = shared_memory_variable_counts(memory, whole);
        variables.extend(
            counts
                .get_greater_than(&Variable(
                    crate::kernel::eval::LOAD_VARIABLE_RANGE.start - 1,
                ))
                .map(|(variable, _)| *variable)
                .filter(crate::kernel::is_load_variable),
        );
        return;
    }
    let Some(mut reservation) = STATE_RESERVATION.with(|cell| cell.borrow_mut().take()) else {
        variables.extend(shared_memory_variable_counts(memory, whole).keys().copied());
        return;
    };
    let id = memory.arena_id();
    let known = |reservation: &StateReservation, id: &(u32, u32)| {
        reservation.reserved.contains(id) || reservation.met.contains(id)
    };
    if !known(&reservation, &id) {
        let mut current = memory.clone();
        let mut reserved_base = None;
        for _ in 0..RESERVED_STATE_HOPS {
            let Some(derivation) = current.derivation() else {
                break;
            };
            let base = derivation.base().clone();
            if known(&reservation, &base.arena_id()) {
                reserved_base = Some(base);
                break;
            }
            current = base;
        }
        reservation.met.insert(id);
        match reserved_base {
            Some(base) => {
                // The entries' own loads may reach further states; the
                // reservation stays in force for those.
                STATE_RESERVATION.with(|cell| *cell.borrow_mut() = Some(reservation));
                variables.extend(variables_entering(base.memory(), memory.memory()));
                reservation = STATE_RESERVATION
                    .with(|cell| cell.borrow_mut().take())
                    .expect("the reservation survives its own collection");
            }
            // Counting is shared by the whole session, so it runs without
            // the reservation.
            None => variables.extend(shared_memory_variable_counts(memory, whole).keys().copied()),
        }
    }
    STATE_RESERVATION.with(|cell| *cell.borrow_mut() = Some(reservation));
}

/// The nearest state `memory` derives from, within
/// `RESERVED_STATE_HOPS` steps, whose bound variables the fact set being
/// built already reserves or this fact's collection already walked; `None`
/// outside a reservation. Its bound variables together with those of the
/// entries `memory` changes since include all of `memory`'s.
pub(in crate::kernel) fn bound_reserved_base(
    memory: &crate::kernel::primitives::SharedMemory,
) -> Option<crate::kernel::primitives::SharedMemory> {
    STATE_RESERVATION.with(|cell| {
        let reservation = cell.borrow();
        let reservation = reservation.as_ref()?;
        let mut current = memory.clone();
        for _ in 0..RESERVED_STATE_HOPS {
            let base = current.derivation()?.base().clone();
            let id = base.arena_id();
            if reservation.bound_reserved.contains(&id) || reservation.bound_walked.contains(&id) {
                return Some(base);
            }
            current = base;
        }
        None
    })
}

/// The variables of every entry `memory` holds that `base` does not hold
/// the same, by the diffs `counts_from_base` reads: together with `base`'s
/// variables they include all of `memory`'s, and each is one of `memory`'s.
fn variables_entering(base: &SymbolicMemory, memory: &SymbolicMemory) -> BTreeSet<Variable> {
    let mut variables = BTreeSet::new();
    for change in base.blocks.diff(&memory.blocks) {
        let block = change.key();
        if let Some(contents) = memory.blocks.get(block) {
            variables.extend(block_variables(block, contents));
        }
    }
    for (before, after) in [
        (
            &base.heap.uninitialized_objects,
            &memory.heap.uninitialized_objects,
        ),
        (
            base.heap.initialized.as_map(),
            memory.heap.initialized.as_map(),
        ),
    ] {
        for change in before.diff(after) {
            let pointer = change.key();
            if after.contains_key(pointer) {
                variables.extend(object_address_variables(pointer));
            }
        }
    }
    let before = base.heap.initialized.partial_map();
    let after = memory.heap.initialized.partial_map();
    for change in before.diff(after) {
        let pointer = change.key();
        if let Some(byte) = after.get(pointer) {
            variables.extend(partial_byte_variables(pointer, byte.value.as_ref()));
        }
    }
    for change in base.cells.concrete().diff(memory.cells.concrete()) {
        let pointer = change.key();
        if let Some(value) = memory.cells.concrete().get(pointer) {
            variables.extend(stored_cell_variables(pointer, value));
        }
    }
    for (_, after) in base.cells.run_diff(&memory.cells) {
        let Some(run) = after else {
            continue;
        };
        match run_representative_variables(run) {
            Some(shared) => variables.extend(shared),
            None => {
                for index in run.live_indexes() {
                    variables.extend(run_slot_variables(run, index));
                }
            }
        }
    }
    for change in base.union_cells.diff(&memory.union_cells) {
        let key = change.key();
        if let Some(value) = memory.union_cells.get(key) {
            variables.extend(stored_cell_variables(&key.0, value));
        }
    }
    variables
}

/// `proposition_variables(proposition)` for a fact set whose reserved
/// variables already include every variable of the states `reserved`
/// names: the variables to reserve beyond those, with `reserved` extended
/// by the states the collection met, whose variables the reserved ones
/// then include.
/// The variables of `memory` a fact set does not already reserve through
/// `reserved`, which afterwards holds `memory`'s state as reserved: a later
/// fact naming a state derived from it reserves only what differs.
pub(in crate::kernel) fn memory_variables_reserving(
    memory: &crate::kernel::primitives::SharedMemory,
    reserved: &mut ReservedStates,
) -> BTreeSet<Variable> {
    struct Restore(Option<StateReservation>);
    impl Drop for Restore {
        fn drop(&mut self) {
            STATE_RESERVATION.with(|cell| *cell.borrow_mut() = self.0.take());
        }
    }
    let previous = STATE_RESERVATION.with(|cell| {
        cell.borrow_mut().replace(StateReservation {
            reserved: reserved.variables.clone(),
            met: BTreeSet::new(),
            bound_reserved: reserved.bound.clone(),
            bound_walked: BTreeSet::new(),
        })
    });
    let restore = Restore(previous);
    let mut variables = BTreeSet::new();
    extend_with_state_variables(memory, WholeCount::Uncharged, &mut variables);
    if let Some(reservation) = STATE_RESERVATION.with(|cell| cell.borrow_mut().take()) {
        for retained_state in reservation.met {
            reserved.variables = reserved.variables.with_value(retained_state);
        }
    }
    drop(restore);
    variables
}

pub(in crate::kernel) fn proposition_variables_reserving(
    proposition: &Proposition,
    reserved: &mut ReservedStates,
) -> BTreeSet<Variable> {
    struct Restore(Option<StateReservation>);
    impl Drop for Restore {
        fn drop(&mut self) {
            STATE_RESERVATION.with(|cell| *cell.borrow_mut() = self.0.take());
        }
    }
    let previous = STATE_RESERVATION.with(|cell| {
        cell.borrow_mut().replace(StateReservation {
            reserved: reserved.variables.clone(),
            met: BTreeSet::new(),
            bound_reserved: reserved.bound.clone(),
            bound_walked: BTreeSet::new(),
        })
    });
    let restore = Restore(previous);
    let variables = crate::kernel::proposition_variables(proposition);
    if let Some(reservation) = STATE_RESERVATION.with(|cell| cell.borrow_mut().take()) {
        for retained_state in reservation.met {
            reserved.variables = reserved.variables.with_value(retained_state);
        }
        for retained_state in reservation.bound_walked {
            reserved.bound = reserved.bound.with_value(retained_state);
        }
    }
    drop(restore);
    variables
}

/// Whether counting a state of the chain whole is charged; see
/// [`collect_memory_bitvector_variables`].
#[derive(Clone, Copy, PartialEq, Eq)]
enum WholeCount {
    Charged,
    Uncharged,
}

fn memory_execution_variable_bound(memory: &SharedMemory, whole: WholeCount) -> Option<Variable> {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            EXECUTION_CEILING_ONLY.with(|flag| flag.set(self.0));
        }
    }
    // Counts remain exact for their other readers, even if this query only
    // needs their maximum. Build a cold count in the normal collection mode.
    let _restore = Restore(EXECUTION_CEILING_ONLY.with(|flag| flag.replace(false)));
    shared_memory_variable_counts(memory, whole)
        .get_less_than(&Variable(ExecutionBudget::KERNEL_VARIABLE_CEILING))
        .map(|(variable, _)| *variable)
        .filter(|variable| variable.0 >= ExecutionBudget::KERNEL_VARIABLE_BASE)
}

fn shared_memory_variable_counts(memory: &SharedMemory, whole: WholeCount) -> VariableCounts {
    if let Some(counts) = remembered_memory_variables(memory) {
        return counts;
    }
    // The uncounted derivation ancestors, nearest first, up to one already
    // counted or with no recorded base. The walk is cut at the state's own
    // size: past that, counting the state whole costs less than counting
    // its history.
    let limit = memory_entry_count(memory.memory());
    let mut chain = vec![memory.clone()];
    let mut counted_base = None;
    while chain.len() <= limit {
        let Some(derivation) = chain
            .last()
            .expect("the chain starts nonempty")
            .derivation()
        else {
            break;
        };
        let base = derivation.base().clone();
        crate::instrumentation::record_deterministic_work(1);
        if let Some(counts) = remembered_memory_variables(&base) {
            counted_base = Some((base, counts));
            break;
        }
        chain.push(base);
    }
    if counted_base.is_none() && chain.len() > limit {
        // Too long a history: count this state alone, whole.
        chain.truncate(1);
    }
    // Oldest first: each state is counted from the one before it.
    let mut previous = counted_base;
    for retained_state in chain.into_iter().rev() {
        // A read in the state adds its own state's bound while this one is
        // counted ([`collect_read_point`]).
        struct Counting;
        impl Drop for Counting {
            fn drop(&mut self) {
                COUNTING_STATES.with(|states| states.borrow_mut().pop());
            }
        }
        COUNTING_STATES.with(|states| states.borrow_mut().push(retained_state.arena_id()));
        let _counting = Counting;
        let counts = match &previous {
            Some((base, counts)) => {
                counts_from_base(counts.clone(), base.memory(), retained_state.memory())
            }
            None => counts_whole(retained_state.memory(), whole),
        };
        SHARED_MEMORY_VARIABLES.with(|table| {
            table
                .borrow_mut()
                .insert(retained_state.arena_id(), counts.clone());
        });
        previous = Some((retained_state, counts));
    }
    previous.expect("the chain counts at least the state").1
}

fn memory_entry_count(memory: &SymbolicMemory) -> usize {
    memory.blocks.len()
        + memory.cells.representation_len()
        + memory.union_cells.len()
        + memory.heap.uninitialized_objects.len()
        + memory.heap.initialized.as_map().len()
        + memory.heap.initialized.partial_map().len()
}

fn add_counts(counts: &mut VariableCounts, mentioned: BTreeSet<Variable>, sign: i64) {
    for variable in mentioned {
        let held = i64::from(counts.get(&variable).copied().unwrap_or(0));
        let count = held + sign;
        debug_assert!(
            count >= 0,
            "an entry's variables are counted before removal"
        );
        if count <= 0 {
            counts.remove(&variable);
        } else {
            counts.insert(
                variable,
                u32::try_from(count).expect("entry counts fit in u32"),
            );
        }
    }
}

fn block_variables(block: &AddressBase, contents: &MemoryBlock) -> BTreeSet<Variable> {
    let mut variables = BTreeSet::new();
    match block {
        AddressBase::PureFunctionApplication(application) => {
            for argument in application.arguments() {
                collect_capture_variables_in_pure_argument(
                    argument,
                    &mut variables,
                    &mut SeenTerms::default(),
                );
            }
        }
        AddressBase::Symbolic(variable)
        | AddressBase::FunctionSymbolic(variable)
        | AddressBase::ExternalObject(variable) => {
            variables.insert(*variable);
        }
        AddressBase::ContractResult
        | AddressBase::ContractException
        | AddressBase::AggregateReturn { .. }
        | AddressBase::StaticObject { .. }
        | AddressBase::AutomaticLocal { .. }
        | AddressBase::ReferenceCarrier { .. }
        | AddressBase::Concrete(_)
        | AddressBase::StringLiteral { .. }
        | AddressBase::Function(_)
        | AddressBase::ExternalArgument
        | AddressBase::Load(_)
        | AddressBase::SliceData(_)
        | AddressBase::Heap(_)
        | AddressBase::Temporary(_) => {}
    }
    // A memory-havoc marker spells the identity it was minted with in its
    // block name instead of carrying it in a term, so a scan of the
    // state's terms alone does not see it. Reserving it here is what lets
    // every caller that must avoid what a state already mentions -- a
    // branch join's abstraction, a loop head's stream, a constructor
    // witness -- see it without harvesting block names by hand.
    for prefix in ["havoc:", "call-havoc:"] {
        if let Some(index) = block
            .strip_prefix(prefix)
            .and_then(|index| index.parse::<u64>().ok())
        {
            variables.insert(Variable(index));
        }
    }
    collect_machine_term_variables(
        contents.allocation_size().byte_operand(),
        false,
        &mut variables,
    );
    variables
}

fn object_address_variables(pointer: &Address) -> BTreeSet<Variable> {
    let mut variables = BTreeSet::new();
    collect_pointer_bitvector_variables(pointer, &mut variables);
    variables
}

fn partial_byte_variables(pointer: &Address, value: Option<&ProgramValue>) -> BTreeSet<Variable> {
    match value {
        Some(value) => {
            let mut variables = cell_pointer_variables(pointer);
            collect_program_value_bitvector_variables(value, &mut variables);
            variables
        }
        None => object_address_variables(pointer),
    }
}

fn add_partial_byte_changes(
    before: &super::super::primitives::InitializedBytes,
    after: &super::super::primitives::InitializedBytes,
    counts: &mut VariableCounts,
) {
    let before = before.partial_map();
    let after = after.partial_map();
    for change in before.diff(after) {
        crate::instrumentation::record_deterministic_work(1);
        let pointer = change.key();
        if let Some(byte) = before.get(pointer) {
            add_counts(
                counts,
                partial_byte_variables(pointer, byte.value.as_ref()),
                -1,
            );
        }
        if let Some(byte) = after.get(pointer) {
            add_counts(
                counts,
                partial_byte_variables(pointer, byte.value.as_ref()),
                1,
            );
        }
    }
}

fn cell_pointer_variables(pointer: &Address) -> BTreeSet<Variable> {
    #[cfg(test)]
    CELLS_COLLECTED.with(|visited| visited.set(visited.get() + 1));
    let mut variables = BTreeSet::new();
    collect_pointer_bitvector_variables(pointer, &mut variables);
    variables
}

fn stored_cell_variables(
    pointer: &Address,
    value: &crate::kernel::StoredMemoryValue,
) -> BTreeSet<Variable> {
    let mut variables = cell_pointer_variables(pointer);
    collect_expression_value_bitvector_variables(value.value(), &mut variables);
    variables
}

/// Counts a run's variables in or out: as one entry when its
/// representatives stand for it, and otherwise as one entry per live slot.
/// Either way the variables counted are exactly the run's
/// ([`collect_cell_run_bitvector_variables`]); per slot, a store into the run
/// changes the counts by the slots it changes rather than by the whole run.
fn add_run_counts(
    counts: &mut VariableCounts,
    run: &crate::kernel::primitives::CellRun,
    sign: i64,
) {
    match run_representative_variables(run) {
        Some(shared) => add_counts(counts, shared, sign),
        None => {
            for index in run.live_indexes() {
                crate::instrumentation::record_deterministic_work(1);
                add_counts(counts, run_slot_variables(run, index), sign);
            }
        }
    }
}

fn run_slot_variables(run: &crate::kernel::primitives::CellRun, index: u32) -> BTreeSet<Variable> {
    let mut variables = BTreeSet::new();
    collect_run_slot_bitvector_variables(run, index, &mut variables);
    variables
}

/// A run held on both sides of a diff with other holes, counted per slot on
/// both: only the slots whose liveness differs change the counts. `false`
/// when either side is counted as one entry, and the caller counts the two
/// sides whole.
fn adjust_run_counts_by_changed_slots(
    counts: &mut VariableCounts,
    before: &crate::kernel::primitives::CellRun,
    after: &crate::kernel::primitives::CellRun,
) -> bool {
    if !before.same_slots_as(after)
        || run_representative_variables(before).is_some()
        || run_representative_variables(after).is_some()
    {
        return false;
    }
    let changed = before.holes().symmetric_difference(after.holes());
    crate::instrumentation::record_deterministic_work(changed.interval_count());
    for index in changed.indexes() {
        crate::instrumentation::record_deterministic_work(1);
        // The two runs have the same slots holding the same values, so a
        // slot's variables are the same on both sides.
        let sign = if after.holes().contains(index) { -1 } else { 1 };
        add_counts(counts, run_slot_variables(before, index), sign);
    }
    true
}

/// A state's counts from all of its entries; one unit per entry unless
/// `whole` is [`WholeCount::Uncharged`].
fn heap_variable_counts(
    heap: &std::sync::Arc<crate::kernel::primitives::HeapMemory>,
    whole: WholeCount,
) -> VariableCounts {
    let previous = HEAP_VARIABLES.with(|table| table.borrow().clone());
    let counts = if let Some((base, mut counts)) = previous {
        if std::sync::Arc::ptr_eq(&base, heap) {
            return counts;
        }
        for (before, after) in [
            (&base.uninitialized_objects, &heap.uninitialized_objects),
            (base.initialized.as_map(), heap.initialized.as_map()),
        ] {
            for change in before.diff(after) {
                crate::instrumentation::record_deterministic_work(1);
                let pointer = change.key();
                if before.contains_key(pointer) {
                    add_counts(&mut counts, object_address_variables(pointer), -1);
                }
                if after.contains_key(pointer) {
                    add_counts(&mut counts, object_address_variables(pointer), 1);
                }
            }
        }
        add_partial_byte_changes(&base.initialized, &heap.initialized, &mut counts);
        counts
    } else {
        if whole == WholeCount::Charged {
            crate::instrumentation::record_deterministic_work(
                heap.uninitialized_objects.len()
                    + heap.initialized.as_map().len()
                    + heap.initialized.partial_map().len(),
            );
        }
        let mut counts = VariableCounts::default();
        for pointer in heap
            .uninitialized_objects
            .keys()
            .chain(heap.initialized.as_map().keys())
        {
            add_counts(&mut counts, object_address_variables(pointer), 1);
        }
        for (pointer, byte) in heap.initialized.partial_map().iter() {
            add_counts(
                &mut counts,
                partial_byte_variables(pointer, byte.value.as_ref()),
                1,
            );
        }
        counts
    };
    HEAP_VARIABLES.with(|table| *table.borrow_mut() = Some((heap.clone(), counts.clone())));
    counts
}

fn counts_whole(memory: &SymbolicMemory, whole: WholeCount) -> VariableCounts {
    if whole == WholeCount::Charged {
        crate::instrumentation::record_deterministic_work(
            memory.blocks.len() + memory.cells.representation_len() + memory.union_cells.len(),
        );
    }
    // Start from the retained heap counts, rather than enumerating their
    // variables to combine them with each selected read projection.
    let mut counts = heap_variable_counts(&memory.heap, whole);
    for (block, contents) in memory.blocks.iter() {
        add_counts(&mut counts, block_variables(block, contents), 1);
    }
    for (pointer, value) in memory.cells.concrete().iter() {
        add_counts(&mut counts, stored_cell_variables(pointer, value), 1);
    }
    for run in memory.cells.runs() {
        add_run_counts(&mut counts, run, 1);
    }
    for ((pointer, _), value) in memory.union_cells.iter() {
        add_counts(&mut counts, stored_cell_variables(pointer, value), 1);
    }
    counts
}

/// `memory`'s counts from `base`'s: each entry the two differ on leaves with
/// its old variables and arrives with its new ones. The diffs charge one unit
/// per difference.
fn counts_from_base(
    mut counts: VariableCounts,
    base: &SymbolicMemory,
    memory: &SymbolicMemory,
) -> VariableCounts {
    for change in base.blocks.diff(&memory.blocks) {
        let block = change.key();
        if let Some(contents) = base.blocks.get(block) {
            add_counts(&mut counts, block_variables(block, contents), -1);
        }
        if let Some(contents) = memory.blocks.get(block) {
            add_counts(&mut counts, block_variables(block, contents), 1);
        }
    }
    for (before, after) in [
        (
            &base.heap.uninitialized_objects,
            &memory.heap.uninitialized_objects,
        ),
        (
            base.heap.initialized.as_map(),
            memory.heap.initialized.as_map(),
        ),
    ] {
        for change in before.diff(after) {
            let pointer = change.key();
            if before.contains_key(pointer) {
                add_counts(&mut counts, object_address_variables(pointer), -1);
            }
            if after.contains_key(pointer) {
                add_counts(&mut counts, object_address_variables(pointer), 1);
            }
        }
    }
    add_partial_byte_changes(
        &base.heap.initialized,
        &memory.heap.initialized,
        &mut counts,
    );
    for change in base.cells.concrete().diff(memory.cells.concrete()) {
        let pointer = change.key();
        if let Some(value) = base.cells.concrete().get(pointer) {
            add_counts(&mut counts, stored_cell_variables(pointer, value), -1);
        }
        if let Some(value) = memory.cells.concrete().get(pointer) {
            add_counts(&mut counts, stored_cell_variables(pointer, value), 1);
        }
    }
    for (before, after) in base.cells.run_diff(&memory.cells) {
        if let (Some(before), Some(after)) = (before, after)
            && adjust_run_counts_by_changed_slots(&mut counts, before, after)
        {
            continue;
        }
        if let Some(run) = before {
            add_run_counts(&mut counts, run, -1);
        }
        if let Some(run) = after {
            add_run_counts(&mut counts, run, 1);
        }
    }
    for change in base.union_cells.diff(&memory.union_cells) {
        let key = change.key();
        if let Some(value) = base.union_cells.get(key) {
            add_counts(&mut counts, stored_cell_variables(&key.0, value), -1);
        }
        if let Some(value) = memory.union_cells.get(key) {
            add_counts(&mut counts, stored_cell_variables(&key.0, value), 1);
        }
    }
    counts
}

/// An interned state a cell's load reaches is walked through
/// [`collect_shared_memory_bitvector_variables`], once per session.
pub(in crate::kernel) fn collect_memory_bitvector_variables(
    memory: &SymbolicMemory,
    variables: &mut BTreeSet<Variable>,
) {
    if collecting_connection_variables() {
        return;
    }
    if defer_condition_state() {
        return;
    }

    // A live state's memory is the interned storage its last derivation
    // left, so its variables are that state's remembered counts, counted
    // once per session from its derivation base's: the work of what changed,
    // not of every cell and run slot again on every collection. Where its
    // history reaches no counted state, one of its chain is counted
    // whole: that is the walk every collection of it made, uncharged, before
    // the counts were kept, and it stays uncharged; the steps back to a
    // counted state and the entries they changed are charged, as are the
    // states its cells' loads reach.
    if let Some(shared) = crate::kernel::primitives::interned_storage_of(memory) {
        if EXECUTION_CEILING_ONLY.with(std::cell::Cell::get) {
            variables.extend(memory_execution_variable_bound(
                &shared,
                WholeCount::Uncharged,
            ));
            return;
        }
        extend_with_state_variables(&shared, WholeCount::Uncharged, variables);
        return;
    }
    collect_memory_bitvector_variables_whole(memory, variables);
}

/// [`collect_memory_bitvector_variables`] by visiting every entry of
/// `memory`, for a state no derivation interned. The counts of
/// [`shared_memory_variable_counts`] are built from the same per-entry
/// collectors, so the two agree on every state.
pub(in crate::kernel) fn collect_memory_bitvector_variables_whole(
    memory: &SymbolicMemory,
    variables: &mut BTreeSet<Variable>,
) {
    if collecting_connection_variables() {
        return;
    }
    if defer_condition_state() {
        return;
    }

    for (block, contents) in memory.blocks.iter() {
        match block {
            AddressBase::PureFunctionApplication(application) => {
                for argument in application.arguments() {
                    collect_capture_variables_in_pure_argument(
                        argument,
                        variables,
                        &mut SeenTerms::default(),
                    );
                }
            }
            AddressBase::Symbolic(variable)
            | AddressBase::FunctionSymbolic(variable)
            | AddressBase::ExternalObject(variable) => {
                variables.insert(*variable);
            }
            AddressBase::ContractResult
            | AddressBase::ContractException
            | AddressBase::AggregateReturn { .. }
            | AddressBase::StaticObject { .. }
            | AddressBase::AutomaticLocal { .. }
            | AddressBase::ReferenceCarrier { .. }
            | AddressBase::Concrete(_)
            | AddressBase::StringLiteral { .. }
            | AddressBase::Function(_)
            | AddressBase::ExternalArgument
            | AddressBase::Load(_)
            | AddressBase::SliceData(_)
            | AddressBase::Heap(_)
            | AddressBase::Temporary(_) => {}
        }
        // A memory-havoc marker spells the identity it was minted with in its
        // block name instead of carrying it in a term, so a scan of the
        // state's terms alone does not see it. Reserving it here is what lets
        // every caller that must avoid what a state already mentions -- a
        // branch join's abstraction, a loop head's stream, a constructor
        // witness -- see it without harvesting block names by hand.
        for prefix in ["havoc:", "call-havoc:"] {
            if let Some(index) = block
                .strip_prefix(prefix)
                .and_then(|index| index.parse::<u64>().ok())
            {
                variables.insert(Variable(index));
            }
        }
        collect_machine_term_variables(contents.allocation_size().byte_operand(), false, variables);
    }
    for pointer in memory
        .heap
        .uninitialized_objects
        .keys()
        .chain(memory.heap.initialized.as_map().keys())
    {
        collect_pointer_bitvector_variables(pointer, variables);
    }
    for (pointer, byte) in memory.heap.initialized.partial_map().iter() {
        collect_pointer_bitvector_variables(pointer, variables);
        if let Some(value) = &byte.value {
            collect_program_value_bitvector_variables(value, variables);
        }
    }
    for (pointer, value) in memory.cells.concrete().iter() {
        #[cfg(test)]
        CELLS_COLLECTED.with(|visited| visited.set(visited.get() + 1));
        collect_pointer_bitvector_variables(pointer, variables);
        collect_expression_value_bitvector_variables(value.value(), variables);
    }
    for run in memory.cells.runs() {
        collect_cell_run_bitvector_variables(run, variables);
    }
    for ((pointer, _), value) in memory.union_cells.iter() {
        collect_pointer_bitvector_variables(pointer, variables);
        collect_expression_value_bitvector_variables(value.value(), variables);
    }
}

/// Resource fields read a retained machine word through its operand, as
/// [`ExecutionValue::machine`] gives it, and a pointer through
/// [`crate::kernel::ResourceFieldValues::pointer`], without exporting the
/// field; other fields walk their stored value.
fn collect_resource_field_bitvector_variables(
    fields: &crate::kernel::ResourceFieldValues,
    variables: &mut BTreeSet<Variable>,
) {
    for index in 0..fields.len() {
        match fields
            .retained_program(index)
            .and_then(ExecutionValue::machine)
        {
            Some((_, operand)) => collect_machine_term_variables(operand, false, variables),
            None => match fields.pointer(index) {
                Some(pointer) => collect_written_pointer_bitvector_variables(pointer, variables),
                None => collect_algebraic_value_bitvector_variables(
                    fields.get(index).expect("field index"),
                    variables,
                ),
            },
        }
    }
}

fn collect_expression_value_bitvector_variables(
    value: &ExecutionValue,
    variables: &mut BTreeSet<Variable>,
) {
    if let Some((_, operand)) = value.machine() {
        collect_machine_term_variables(operand, false, variables);
    } else if let Some(pointer) = value.pointer() {
        collect_written_pointer_bitvector_variables(pointer, variables);
    } else {
        collect_program_value_bitvector_variables(&value.native(), variables);
    }
}

pub(crate) fn collect_program_value_bitvector_variables(
    value: &ProgramValue,
    variables: &mut BTreeSet<Variable>,
) {
    match value {
        ProgramValue::PointerInteger(record) => {
            collect_program_value_bitvector_variables(&record.numeric, variables);
            collect_program_value_bitvector_variables(
                &ProgramValue::Pointer(*record.pointer.clone()),
                variables,
            );
        }
        ProgramValue::Parameter(term) => {
            collect_algebraic_term_bitvector_variables(term, variables)
        }
        ProgramValue::Void => {}
        value @ (ProgramValue::Int8(_)
        | ProgramValue::UInt8(_)
        | ProgramValue::Int16(_)
        | ProgramValue::UInt16(_)
        | ProgramValue::Int32(_)
        | ProgramValue::UInt32(_)
        | ProgramValue::Int64(_)
        | ProgramValue::UInt64(_)
        | ProgramValue::Int128(_)
        | ProgramValue::UInt128(_)) => {
            let (_, operand) = value
                .written_integer_operand()
                .expect("retained integer operand");
            collect_machine_term_variables(operand, false, variables)
        }
        ProgramValue::Bool(bits) => collect_bitvector_variables(bits.operand_view(), variables),
        ProgramValue::Float32(bits) => {
            collect_float_variables(
                bits.root(),
                retained_folds::FoldVariableRead::ExpressionFree,
                variables,
            );
        }
        ProgramValue::Float64(bits) => {
            collect_float_variables(
                bits.root(),
                retained_folds::FoldVariableRead::ExpressionFree,
                variables,
            );
        }
        ProgramValue::Pointer(pointer) => {
            collect_written_pointer_bitvector_variables(pointer, variables)
        }
    }
}

/// The addresses and wide-pointer metadata a pointer mentions.
fn collect_written_pointer_bitvector_variables(
    pointer: &Pointer,
    variables: &mut BTreeSet<Variable>,
) {
    for address in pointer.pointers() {
        collect_pointer_bitvector_variables(address, variables);
    }
    for count in pointer.metadata_operands() {
        collect_machine_term_variables(count, false, variables);
    }
}

#[cfg(test)]
mod integer_expression_tests {
    use super::*;

    #[test]
    fn boolean_cast_scope_collectors_keep_the_written_guard_cold() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = Variable(994_129);
        let left: SharedIntegerTerm = IntegerTerm::Variable(variable).into();
        let right: SharedIntegerTerm = IntegerTerm::Constant(0.into()).into();
        let condition = IntegerComparisonOperator::LessEqual.written_lookup(&left, &right);
        let value = ProgramValue::from_written_bool(OldMachineTerm::BoolCast {
            to: MachineIntegerType::UInt8,
            value: condition.clone(),
        });
        let exports = KernelTermExport::machine_export_count();
        let mut integer = BTreeSet::new();
        collect_program_value_integer_variables(&value, &mut integer, &mut Default::default());
        assert_eq!(integer, BTreeSet::from([variable]));

        let mut captures = BTreeSet::new();
        let mut expected = BTreeSet::new();
        collect_condition_capture_variables(
            condition.variable_collection_view(),
            &mut expected,
            &mut Default::default(),
        );
        collect_capture_variables_in_program_value(&value, &mut captures, &mut Default::default());
        assert_eq!(captures, expected);
        let scope = collect_program_value_scope_summary(&value, &mut Default::default());
        assert_eq!(scope.max, variable.0);

        let mut integer_binders = BTreeSet::new();
        let mut machine_binders = BTreeSet::new();
        collect_binder_variables_in_program_value(
            &value,
            &mut integer_binders,
            &mut machine_binders,
            &mut Default::default(),
        );
        assert!(integer_binders.is_empty());
        assert!(machine_binders.is_empty());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn written_algebraic_read_preserves_free_variable_collection_work() {
        let collect = |via_carrier| {
            let _session = crate::kernel::VerificationSession::enter();
            let variable = Variable(994102);
            let algebraic_type = crate::kernel::AlgebraicType::parameter("collection::T".into());
            let pointer = Address::new(AddressBase::Symbolic(variable), AddressOffset::constant(0));
            let point = ProgramPoint::at(&intern_memory(SymbolicMemory::new())).for_exact_read();
            let mut collected = BTreeSet::new();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                execution_variable_ceiling(None, |variables| {
                    if via_carrier {
                        collect_bitvector_variables(
                            &algebraic_read_word(&point, &pointer, &algebraic_type),
                            variables,
                        );
                    } else {
                        let term = AlgebraicTerm {
                            algebraic_type,
                            node: AlgebraicTermNode::MemoryLoad {
                                point,
                                pointer: Box::new(pointer),
                            },
                        };
                        collect_algebraic_term_bitvector_variables(&term, variables);
                    }
                    collected.clone_from(variables);
                })
            });
            assert!(collected.contains(&variable));
            assert!(work > 0, "the selected read point contributes work");
            (collected, work)
        };
        assert_eq!(collect(false), collect(true));
    }

    #[test]
    fn deferred_integer_arithmetic_collects_machine_variables() {
        let variable = Variable(781);
        let expression = SpecIntegerExpression::Negate(Box::new(SpecIntegerExpression::Add(
            Box::new(SpecIntegerExpression::Term(
                IntegerTerm::Constant(1.into()).into(),
            )),
            Box::new(SpecIntegerExpression::FromMachine(Box::new(
                SpecExpression::value(ProgramValue::int32_variable(variable)),
            ))),
        )));
        let mut variables = BTreeSet::new();
        collect_spec_integer_variables(&expression, &mut variables);
        assert_eq!(variables, BTreeSet::from([variable]));
        variables.clear();
        let field = AlgebraicValue::Integer(
            IntegerTerm::from_machine(MachineIntegerType::Int32, OldMachineTerm::var(variable))
                .unwrap(),
        );
        collect_algebraic_value_bitvector_variables(&field, &mut variables);
        assert_eq!(variables, BTreeSet::from([variable]));
    }

    #[test]
    fn integer_binder_collection_shared_dag_has_linear_attempts() {
        let mut attempts_by_depth = Vec::new();
        for depth in [8usize, 16, 32, 64] {
            let mut expression = IntegerTerm::Variable(Variable(4_000_000 + depth as u64));
            for _ in 0..depth {
                let child: SharedIntegerTerm = expression.into();
                expression = IntegerTerm::Add(child.clone(), child);
            }

            let mut integer_variables = BTreeSet::new();
            let mut bitvector_variables = BTreeSet::new();
            let attempts = {
                let _collection_scope = crate::instrumentation::CheckedCollectionScope::new();
                collect_integer_binder_variables(
                    &expression,
                    &mut integer_variables,
                    &mut bitvector_variables,
                );
                crate::instrumentation::checked_collection_attempts()
            };
            assert!(integer_variables.is_empty());
            assert!(bitvector_variables.is_empty());
            attempts_by_depth.push(attempts);
        }

        for pair in attempts_by_depth.windows(2) {
            assert!(
                pair[1] <= pair[0] * 3,
                "shared Integer DAG collector attempts grew superlinearly: {attempts_by_depth:?}"
            );
        }
    }
}

#[cfg(test)]
mod heap_variable_projection_tests {
    use super::*;

    #[cfg(test)]
    mod scaling_tests {
        include!(
            "../../scaling_tests/kernel/reasoning/variable_collection/heap_variable_projection_tests.rs"
        );
    }
}

#[cfg(test)]
mod spec_walk_oracle_tests;

#[cfg(test)]
mod shared_machine_collector_tests;

#[cfg(test)]
mod shared_read_walker_tests {
    use super::*;

    #[test]
    fn stored_address_equality_collection_under_a_binder_keeps_each_declaration() {
        let declarations = [
            ("first", ProgramType::Int32),
            ("second", ProgramType::Int64),
        ];
        let bound = QuantifierBinder::of_height(1);
        let free = Variable(994128);
        for order in [declarations, [declarations[1], declarations[0]]] {
            let _session = crate::kernel::VerificationSession::enter();
            let conditions = order.map(|(name, ty)| {
                let owner = LocalFunctionId::new(None, "address_collection".into());
                let binding = LocalBindingId::new(owner, false, 0, Some(name.into()));
                binding.initialize_program_type(ty);
                let local = Address::new(
                    AddressBase::AutomaticLocal {
                        binding,
                        instance: LocalStorageInstance::Implicit,
                    },
                    AddressOffset::scaled_int32_node(OldMachineTerm::var(*bound), 4),
                );
                StoredConditionTerm::written_address_equal(&local, &Address::symbolic(free))
            });
            for cached in [false, true] {
                for (condition, (name, ty)) in conditions.iter().zip(order) {
                    if cached {
                        let _ = format!("{:?}", condition.producer_view());
                    }

                    let view = condition.variable_collection_view();
                    assert!(visit_checked_condition_inputs(view, |input| {
                        let ConditionInput::PointerEquality(root) = input else {
                            panic!("expected retained equality")
                        };
                        let KernelTermNode::AddressEqual {
                            arguments: [local, other],
                            ..
                        } = root.node()
                        else {
                            panic!("expected the two retained addresses");
                        };
                        let AddressBase::AutomaticLocal { binding, .. } = local.atom() else {
                            panic!("expected the declaration");
                        };
                        assert_eq!(
                            (binding.spelling(), binding.program_type()),
                            (Some(name), Some(ty))
                        );
                        assert_eq!(other.atom(), &AddressBase::Symbolic(free));
                    }));
                    let mut variables = BTreeSet::new();
                    assert!(!collect_stored_condition_index_variables(
                        condition,
                        &mut variables
                    ));
                    assert_eq!(variables, BTreeSet::from([*bound, free]));
                    variables.clear();
                    collect_condition_capture_variables(
                        view,
                        &mut variables,
                        &mut SeenTerms::default(),
                    );
                    assert_eq!(variables, BTreeSet::from([*bound, free]));
                    assert_eq!(
                        collect_condition_scope_summary(view, &mut HashMap::new()).max,
                        free.0
                    );
                    let quantified = Proposition::ForAll {
                        name: BinderName::written("index"),
                        var: bound,
                        sort: Sort::ProgramInt32,
                        body: Box::new(Proposition::condition_is(condition.clone(), true)),
                    };
                    variables.clear();
                    collect_proposition_bitvector_variables(&quantified, &mut variables);
                    assert_eq!(variables, BTreeSet::from([free]));
                    crate::instrumentation::with_run_work_limit(2, || {
                        let _scope = crate::instrumentation::CheckedCollectionScope::new();
                        assert_eq!(
                            collect_condition_scope_summary(view, &mut HashMap::new()).max,
                            0
                        );
                        assert!(crate::instrumentation::checked_collection_exhausted());
                    });
                }
            }
        }
    }

    #[test]
    fn checked_walk_visits_stored_machine_predicates_in_written_order() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let operands = [Variable(994125), Variable(994126)].map(|variable| {
            KernelTerm::variable(KernelType::Program(format.program_type()), variable)
        });
        let roots = [
            KernelTerm::boolean_comparison_raw(
                format,
                crate::kernel::CompareRelation::GreaterEqual,
                operands.clone(),
            ),
            KernelTerm::boolean_overflow_raw(
                format,
                crate::kernel::OverflowOperation::Subtract,
                operands,
            ),
        ];
        for root in &roots {
            let mut visited = Vec::new();
            assert!(visit_checked_condition_inputs(
                BooleanOperandView::Shared(root),
                |input| {
                    let ConditionInput::MachineOperands(sides) = input else {
                        panic!("expected two stored machine operands");
                    };
                    visited.extend(sides.map(|side| *side.variable().unwrap()));
                }
            ));
            assert_eq!(visited, [Variable(994125), Variable(994126)]);
        }
    }

    #[test]
    fn scope_walk_visits_retained_integer_comparison_operands_in_written_order() {
        let _session = crate::kernel::VerificationSession::enter();
        let left: SharedIntegerTerm = IntegerTerm::Variable(Variable(994123)).into();
        let right: SharedIntegerTerm = IntegerTerm::Variable(Variable(994124)).into();
        let root = crate::kernel::IntegerComparisonOperator::GreaterThan
            .written(left.clone(), right.clone())
            .kernel_operand();
        let exports = KernelTermExport::integer_export_count();
        let mut visited = Vec::new();
        assert!(visit_checked_condition_inputs(
            BooleanOperandView::Shared(&root),
            |input| {
                let ConditionInput::IntegerOperands([a, b]) = input else {
                    panic!("expected the two retained comparison operands");
                };
                visited.push([a.clone(), b.clone()]);
            }
        ));
        assert_eq!(visited, [[left, right]]);
        assert_eq!(KernelTermExport::integer_export_count(), exports);
    }

    #[test]
    fn shared_read_integer_carriers_remain_visible_inside_pointer_calls() {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::new(
            AddressBase::PureFunctionApplication(SharedPureApplication::intern(
                "read_address".into(),
                vec![PureFunctionArgument::Integer(
                    IntegerTerm::Variable(Variable(994120)).into(),
                )],
            )),
            AddressOffset::constant(0),
        );
        let native = OldMachineTerm::read_named(
            ProgramPoint::at(&(intern_memory(SymbolicMemory::new()))),
            Box::new(pointer),
            LoadKind::Int32,
        );
        let root = KernelTermImport::default().machine(MachineIntegerType::Int32, &native);
        assert!(matches!(root.node(), KernelTermNode::MemoryLoad { .. }));
        let mut expected = BTreeSet::new();
        collect_bitvector_integer_variables(&native, &mut expected);
        let mut actual = BTreeSet::new();
        let mut seen = SeenTerms::default();
        visit_machine_operand_carrier_leaves(MachineOperandView::Shared(&root), |leaf| {
            collect_operand_integer_variables_seen(leaf, &mut actual, &mut seen);
        });
        assert_eq!(actual, expected);
        assert!(actual.contains(&Variable(994120)));
    }

    #[test]
    fn shared_read_carriers_match_native_addresses_without_export_or_registry() {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::new(
            AddressBase::Symbolic(Variable(994100)),
            AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(994101)), 4),
        );
        let raw = OldMachineTerm::read_named(
            ProgramPoint::at(&(intern_memory(SymbolicMemory::new()))),
            Box::new(pointer),
            LoadKind::Int32,
        );
        let leaf = KernelTermImport::default().machine(MachineIntegerType::Int32, &raw);
        let root = KernelTerm::arithmetic_binary(
            MachineIntegerType::Int32,
            MachineBinaryOp::Add,
            [leaf.clone(), leaf],
        )
        .unwrap();
        let native = OldMachineTerm::written_binary(
            MachineIntegerType::Int32,
            MachineBinaryOp::Add,
            raw.clone(),
            raw,
        );
        crate::kernel::eval::clear_load_variable_registry();
        let mut expected = BTreeSet::new();
        collect_bitvector_variables(&native, &mut expected);
        let exports = KernelTermExport::machine_export_count();
        let mut actual = BTreeSet::new();
        let mut reads = 0;
        visit_machine_operand_carrier_leaves(MachineOperandView::Shared(&root), |leaf| {
            reads += usize::from(leaf.read().is_some());
            collect_operand_bitvector_variables(leaf, &mut actual);
        });
        assert_eq!(actual, expected);
        assert!(actual.contains(&Variable(994100)));
        assert!(actual.contains(&Variable(994101)));
        assert_eq!(reads, 1, "a shared read is selected once");
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[cfg(test)]
mod pointer_equality_tests;

/// A float value's variables in `mode`, read from its root.
fn collect_float_variables(
    root: &KernelTerm,
    mode: retained_folds::FoldVariableRead,
    variables: &mut BTreeSet<Variable>,
) {
    variables.extend(
        retained_folds::common_variables(root, mode, &mut Default::default())
            .iter()
            .copied(),
    );
}

/// The scope summary of a float value, read from its root: its variables,
/// read addresses and arguments, as the written float word holds them.
fn collect_float_scope_summary(
    root: &KernelTerm,
    summaries: &mut ScopeSummaries,
) -> IntegerScopeSummary {
    if checked_collection_checkpoint() {
        return IntegerScopeSummary::default();
    }
    if let Some(argument) = root.written_argument() {
        return collect_scope_summary_in_argument(argument, summaries);
    }
    match root.node() {
        KernelTermNode::FloatLiteral { .. } => IntegerScopeSummary::default(),
        KernelTermNode::Variable(variable) => {
            let mut summary = IntegerScopeSummary::bitvector_variable(*variable);
            if crate::kernel::is_load_variable(variable)
                && let Some((_, pointer)) =
                    crate::kernel::eval::registered_load_for_variable(variable)
            {
                summary.merge(collect_pointer_scope_summary(&pointer, summaries));
            }
            summary
        }
        KernelTermNode::FloatRead(read) => collect_pointer_scope_summary(
            read.parts().1.written().expect("retained read address"),
            summaries,
        ),
        KernelTermNode::FloatNegate { operand } => collect_float_scope_summary(operand, summaries),
        KernelTermNode::FloatBinary { arguments, .. } => {
            let mut summary = IntegerScopeSummary::default();
            for argument in arguments {
                if crate::instrumentation::checked_collection_exhausted() {
                    return IntegerScopeSummary::default();
                }
                summary.merge(collect_float_scope_summary(argument, summaries));
            }
            summary
        }
        KernelTermNode::FloatConvert { operand, .. } => {
            collect_float_operand_scope_summary(operand, summaries)
        }
        KernelTermNode::FloatCall(call) => {
            let mut summary = IntegerScopeSummary::default();
            for (argument, carrier) in call.arguments.iter().zip(&call.shared_machine_arguments) {
                if crate::instrumentation::checked_collection_exhausted() {
                    return IntegerScopeSummary::default();
                }
                summary.merge(match carrier {
                    Some(machine) => collect_machine_scope_summary(machine, summaries),
                    None => collect_float_operand_scope_summary(argument, summaries),
                });
            }
            summary
        }
        KernelTermNode::Match(matched) => {
            retained_matches::scope_summary(matched, summaries, collect_float_operand_scope_summary)
        }
        KernelTermNode::ImportedScalar(input) => {
            collect_bitvector_scope_summary(input.value(), summaries)
        }
        node => unreachable!("float value root {node:?}"),
    }
}

/// A float or machine integer operand of a float producer.
fn collect_float_operand_scope_summary(
    root: &KernelTerm,
    summaries: &mut ScopeSummaries,
) -> IntegerScopeSummary {
    if crate::kernel::FloatOperandView::from_shared(root).is_some() {
        collect_float_scope_summary(root, summaries)
    } else {
        collect_machine_operand_scope_summary(MachineOperandView::Shared(root), summaries)
    }
}

#[cfg(test)]
mod float_scope_summary_tests {
    use super::retained_folds::{FoldVariableRead, collect_argument};
    use super::*;
    use crate::kernel::{
        AlgebraicBitvectorMatchArm, AlgebraicValueType, KernelFloatType, KernelMatch,
        KernelTermImport, PureFunctionArgument, SymbolicMemory, intern_memory,
    };

    const MODES: [FoldVariableRead; 5] = [
        FoldVariableRead::IntegerFree,
        FoldVariableRead::ExpressionFree,
        FoldVariableRead::MachineCapture,
        FoldVariableRead::IntegerBinders,
        FoldVariableRead::MachineBinders,
    ];

    fn variables(ids: &[u64]) -> BTreeSet<Variable> {
        ids.iter().copied().map(Variable).collect()
    }

    /// One float value of each root kind, with the scope maximum and the
    /// free variables (`IntegerFree`, `ExpressionFree`, `MachineCapture`)
    /// each reader must report.
    fn cases(format: KernelFloatType) -> Vec<(&'static str, OldMachineTerm, u64, [Vec<u64>; 3])> {
        let float = |id| OldMachineTerm::var(Variable(id));
        let memory = intern_memory(SymbolicMemory::new().with_block("float-scope", 4).store(
            SymbolicMemory::global_pointer("float-scope"),
            crate::kernel::test_terms::int32_variable_value(997_301),
        ));
        let pointer = Address::new(
            AddressBase::Symbolic(Variable(997_302)),
            AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(997_303)), 4),
        );
        let read = OldMachineTerm::read_named(
            ProgramPoint::at(&memory),
            Box::new(pointer),
            format.load_kind(),
        );
        let (name, other) = match format {
            KernelFloatType::Float32 => ("c_int32_to_float32", "c_float64_to_float32"),
            KernelFloatType::Float64 => ("c_int32_to_float64", "c_float32_to_float64"),
        };
        let literal = match format {
            KernelFloatType::Float32 => OldMachineTerm::literal_word(MachineIntegerType::UInt32, 1),
            KernelFloatType::Float64 => OldMachineTerm::literal_word(MachineIntegerType::UInt64, 1),
        };
        let scrutinee =
            KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)]);
        vec![
            ("literal", literal, 0, [vec![], vec![], vec![]]),
            (
                "variable",
                float(997_310),
                997_310,
                [vec![], vec![997_310], vec![997_310]],
            ),
            (
                "read",
                read.clone(),
                997_303,
                [vec![], vec![997_302, 997_303], vec![997_302, 997_303]],
            ),
            (
                "negate",
                format.written_negate(&float(997_311)),
                997_311,
                [vec![], vec![997_311], vec![997_311]],
            ),
            (
                "binary",
                format.written_binary(
                    crate::kernel::FloatBinaryOperator::Add,
                    [&float(997_312), &read],
                ),
                997_312,
                [
                    vec![],
                    vec![997_302, 997_303, 997_312],
                    vec![997_302, 997_303, 997_312],
                ],
            ),
            (
                "integer conversion",
                OldMachineTerm::PureFunctionApplication {
                    name: name.into(),
                    arguments: vec![OldMachineTerm::var(Variable(997_313))],
                },
                997_313,
                [vec![], vec![997_313], vec![997_313]],
            ),
            (
                "float conversion",
                OldMachineTerm::PureFunctionApplication {
                    name: other.into(),
                    arguments: vec![float(997_314)],
                },
                997_314,
                [vec![], vec![997_314], vec![997_314]],
            ),
            (
                "call",
                OldMachineTerm::ClickFunctionApplication {
                    name: "scale".into(),
                    arguments: vec![
                        PureFunctionArgument::Value(format.value(float(997_315))),
                        PureFunctionArgument::SharedMachine(
                            SharedMachineIntegerTerm::from_shared(
                                MachineIntegerType::Int32,
                                KernelTerm::variable(
                                    KernelType::Program(ProgramType::Int32),
                                    Variable(997_316),
                                ),
                            )
                            .unwrap(),
                        ),
                    ],
                    declared: crate::kernel::DeclaredResultType::int32(),
                },
                997_316,
                [vec![], vec![], vec![997_315, 997_316]],
            ),
            (
                "selection",
                OldMachineTerm::If {
                    condition: StoredConditionTerm::variable(Variable(997_317)),
                    then_term: Box::new(float(997_318)),
                    else_term: Box::new(float(997_319)),
                },
                997_319,
                [
                    vec![],
                    vec![997_318, 997_319],
                    vec![997_317, 997_318, 997_319],
                ],
            ),
            (
                "match",
                OldMachineTerm::AlgebraicMatch {
                    scrutinee: Box::new(scrutinee),
                    arms: vec![AlgebraicBitvectorMatchArm {
                        variant: "Arm".into(),
                        bindings: vec![AlgebraicValue::Program(crate::kernel::int32(
                            OldMachineTerm::var(Variable(997_320)),
                        ))],
                        binding_names: Default::default(),
                        body: format.written_binary(
                            crate::kernel::FloatBinaryOperator::Multiply,
                            [&float(997_321), &float(997_321)],
                        ),
                    }],
                },
                997_321,
                [vec![], vec![997_321], vec![997_320, 997_321]],
            ),
        ]
    }

    #[test]
    fn float_roots_keep_the_scope_and_variables_of_their_written_words() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            for (kind, native, max, [integer, expression, capture]) in cases(format) {
                let value = format.value(native.clone());
                let root = KernelTermImport::default().float(format, &native);
                let summary = collect_program_value_scope_summary(&value, &mut HashMap::new());
                assert_eq!(
                    collect_bitvector_scope_summary(&native, &mut HashMap::new()).max,
                    summary.max,
                    "{format:?} {kind}: parity with the written word"
                );
                assert_eq!(summary.max, max, "{format:?} {kind}: scope maximum");
                assert_eq!(
                    collect_float_scope_summary(&root, &mut HashMap::new()).max,
                    max,
                    "{format:?} {kind}: imported root"
                );
                let argument = PureFunctionArgument::Value(value);
                for mode in MODES {
                    let mut expected = BTreeSet::new();
                    collect_argument(&argument, mode, &mut expected, &mut SeenTerms::default());
                    let mut actual = BTreeSet::new();
                    collect_float_variables(&root, mode, &mut actual);
                    assert_eq!(actual, expected, "{format:?} {kind} {mode:?}: variables");
                    let pinned = match mode {
                        FoldVariableRead::IntegerFree => Some(&integer),
                        FoldVariableRead::ExpressionFree => Some(&expression),
                        FoldVariableRead::MachineCapture => Some(&capture),
                        _ => None,
                    };
                    if let Some(pinned) = pinned {
                        assert_eq!(actual, variables(pinned), "{format:?} {kind} {mode:?}");
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod expression_pointer_value_tests {
    use super::*;
    use crate::kernel::KernelTermImport;

    /// A retained pointer value names the variables its compatibility export
    /// names: the walk reads the borrowed handle.
    #[test]
    fn a_retained_pointer_value_keeps_its_exported_variables() {
        let _session = crate::kernel::VerificationSession::enter();
        let address = |variable| Address::symbolic(Variable(variable));
        let plain = Pointer::new(address(1_099_600), ProgramType::Int32Pointer);
        let mut walked = 0;
        for pointer in [
            plain.clone(),
            plain.clone().with_test_provenance(address(1_099_601)),
            plain.clone().with_address(Address::new(
                AddressBase::Symbolic(Variable(1_099_602)),
                AddressOffset::constant(8),
            )),
            plain.with_element_count(OldMachineTerm::var(Variable(1_099_603))),
        ] {
            let native = ProgramValue::Pointer(pointer);
            let value = ExecutionValue::Shared(
                KernelTermImport::default().argument(&PureFunctionArgument::Value(native.clone())),
            );
            let mut retained = BTreeSet::new();
            collect_expression_value_bitvector_variables(&value, &mut retained);
            let mut exported = BTreeSet::new();
            collect_program_value_bitvector_variables(&value.native(), &mut exported);
            assert_eq!(retained, exported, "{native:?}");
            walked += usize::from(value.pointer().is_some());
        }
        assert!(walked > 0, "no retained pointer was walked");
    }
}

#[cfg(test)]
mod integer_root_tests {
    use super::*;
    use crate::kernel::{IntegerComparisonOperator, KernelIntegerOperator, KernelType};

    /// An Integer comparison's operands, built as kernel roots, give their
    /// variables and their overflow query without a native reading.
    #[test]
    fn integer_roots_are_read_by_node_without_a_native_reading() {
        let _session = crate::kernel::VerificationSession::enter();
        let integer = Variable(1_019_001);
        let word = Variable(1_019_002);
        let format = MachineIntegerType::Int32;
        let observed = SharedIntegerTerm::from(
            IntegerTerm::from_machine(format, OldMachineTerm::var(word)).unwrap(),
        )
        .root()
        .clone();
        let sum = KernelTerm::integer_operation(
            KernelIntegerOperator::Add,
            vec![
                KernelTerm::variable(KernelType::Integer, integer),
                observed.clone(),
            ],
        )
        .unwrap();
        let condition = StoredConditionTerm::integer_comparison(
            IntegerComparisonOperator::LessEqual,
            SharedIntegerTerm::from_root(sum.clone()),
            SharedIntegerTerm::from_root(KernelTerm::integer_literal(7.into())),
        );
        let mut variables = BTreeSet::new();
        collect_boolean_bitvector_variables(condition.operand_view(), &mut variables);
        assert_eq!(variables, BTreeSet::from([integer, word]));
        assert!(!sum.has_cached_native_argument());

        let observed_sum = KernelTerm::integer_operation(
            KernelIntegerOperator::Add,
            vec![observed, KernelTerm::integer_literal(1.into())],
        )
        .unwrap();
        let [upper, _] = crate::kernel::machine_integer::definedness::ordinary_bounds(
            format,
            SharedIntegerTerm::from_root(observed_sum.clone()),
        );
        let query = crate::kernel::machine_integer::definedness::overflow_query_of_integer_bound(
            &upper,
            std::iter::once(format),
        )
        .expect("an addition's overflow query");
        assert_eq!(query.format, format);
        assert!(!observed_sum.has_cached_native_argument());
    }
}
