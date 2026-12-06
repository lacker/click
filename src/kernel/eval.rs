use super::prelude::*;

mod byte_view;
mod expression;
mod retained_expression;
pub(in crate::kernel) use retained_expression::evaluate_expression_value_paths;
mod memory_loads;
pub(in crate::kernel) use memory_loads::{
    ComparisonMemo, operand_mentions_a_memory_load, shared_condition_mentions_a_memory_load,
};
mod operators;
pub(in crate::kernel) mod pointer_tags;
mod statements;
pub(in crate::kernel) mod typed_reads;
mod undefined_site;
pub(in crate::kernel) use statements::{
    end_scope_automatic_lifetimes, missing_aggregate_copy_read_resource,
    rebase_resolved_allocation, refresh_scalar_local_after_memory_store,
    refresh_scalar_local_from_memory, retire_automatic_storage_owner, return_authority_refusal,
    uint64_allocation_size_bytes_are_exact, without_read_step_results,
};
pub(crate) use undefined_site::{
    UndefinedBehaviorSite, locate_undefined_behavior, locate_undefined_behavior_in_condition,
};

thread_local! {
    static IN_CONDITIONAL_OPERAND: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// An unresolved safety check in this operand is owed under the condition
/// that selected it. The caller attaches those already evaluated conditions.
fn evaluate_conditional_operand<T>(evaluate: impl FnOnce() -> T) -> T {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            IN_CONDITIONAL_OPERAND.set(self.0);
        }
    }
    let _restore = Restore(IN_CONDITIONAL_OPERAND.replace(true));
    evaluate()
}

/// A conditional operand owes its arithmetic bounds only when it executes.
/// The caller supplies the facts just produced by evaluating the condition,
/// before executing the selected operand. Its result and later facts cannot
/// justify an earlier operation.
fn guard_conditional_arithmetic(prefix: &ExecutionFacts, obligations: &mut [ProofObligation]) {
    let is_arithmetic = |bound: &ProofObligation| {
        bound.float_to_integer_bound || bound.unsigned_divisor || bound.signed_arithmetic_bound
    };
    if prefix.is_empty() || !obligations.iter().any(is_arithmetic) {
        return;
    }
    let guards = prefix
        .iter()
        .filter_map(|fact| {
            crate::instrumentation::record_deterministic_work(1);
            let proposition = fact.proposition();
            (fact.is_public()
                && !fact.is_certified()
                && matches!(proposition, Proposition::ConditionIs(..)))
            .then_some(proposition)
        })
        .collect::<Vec<_>>();
    if guards.is_empty() {
        return;
    }
    for obligation in obligations.iter_mut().filter(|bound| is_arithmetic(bound)) {
        *obligation = obligation.clone().map_proposition(|goal| {
            guards.iter().rev().fold(goal, |body, guard| {
                crate::instrumentation::record_deterministic_work(1);
                Proposition::Implies(Box::new((*guard).clone()), Box::new(body))
            })
        });
    }
}

/// Retain each sequential volatile access as a unique, kernel-certified fact.
/// The event id is allocated from the execution's existing fresh-variable
/// stream, so repeated accesses remain distinct even when they have the same
/// address and value. This is deliberately an access trace only: it does not
/// model threads, atomicity, signals, or external device state.
///
/// The id comes through [`ExecutionBudget::allocate_kernel_variable`] like
/// every other kernel allocation. It used to be taken by incrementing the
/// counter directly, which skipped the range check: a long enough run of
/// volatile accesses walked the counter past the ceiling into the ranges the
/// surface's quantifier and binder variables reserve, silently, instead of
/// refusing.
fn volatile_access_fact(
    budget: &mut ExecutionBudget,
    kind: VolatileAccessKind,
    pointer: Address,
    value_type: ProgramType,
    value: impl Into<crate::kernel::StoredProgramValue>,
) -> ExecutionResult<ExecutionPureFact> {
    crate::instrumentation::record_deterministic_work(1);
    let id = VolatileEventId(budget.allocate_kernel_variable()?.0);
    Ok(ExecutionPureFact::certified(Proposition::VolatileAccess(
        std::sync::Arc::new(VolatileAccess {
            id,
            kind,
            pointer,
            value_type,
            value: value.into(),
        }),
    )))
}

#[cfg(test)]
pub(in crate::kernel) use byte_view::{ContainingIntegerCell, integer_cell_byte};
pub(in crate::kernel) use byte_view::{
    assemble_declared_uint32_after_byte_store, byte_view_load_value, containing_integer_cell,
    declared_uint32_read_representation, indexed_uint32_byte_read, integer_cell_with_byte,
    known_integer_byte, mask_byte,
};
pub(super) use expression::*;
#[cfg(test)]
pub(in crate::kernel) use memory_loads::abstract_value_source;
#[cfg(test)]
pub(crate) use memory_loads::canonical_cell_load;
pub(crate) use memory_loads::canonical_condition;
pub(crate) use memory_loads::canonical_condition_fact;
#[cfg(test)]
pub(crate) use memory_loads::canonical_form_of_load;
pub(crate) use memory_loads::canonical_term;
pub(crate) use memory_loads::canonicalized_offset_index_term;
pub(crate) use memory_loads::check_canonical_at_creation;
#[cfg(test)]
pub(crate) use memory_loads::count_canonical_at_creation_violations;
#[cfg(test)]
pub(crate) use memory_loads::duplicate_read_names;
#[cfg(test)]
pub(super) use memory_loads::evaluate_logical_memory_load_paths;
#[cfg(test)]
pub(super) use memory_loads::evaluate_memory_load_paths;
pub(crate) use memory_loads::is_load_variable;
pub(crate) use memory_loads::is_load_variable_defining_fact;
#[cfg(test)]
pub(crate) use memory_loads::is_store_fact;
#[cfg(test)]
pub(crate) use memory_loads::load_registry_entry_count;
pub(crate) use memory_loads::load_term_access_width_at;
#[cfg(test)]
pub(crate) use memory_loads::load_variable_fact_census;
#[cfg(test)]
pub(crate) use memory_loads::load_variable_for_cell;
#[cfg(test)]
pub(crate) use memory_loads::load_variable_for_cell_with_origin;
pub(crate) use memory_loads::load_variable_for_exact_cell;
pub(crate) use memory_loads::load_variable_for_term;
pub(crate) use memory_loads::loaded_pointer_predates_block;
pub(crate) use memory_loads::loaded_pointer_stored_address;
pub(in crate::kernel) use memory_loads::memory_shown_cell_value;
pub(in crate::kernel) use memory_loads::mint_load_variable_at;
#[cfg(test)]
pub(crate) use memory_loads::mixed_read_names;
pub(in crate::kernel) use memory_loads::observed_scalar_read_width;
pub(crate) use memory_loads::offsets_have_same_canonical_form;
#[cfg(test)]
pub(crate) use memory_loads::proposition_mentions_scalar_read;
#[cfg(test)]
pub(crate) use memory_loads::read_access_width;
pub(crate) use memory_loads::read_over_write_execution_value;
#[cfg(test)]
pub(crate) use memory_loads::record_load_variable_defining_fact;
pub(in crate::kernel) use memory_loads::record_read_access_width;
pub(crate) use memory_loads::registered_load_bytes_for_variable;
pub(crate) use memory_loads::registered_load_for_variable;
#[cfg(test)]
pub(crate) use memory_loads::registered_load_origin_for_variable;
#[cfg(test)]
pub(crate) use memory_loads::scalar_read_for_exact_cell;
pub(in crate::kernel) use memory_loads::select_graph_scalar_reads;
pub(in crate::kernel) use memory_loads::term_mentions_a_memory_load;
pub(crate) use memory_loads::terms_have_same_canonical_form;
pub(crate) use memory_loads::viewed_as_memory_load;
pub(in crate::kernel) use memory_loads::with_read_over_write_operand;
pub(crate) use memory_loads::{LOAD_VARIABLE_RANGE, proposition_mentions_load_variable};
pub(crate) use memory_loads::{
    LoadRegistryState, begin_load_origin_epoch, capture_load_variable_registry,
    clear_load_canonicalization_caches, clear_load_variable_registry,
    restore_load_variable_registry,
};
pub(in crate::kernel) use memory_loads::{
    RewrittenScalarRead, scalar_read_origin_for_cell, select_exact_scalar_cell,
    written_read_observation,
};
pub(crate) use memory_loads::{
    ScalarReadObservation, is_selected_scalar_read, latest_scalar_read_observation,
    registered_scalar_read_term, scalar_read_for_exact_cell_at, scalar_read_observation,
};
pub(crate) use memory_loads::{
    arithmetic_comparison_form, comparison_form, comparison_identity_of_exact_read,
    holds_by_read_over_write, literal_form, read_over_write_value,
};
pub(in crate::kernel) use memory_loads::{
    cached_symbolic_storage_cell_value, symbolic_storage_cell_value,
};
pub(crate) use memory_loads::{
    canonical_cell_value, canonical_form_of_load_at, canonical_form_of_load_at_width,
    point_named_pointer_cell_read,
};
pub(super) use memory_loads::{
    canonical_offset_term, evaluate_exact_logical_memory_load, evaluate_indexed_read,
    evaluate_logical_memory_load_paths_at, evaluate_retained_indexed_read,
    evaluate_retained_memory_load_paths, evaluate_spec_memory_load_paths, symbolic_load_value,
};
pub(crate) use memory_loads::{latest_pointer_read_observation, latest_wide_load_observation};
#[cfg(test)]
pub(super) use memory_loads::{load_substitution_term_visits, reset_load_substitution_term_visits};
#[cfg(test)]
pub(crate) use memory_loads::{load_variable_registry_len, with_load_variable_registry_capacity};
pub(crate) use memory_loads::{
    loaded_pointer_read_heap_identities, loaded_pointer_read_predates_block,
    record_pointer_load_source, typed_pointer_read_variable,
};
pub(in crate::kernel) use memory_loads::{observe_entry_integer_cell, point_named_cell_load};
pub(crate) use memory_loads::{
    registered_load_kind_for_variable, registered_load_origin_term_for_variable,
    registered_load_term_for_variable,
};
pub(crate) use memory_loads::{
    registered_load_origin_point_for_variable, registered_load_point_for_variable,
};
pub(super) use operators::pointer_offset_by_bytes_paths;
pub(super) use operators::*;
#[cfg(test)]
pub(super) use statements::execute_execution_statement;
pub(super) use statements::memory_write_storage_outcome;
#[cfg(test)]
pub(super) use statements::paths_after_scope_exit;
#[cfg(test)]
pub(crate) use statements::resolve_pending_heap_allocations;
pub(crate) use statements::resolve_pending_heap_allocations_with;
pub(super) use statements::{
    StatementJudgment, execute_execution_statement_paths, execute_loop_iteration_paths,
    execute_statement_paths, execute_statement_paths_with_prefix,
};
pub(super) use statements::{sync_retained_stack_local, sync_stack_local};

pub(crate) use memory_loads::{
    call_kept_pointer_read_source, call_kept_scalar_read_source, pointer_read_over_immediate_store,
    pointer_read_over_write_program_value, stored_slice_of_load,
};

#[cfg(test)]
pub(crate) use memory_loads::slice_read_over_write_value;

pub(crate) use memory_loads::loaded_pointer_stored_block;

pub(in crate::kernel) type ExecutionValuePath = ExpressionPath<ExecutionValue>;

#[cfg(test)]
mod volatile_access_tests;
