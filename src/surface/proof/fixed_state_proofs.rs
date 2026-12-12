use super::*;

pub(in crate::surface) mod conversion_conditions;
mod have_proofs;
mod path_condition;
mod theorem_application;

use conversion_conditions::{
    StatedForm, StatedSite, describe_dropped_fold_body, refuse_unproved_conversion_bounds,
};

pub(super) use have_proofs::{
    FixedStateLowering, capture_fixed_state_algebraic_expression,
    capture_fixed_state_algebraic_expression_with_values, capture_fixed_state_algebraic_value,
    capture_fixed_state_integer_expression, capture_fixed_state_integer_expression_with_guards,
    capture_resource_field_initializer, finish_ordered_proof_units,
    lower_fixed_state_interface_join_proposition, lower_fixed_state_proposition,
    lower_fixed_state_proposition_with_algebraic_values,
    lower_fixed_state_proposition_with_assumptions,
    lower_fixed_state_proposition_with_assumptions_recording_introductions,
    lower_fixed_state_proposition_with_integer_values,
    lower_fixed_state_proposition_with_proof_locals, reverse_kernel_equality,
    reverse_surface_equality,
};
pub(in crate::surface) use have_proofs::{
    FixedStateLoweringOptions, StatedPropositionRefusal,
    capture_fixed_state_retained_expression_with_guards, evaluate_expression_with_binding_policy,
    evaluate_fixed_state_array_ref_through_kernel, evaluate_fixed_state_program_value,
    evaluate_program_expression_through_kernel, evaluate_resource_argument_through_kernel,
    evaluate_resource_fragment_through_kernel,
    lower_fixed_state_proposition_retaining_requirements,
    lower_fixed_state_proposition_through_kernel,
    lower_fixed_state_proposition_through_kernel_with,
    lower_fixed_state_proposition_through_kernel_with_introductions, lower_stated_proposition,
    lower_stated_proposition_retaining_requirements,
};
pub(super) use path_condition::path_condition_equivalent;
pub(super) use theorem_application::*;
