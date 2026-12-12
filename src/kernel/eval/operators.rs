use super::*;
use crate::kernel::OldMachineTerm;
use crate::kernel::binary_term;
use crate::kernel::constant_u32;
use crate::kernel::machine_integer::comparison::condition_for_operand_views;
use crate::kernel::reasoning::path_facts::element_count_from_byte_operand;
use crate::kernel::{IntegerCastMode, OffsetTree, OffsetView, RetainedInt64, RetainedUInt64};

pub(super) mod division_domains;
#[cfg(test)]
mod signed_literal_shift_scaling_tests {
    include!("../../scaling_tests/kernel/eval/operators/signed_literal_shifts.rs");
}
mod narrow_arithmetic;
mod spec_arithmetic;
pub(in crate::kernel) use narrow_arithmetic::{
    apply_rust_narrow_signed_division, is_narrow_format, native_narrow_binary, native_narrow_not,
};
pub(in crate::kernel) use spec_arithmetic::{
    SpecDivision, apply_spec_machine_arithmetic, apply_spec_rust_shift,
};

type ValidShiftCountEvaluator = fn(
    OldMachineTerm,
    OldMachineTerm,
    ExecutionFacts,
    Vec<ProofObligation>,
    &PureFactContext,
    bool,
) -> Vec<ExpressionPath>;

fn program_type_mismatch_expression_path(
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
) -> ExpressionPath {
    ExpressionPath {
        outcome: ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
        facts,
        obligations,
    }
}

/// Whether an operand is a wide pointer, which no thin-pointer operator
/// reads (`design/rust-slice-values.md`): its address and count are read
/// as `s.as_ptr()` and `s.len()`, never through the slice itself.
fn is_wide_pointer_value(value: &ProgramValue) -> bool {
    matches!(value, ProgramValue::Pointer(pointer) if pointer.is_wide())
}

/// The refusal of a thin-pointer operator given a wide pointer.
fn thin_pointer_required_path(
    operation: &'static str,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
) -> ExpressionPath {
    ExpressionPath {
        outcome: ExpressionOutcome::RuntimeError(RuntimeError::ThinPointerRequired { operation }),
        facts,
        obligations,
    }
}

/// Splits an operation on `undefined`, the condition under which it has
/// `behavior`. A decided condition keeps one side. An undecided one
/// continues `defined` under the condition's negation, followed by the
/// undefined path under the condition itself.
pub(super) fn split_on_undefined_behavior<V>(
    undefined: impl Into<StoredConditionTerm>,
    behavior: UndefinedBehavior,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    defined: impl FnOnce(ExecutionFacts, Vec<ProofObligation>) -> Vec<ExpressionPath<V>>,
) -> Vec<ExpressionPath<V>> {
    let undefined = undefined.into();
    let decision = decide_stored_with_facts(assumptions, &facts, &undefined);
    match decision {
        Some(true) => vec![ExpressionPath {
            outcome: ExpressionOutcome::UndefinedBehavior(behavior),
            facts,
            obligations,
        }],
        Some(false) => defined(facts, obligations),
        None => {
            if let Some(requirement) =
                conditional_signed_overflow_requirement(undefined.producer_view())
            {
                let mut obligations = obligations;
                obligations.push(requirement);
                return defined(facts, obligations);
            }
            let mut defined_facts = facts.clone();
            add_arithmetic_branch_fact(&mut defined_facts, assumptions, undefined.clone(), false)
                .expect("an undecided undefined-behavior condition should be consistent");
            let mut undefined_facts = facts;
            add_arithmetic_branch_fact(&mut undefined_facts, assumptions, undefined, true)
                .expect("an undecided undefined-behavior condition should be consistent");
            let mut paths = defined(defined_facts, obligations.clone());
            paths.push(ExpressionPath {
                outcome: ExpressionOutcome::UndefinedBehavior(behavior),
                facts: undefined_facts,
                obligations,
            });
            paths
        }
    }
}

/// Prepare the straight-line signed arithmetic domain from the evaluated
/// operands, before the inline check simplifies them under known facts.
pub(super) fn retained_signed_arithmetic_requirement(
    format: MachineIntegerType,
    op: MachineBinaryOp,
    [left, right]: [MachineOperandView<'_>; 2],
    assumptions: &PureFactContext,
) -> Option<ProofObligation> {
    if !retains_written_statement_domains(assumptions) {
        return None;
    }
    Some(signed_arithmetic_requirement(format, op, [left, right]))
}

pub(super) fn signed_arithmetic_requirement(
    format: MachineIntegerType,
    op: MachineBinaryOp,
    [left, right]: [MachineOperandView<'_>; 2],
) -> ProofObligation {
    let goal = Proposition::signed_arithmetic_domain_views(format, op, left, right);
    let context = match op {
        MachineBinaryOp::Add => "signed addition requires a representable result",
        MachineBinaryOp::Subtract => "signed subtraction requires a representable result",
        MachineBinaryOp::Multiply => "signed multiplication requires a representable result",
        _ => unreachable!("signed arithmetic domain requires a ring operator"),
    };
    let mut obligation = ProofObligation::verification_condition(goal)
        .with_context(context)
        .with_statement_entry_required(true);
    obligation.signed_arithmetic_bound = true;
    obligation
}

#[cfg(test)]
#[test]
fn signed_arithmetic_obligations_keep_the_original_operands_when_a_fact_proves_them() {
    let _session = crate::kernel::VerificationSession::enter();
    let x = OldMachineTerm::var(Variable(994733));
    let two = OldMachineTerm::constant(2);
    let unknown = PureFactContext::new().retaining_written_statement_domains();
    let known = unknown.clone().assume_condition(
        StoredConditionTerm::int32_equal(x.clone(), OldMachineTerm::constant(7)),
        true,
    );
    type Apply = fn(
        OldMachineTerm,
        OldMachineTerm,
        ExecutionFacts,
        Vec<ProofObligation>,
        &PureFactContext,
    ) -> Vec<ExpressionPath>;
    let operators: [(MachineBinaryOp, Apply); 3] = [
        (MachineBinaryOp::Add, apply_program_int32_add),
        (MachineBinaryOp::Subtract, apply_program_int32_subtract),
        (MachineBinaryOp::Multiply, apply_program_int32_multiply),
    ];
    for (op, apply) in operators {
        let prepare = |facts: &PureFactContext| {
            let [path]: [ExpressionPath; 1] = apply(
                x.clone(),
                two.clone(),
                ExecutionFacts::new(),
                Vec::new(),
                facts,
            )
            .try_into()
            .expect("one conditional arithmetic path");
            assert_eq!(path.obligations.len(), 1);
            assert!(!path.obligations[0].is_assumable());
            path
        };
        let before = prepare(&unknown);
        let after = prepare(&known);
        assert_eq!(before.outcome, after.outcome);
        assert_eq!(before.obligations, after.obligations);
        assert_eq!(
            before.obligations[0].proposition(),
            &Proposition::signed_arithmetic_domain(MachineIntegerType::Int32, op, &x, &two),
        );
    }
}

/// Keep the undecided overflow check on the value path of a conditional
/// operand. A caller that evaluates a branch will prefix its requirement
/// with the branch facts before merging the paths.
fn conditional_signed_overflow_requirement(
    overflow: crate::kernel::BooleanOperandView<'_>,
) -> Option<ProofObligation> {
    if !IN_CONDITIONAL_OPERAND.get() {
        return None;
    }
    let (format, operation, [left, right]) = overflow.overflow()?;
    let op = match operation {
        OverflowOperation::Add => MachineBinaryOp::Add,
        OverflowOperation::Multiply => MachineBinaryOp::Multiply,
        _ => return None,
    };
    let goal = Proposition::signed_arithmetic_domain_views(format, op, left, right);
    let mut obligation = ProofObligation::verification_condition(goal)
        .with_context("signed overflow in a conditional operand must be ruled out");
    obligation.signed_arithmetic_bound = true;
    Some(obligation)
}

#[cfg(test)]
#[test]
fn conditional_overflow_obligations_keep_the_shared_arithmetic_operands() {
    use crate::kernel::{KernelTerm, KernelTermExport, KernelTermImport, MachineOperandView};
    let _session = crate::kernel::VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let x = OldMachineTerm::var(Variable(994732));
    let product = OldMachineTerm::multiply(x.clone(), x.clone());
    let roots = [&product, &x].map(|term| {
        KernelTermImport::default()
            .machine_arithmetic(format, term)
            .unwrap()
    });
    for (operation, op) in [
        (OverflowOperation::Add, MachineBinaryOp::Add),
        (OverflowOperation::Multiply, MachineBinaryOp::Multiply),
    ] {
        let source = StoredConditionTerm::from_root(KernelTerm::boolean_overflow_raw(
            format,
            operation,
            roots.clone(),
        ))
        .unwrap();
        assert!(conditional_signed_overflow_requirement(source.producer_view()).is_none());
        let before = KernelTermExport::machine_export_count();
        let obligation = evaluate_conditional_operand(|| {
            conditional_signed_overflow_requirement(source.producer_view())
        })
        .unwrap();
        let [left, right] = roots.each_ref().map(MachineOperandView::Shared);
        let expected = Proposition::signed_arithmetic_domain_views(format, op, left, right);
        assert_eq!(obligation.proposition, expected);
        assert!(obligation.signed_arithmetic_bound);

        assert_eq!(KernelTermExport::machine_export_count(), before);
    }
}

/// Publish arithmetic branch evidence using ordinary propositions. The old
/// overflow query remains an implementation detail of the interval checker.
fn add_arithmetic_branch_fact(
    facts: &mut ExecutionFacts,
    assumptions: &PureFactContext,
    condition: impl Into<StoredConditionTerm>,
    value: bool,
) -> Option<()> {
    let condition = condition.into();
    if let Some((format, op, [left, right])) = condition.producer_view().overflow() {
        let domain =
            if let Some(operation) = crate::kernel::machine_integer::Operation::from_overflow(op) {
                Some(Proposition::signed_arithmetic_domain_views(
                    format,
                    crate::kernel::machine_integer::representation::machine_binary_op_of(operation),
                    left,
                    right,
                ))
            } else if op == OverflowOperation::ShiftLeft {
                Some(Proposition::condition_is(
                    StoredConditionTerm::signed_shift_result_fits_views(format, left, right, false),
                    true,
                ))
            } else {
                None
            };
        if let Some(domain) = domain {
            return add_path_fact(
                facts,
                assumptions,
                if value {
                    Proposition::Not(Box::new(domain))
                } else {
                    domain
                },
            );
        }
    }
    add_condition_path_fact(facts, assumptions, condition, value)
}

fn pointer_types_compatible(left: &Pointer, right: &Pointer) -> bool {
    left.program_type()
        .pointer_types_compatible(right.program_type())
        || left.is_null()
        || right.is_null()
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ScalarWidth {
    Int32,
    UInt32,
    Int64,
    UInt64,
}

#[derive(Clone, Copy)]
pub(in crate::kernel) enum BitwiseOperation {
    And,
    Or,
    Xor,
}

/// The format of a C integer operation on `left` and `right`: the usual
/// arithmetic conversions (`conversion::usual_arithmetic_format`), a
/// `_Bool` operand read as its 0-or-1 `uint8` value. `None` unless both are
/// integers of at most 64 bits.
fn scalar_width(left: &ProgramValue, right: &ProgramValue) -> Option<ScalarWidth> {
    let format = |value: &ProgramValue| match value {
        ProgramValue::Bool(_) => Some(MachineIntegerType::UInt8),
        crate::kernel::integer64_c_value!(_) => {
            MachineIntegerType::from_program_type(value.program_type())
        }
        _ => None,
    };
    Some(
        match crate::kernel::machine_integer::conversion::usual_arithmetic_format(
            format(left)?,
            format(right)?,
        )? {
            MachineIntegerType::Int32 => ScalarWidth::Int32,
            MachineIntegerType::UInt32 => ScalarWidth::UInt32,
            MachineIntegerType::Int64 => ScalarWidth::Int64,
            MachineIntegerType::UInt64 => ScalarWidth::UInt64,
            _ => unreachable!("the usual arithmetic conversions give a 32- or 64-bit format"),
        },
    )
}

impl ScalarWidth {
    /// The format an operation at this width converts its operands to.
    fn format(self) -> MachineIntegerType {
        match self {
            Self::Int32 => MachineIntegerType::Int32,
            Self::UInt32 => MachineIntegerType::UInt32,
            Self::Int64 => MachineIntegerType::Int64,
            Self::UInt64 => MachineIntegerType::UInt64,
        }
    }
}

// Integer promotions turn a boolean rvalue into int before an ordinary
// scalar operation. Keep pointer cases outside this conversion: a boolean
// variable is not a null pointer constant, and boolean pointer arithmetic is
// outside the supported C subset.
fn promote_program_bool_scalar_operands(
    left: ProgramValue,
    right: ProgramValue,
) -> (ProgramValue, ProgramValue) {
    let left = left.numeric_value().clone();
    let right = right.numeric_value().clone();
    if scalar_width(&left, &right).is_none() {
        return (left, right);
    }
    // Rule C1: the promoted `Bool` is its cast to `int32`.
    let promote = |value| match value {
        ProgramValue::Bool(bits) => int32(OldMachineTerm::bool_word_as(
            MachineIntegerType::Int32,
            bits.old_form(),
        )),
        value => value,
    };
    (promote(left), promote(right))
}

pub(super) fn coerce_program_float_operands(
    left: &ProgramValue,
    right: &ProgramValue,
    obligations: &[ProofObligation],
    assumptions: &PureFactContext,
) -> Option<(
    ProgramValue,
    ProgramValue,
    ProgramType,
    Vec<ProofObligation>,
)> {
    let target_type = if matches!(left, ProgramValue::Float64(_))
        || matches!(right, ProgramValue::Float64(_))
    {
        ProgramType::Float64
    } else if matches!(left, ProgramValue::Float32(_)) || matches!(right, ProgramValue::Float32(_))
    {
        ProgramType::Float32
    } else {
        return None;
    };
    let mut obligations = obligations.to_vec();
    let left =
        coerce_program_value_to_type(left.clone(), target_type, &mut obligations, assumptions)?;
    let right =
        coerce_program_value_to_type(right.clone(), target_type, &mut obligations, assumptions)?;
    Some((left, right, target_type, obligations))
}

fn apply_program_float_binary(
    left: ProgramValue,
    right: ProgramValue,
    target_type: ProgramType,
    operator: FloatBinaryOperator,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
) -> Vec<ExpressionPath> {
    let outcome = crate::kernel::FloatOperandView::from_value(&left)
        .filter(|left| left.format().program_type() == target_type)
        .zip(crate::kernel::FloatOperandView::from_value(&right))
        .and_then(|(left, right)| left.evaluated_binary(operator, right))
        .map(|root| {
            ExpressionOutcome::Value(
                crate::kernel::execution_value::ExecutionValue::from(root).into_native(),
            )
        })
        .unwrap_or(ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch));
    vec![ExpressionPath {
        outcome,
        facts,
        obligations,
    }]
}

pub(super) fn apply_program_float_comparison(
    left: ProgramValue,
    right: ProgramValue,
    target_type: ProgramType,
    operator: ComparisonOperator,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    let negated = operator == ComparisonOperator::NotEqual;
    let predicate = if negated {
        ComparisonOperator::Equal
    } else {
        operator
    };
    let condition = crate::kernel::FloatOperandView::from_value(&left)
        .filter(|left| left.format().program_type() == target_type)
        .zip(crate::kernel::FloatOperandView::from_value(&right))
        .and_then(|(left, right)| left.program_comparison(predicate, right))
        .and_then(StoredConditionTerm::from_root);
    let Some(condition) = condition else {
        return vec![program_type_mismatch_expression_path(facts, obligations)];
    };
    condition_as_program_int32_paths_valued(condition, facts, obligations, assumptions, negated)
}

pub(in crate::kernel) fn evaluate_program_add_paths(
    state: &ExecutionState,
    left: &ProgramExpression,
    right: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    let mut paths = Vec::new();
    let left_step_width = program_expression_pointer_step_width(state, left);
    let right_step_width = program_expression_pointer_step_width(state, right);
    for mut left_path in evaluate_expression_value_paths(state, left, assumptions, budget)? {
        retained_expression::refuse_freed_pointer(state, &mut left_path, assumptions);
        let ExpressionPath {
            outcome: left_outcome,
            facts: left_facts,
            obligations: left_obligations,
        } = left_path;

        let left = match left_outcome {
            ExpressionOutcome::Value(value) => value,
            ExpressionOutcome::UndefinedBehavior(undefined_behavior) => {
                paths.push(ExpressionPath {
                    outcome: ExpressionOutcome::UndefinedBehavior(undefined_behavior),
                    facts: left_facts,
                    obligations: left_obligations,
                });
                continue;
            }
            ExpressionOutcome::RuntimeError(error) => {
                paths.push(ExpressionPath {
                    outcome: ExpressionOutcome::RuntimeError(error),
                    facts: left_facts,
                    obligations: left_obligations,
                });
                continue;
            }
        };

        let right_assumptions =
            assumptions_with_path_context(assumptions, &left_facts, &left_obligations);
        let native_left = std::cell::OnceCell::new();
        for mut right_path in
            evaluate_expression_value_paths(state, right, &right_assumptions, budget)?
        {
            retained_expression::refuse_freed_pointer(state, &mut right_path, assumptions);
            let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations(
                &left_facts,
                &left_obligations,
                &right_path.facts,
                &right_path.obligations,
                assumptions,
            ) else {
                continue;
            };

            let right = match right_path.outcome {
                ExpressionOutcome::Value(value) => value,
                ExpressionOutcome::UndefinedBehavior(undefined_behavior) => {
                    paths.push(ExpressionPath {
                        outcome: ExpressionOutcome::UndefinedBehavior(undefined_behavior),
                        facts,
                        obligations,
                    });
                    continue;
                }
                ExpressionOutcome::RuntimeError(error) => {
                    paths.push(ExpressionPath {
                        outcome: ExpressionOutcome::RuntimeError(error),
                        facts,
                        obligations,
                    });
                    continue;
                }
            };

            if let Some((pointer, offset, step_width)) = retained_match_pointer_add_operands(
                &left,
                &right,
                left_step_width,
                right_step_width,
            ) {
                paths.extend(pointer_offset_by_elements_paths(
                    state,
                    gnu_void_arithmetic_operand(pointer),
                    offset,
                    step_width,
                    false,
                    false,
                    facts,
                    obligations,
                    assumptions,
                ));
                continue;
            }
            paths.extend(
                apply_program_add(
                    state,
                    native_left
                        .get_or_init(|| left.clone().into_native())
                        .clone(),
                    right.into_native(),
                    left_step_width,
                    right_step_width,
                    facts,
                    obligations,
                    assumptions,
                )
                .into_iter()
                .map(fold_program_int32_constant_increment),
            );
        }
    }

    budget.check_path_width(paths.len())?;
    Ok(paths)
}

/// A simple match with a symbolic scrutinee and no read operands needs no
/// selected-read canonicalization before it forms a signed displacement.
fn retained_match_pointer_add_operands<'a>(
    left: &'a ExecutionValue,
    right: &'a ExecutionValue,
    left_step_width: Option<u32>,
    right_step_width: Option<u32>,
) -> Option<(Pointer, MachineOperandView<'a>, u32)> {
    for (pointer, index, step_width) in [
        (left, right, left_step_width),
        (right, left, right_step_width),
    ] {
        if let Some(pointer) = pointer.pointer()
            && let Some(root) = index.shared()
            && let KernelTermNode::Match(matched) = root.node()
            && matches!(matched.arguments[0].node(), KernelTermNode::Variable(_))
            && matched.has_simple_int32_arms()
            && !root.has_machine_reads()
        {
            return Some((
                pointer.clone(),
                MachineOperandView::Shared(root),
                pointer_value_step_width(pointer, step_width)?,
            ));
        }
    }
    None
}

/// A C int32 sum `(x + a) + b` of constants whose signed sum is an int32 is
/// `x + (a + b)`, both as bits and, on a path where the add did not
/// overflow, as integers. Folding keeps a value incremented N times one node
/// deep, where it was an N-deep term each later overflow decision ranged.
/// Only executed C folds: a written proposition is lowered through
/// [`apply_program_add`] directly and keeps the shape its proof names, in which a
/// compound operand can be an opaque affine atom.
pub(super) fn fold_program_int32_constant_increment(mut path: ExpressionPath) -> ExpressionPath {
    if let ExpressionOutcome::Value(ProgramValue::Int32(word)) = &path.outcome
        && let Some((MachineIntegerType::Int32, MachineBinaryOp::Add, operands)) =
            MachineOperandView::Shared(word.operand_root()).binary()
        && let Some((inner, sum)) = combined_int32_increment(operands)
    {
        path.outcome = ExpressionOutcome::Value(int32(OldMachineTerm::add(
            inner.written_predicate_operand().into_owned(),
            OldMachineTerm::constant(sum),
        )));
    }
    path
}

/// Combine executed increments only when their signed sum is representable.
/// The original additions keep their own overflow obligations.
pub(super) fn combined_int32_increment(
    [base, increment]: [MachineOperandView<'_>; 2],
) -> Option<(MachineOperandView<'_>, u32)> {
    let (MachineIntegerType::Int32, MachineBinaryOp::Add, [inner, addend]) = base.binary()? else {
        return None;
    };
    let sum = (addend.written_word32()? as i32).checked_add(increment.written_word32()? as i32)?;
    Some((inner, sum as u32))
}

/// Preserve only a producer-retained carrier through tag operations. The
/// numeric address graph may justify bit identities but cannot supply it.
/// Lowering is fact-stable: whether the carrier survives is decided from the
/// operands alone; the integer-to-pointer cast checks the tag with facts.
fn retain_tagged_representation(
    mut paths: Vec<ExpressionPath>,
    record: Option<PointerIntegerValue>,
) -> Vec<ExpressionPath> {
    let Some(mut record) = record else {
        return paths;
    };
    for path in &mut paths {
        let ExpressionOutcome::Value(value) = &path.outcome else {
            continue;
        };
        if !matches!(value, ProgramValue::Int64(_) | ProgramValue::UInt64(_)) {
            continue;
        }
        if !matches!(record.kind, PointerIntegerKind::Word { .. }) {
            let Some(bits) = crate::kernel::spec::program_value_bitvector_term(value) else {
                continue;
            };
            // A constant word, or a fact-free tagged form naming another
            // pointer, is structurally not this pointer with a tag.
            if bits.uint64_as_const().is_some() {
                continue;
            }
            if let Some(form) = super::pointer_tags::tagged_address_form(
                &bits,
                &PureFactContext::new(),
                &mut super::pointer_tags::UsedFacts::new(),
            ) && &form.pointer != record.pointer.address()
            {
                continue;
            }
            // Otherwise the cast recovers the tagged form and checks it
            // against this pointer with facts
            // (`cast_tagged_address_to_pointer`); a bound or alignment it
            // cannot discharge refuses the cast there.
            record.kind = PointerIntegerKind::Tagged;
        }
        let mut retained = record.clone();
        retained.numeric = Box::new(value.clone());
        path.outcome = ExpressionOutcome::Value(ProgramValue::PointerInteger(retained));
    }
    paths
}

pub(in crate::kernel) fn apply_program_add(
    state: &ExecutionState,
    left: ProgramValue,
    right: ProgramValue,
    left_step_width: Option<u32>,
    right_step_width: Option<u32>,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    if is_wide_pointer_value(&left) || is_wide_pointer_value(&right) {
        return vec![thin_pointer_required_path(
            "pointer arithmetic",
            facts,
            obligations,
        )];
    }
    if let Some((left, right, target_type, obligations)) =
        coerce_program_float_operands(&left, &right, &obligations, assumptions)
    {
        return apply_program_float_binary(
            left,
            right,
            target_type,
            FloatBinaryOperator::Add,
            facts,
            obligations,
        );
    }
    // A positive tag changes only a cleared low-bit prefix on an opaque word.
    // When the prefix is not clear by construction, the carrier records the
    // carry check for a later cast to discharge; facts never decide the
    // evaluated word
    // (`docs/internals/raise-lower-principle.md#lowering-is-fact-stable`).
    // Zero additions lose the carrier. A variable tag, such as `color & 1`, is
    // bounded by its own structure, as `|` bounds one, and may change every bit
    // of that bound. An exact or tagged pointer carrier retains its carrier
    // through a non-zero non-carrier addition (such as Linux's
    // `(unsigned long)p + color`), just as `|` does; the cast checks alignment
    // and tag bounds with facts.
    let tag_source = match (&left, &right) {
        (ProgramValue::PointerInteger(record), tag)
        | (tag, ProgramValue::PointerInteger(record))
            if !matches!(tag, ProgramValue::PointerInteger(_)) =>
        {
            super::pointer_tags::tag_word(tag).and_then(|bits| {
                let bits = MachineOperandView::Shared(&bits);
                let bound = bits
                    .uint64_constant()
                    .or_else(|| super::pointer_tags::tag_bound(bits));
                if bound == Some(0) {
                    return None;
                }
                if !matches!(record.kind, PointerIntegerKind::Word { .. }) {
                    return Some(record.clone());
                }
                let tag = bound.filter(|tag| *tag > 0 && *tag < 8)?;
                let mut retained = record.clone();
                if let PointerIntegerKind::Word {
                    changed_bits,
                    unchecked,
                } = &mut retained.kind
                {
                    let word = super::pointer_tags::tag_word(record.numeric.as_ref())?;
                    let mask = (tag + 1).next_power_of_two() - 1;
                    if !word_low_bits_clear_by_construction(&word, mask) {
                        unchecked.push(WordTagCheck {
                            operand: word,
                            mask,
                            kind: WordTagCheckKind::CarryFree,
                        });
                    }
                    *changed_bits |= tag;
                }
                Some(retained)
            })
        }
        _ => None,
    };
    let (left, right) = promote_program_bool_scalar_operands(left, right);
    if let Some(width @ (ScalarWidth::Int64 | ScalarWidth::UInt64)) = scalar_width(&left, &right) {
        return retain_tagged_representation(
            WideArithmetic::Add.apply(left, right, width, facts, obligations, assumptions),
            tag_source,
        );
    }
    match (left, right) {
        (
            left @ (crate::kernel::integer32_c_value!(_)),
            right @ (crate::kernel::integer32_c_value!(_)),
        ) if scalar_width(&left, &right) == Some(ScalarWidth::UInt32) => {
            let facts = facts;
            let Some(left) = promote_program_path_value(left, MachineIntegerType::UInt32) else {
                return Vec::new();
            };
            let Some(right) = promote_program_path_value(right, MachineIntegerType::UInt32) else {
                return Vec::new();
            };
            vec![ExpressionPath {
                outcome: ExpressionOutcome::Value(uint32(OldMachineTerm::add_at(
                    crate::kernel::MachineIntegerType::UInt32,
                    left,
                    right,
                ))),
                facts,
                obligations,
            }]
        }
        (
            left @ (crate::kernel::int_promoted_c_value!(_)),
            right @ (crate::kernel::int_promoted_c_value!(_)),
        ) => {
            let facts = facts;
            let Some(left) = promote_program_path_value(left, MachineIntegerType::Int32) else {
                return Vec::new();
            };
            let Some(right) = promote_program_path_value(right, MachineIntegerType::Int32) else {
                return Vec::new();
            };
            apply_program_int32_add(left, right, facts, obligations, assumptions)
        }
        (ProgramValue::Pointer(pointer), offset @ (crate::kernel::integer64_c_value!(_))) => {
            let facts = facts;
            let Some(index) = pointer_index_term(offset) else {
                return Vec::new();
            };
            let Some(byte_width) = pointer_value_step_width(&pointer, left_step_width) else {
                return vec![ExpressionPath {
                    outcome: ExpressionOutcome::RuntimeError(
                        RuntimeError::IndeterminatePointeeType,
                    ),
                    facts,
                    obligations,
                }];
            };
            let pointer = gnu_void_arithmetic_operand(pointer);
            pointer_offset_by_index_paths(
                state,
                pointer,
                index,
                byte_width,
                facts,
                obligations,
                assumptions,
            )
        }
        (offset @ (crate::kernel::integer64_c_value!(_)), ProgramValue::Pointer(pointer)) => {
            let facts = facts;
            let Some(index) = pointer_index_term(offset) else {
                return Vec::new();
            };
            let Some(byte_width) = pointer_value_step_width(&pointer, right_step_width) else {
                return vec![ExpressionPath {
                    outcome: ExpressionOutcome::RuntimeError(
                        RuntimeError::IndeterminatePointeeType,
                    ),
                    facts,
                    obligations,
                }];
            };
            let pointer = gnu_void_arithmetic_operand(pointer);
            pointer_offset_by_index_paths(
                state,
                pointer,
                index,
                byte_width,
                facts,
                obligations,
                assumptions,
            )
        }
        _ => vec![program_type_mismatch_expression_path(facts, obligations)],
    }
}

pub(in crate::kernel) fn evaluate_program_comparison_paths(
    state: &ExecutionState,
    left: &ProgramExpression,
    right: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
    operator: ComparisonOperator,
) -> ExecutionResult<Vec<ExpressionPath>> {
    let left_step_width = program_expression_pointer_step_width(state, left);
    let right_step_width = program_expression_pointer_step_width(state, right);
    evaluate_program_value_binary_paths(
        state,
        left,
        right,
        assumptions,
        budget,
        |left, right, facts, obligations| {
            apply_program_comparison(
                state,
                operator,
                left,
                right,
                left_step_width,
                right_step_width,
                facts,
                obligations,
                assumptions,
            )
        },
    )
}

pub(in crate::kernel) fn apply_program_float_negate(
    value: ProgramValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
) -> Vec<ExpressionPath> {
    let outcome = crate::kernel::FloatOperandView::from_value(&value)
        .map(|operand| {
            ExpressionOutcome::Value(
                crate::kernel::execution_value::ExecutionValue::from(operand.evaluated_negate())
                    .into_native(),
            )
        })
        .unwrap_or(ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch));
    vec![ExpressionPath {
        outcome,
        facts,
        obligations,
    }]
}

pub(in crate::kernel) fn evaluate_program_negate_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    let zero = ProgramExpression::value(int32(0));
    let right_width = program_expression_pointer_step_width(state, expression);
    evaluate_program_value_binary_paths(
        state,
        &zero,
        expression,
        assumptions,
        budget,
        |left, right, facts, obligations| {
            if matches!(right, ProgramValue::Float32(_) | ProgramValue::Float64(_)) {
                apply_program_float_negate(right, facts, obligations)
            } else {
                apply_program_subtract(
                    state,
                    left,
                    right,
                    None,
                    right_width,
                    facts,
                    obligations,
                    assumptions,
                )
            }
        },
    )
}

pub(in crate::kernel) fn evaluate_program_subtract_paths(
    state: &ExecutionState,
    left: &ProgramExpression,
    right: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    let left_step_width = program_expression_pointer_step_width(state, left);
    let right_step_width = program_expression_pointer_step_width(state, right);
    evaluate_program_value_binary_paths(
        state,
        left,
        right,
        assumptions,
        budget,
        |left, right, facts, obligations| {
            apply_program_subtract(
                state,
                left,
                right,
                left_step_width,
                right_step_width,
                facts,
                obligations,
                assumptions,
            )
        },
    )
}

pub(in crate::kernel) fn evaluate_program_value_binary_paths(
    state: &ExecutionState,
    left: &ProgramExpression,
    right: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
    apply: impl Fn(
        ProgramValue,
        ProgramValue,
        ExecutionFacts,
        Vec<ProofObligation>,
    ) -> Vec<ExpressionPath>,
) -> ExecutionResult<Vec<ExpressionPath>> {
    let mut paths = Vec::new();
    for left_path in evaluate_program_expression_paths(state, left, assumptions, budget)? {
        let ExpressionPath {
            outcome: left_outcome,
            facts: left_facts,
            obligations: left_obligations,
        } = left_path;
        let left = match left_outcome {
            ExpressionOutcome::Value(value) => value,
            ExpressionOutcome::UndefinedBehavior(undefined_behavior) => {
                paths.push(ExpressionPath {
                    outcome: ExpressionOutcome::UndefinedBehavior(undefined_behavior),
                    facts: left_facts,
                    obligations: left_obligations,
                });
                continue;
            }
            ExpressionOutcome::RuntimeError(error) => {
                paths.push(ExpressionPath {
                    outcome: ExpressionOutcome::RuntimeError(error),
                    facts: left_facts,
                    obligations: left_obligations,
                });
                continue;
            }
        };

        // A binary operator operating on a freed pointer uses its
        // indeterminate value; see `freed_pointer_use`.
        if let Some(undefined_behavior) = freed_pointer_use(state, &left, assumptions) {
            paths.push(ExpressionPath {
                outcome: ExpressionOutcome::UndefinedBehavior(undefined_behavior),
                facts: left_facts,
                obligations: left_obligations,
            });
            continue;
        }
        let right_assumptions =
            assumptions_with_path_context(assumptions, &left_facts, &left_obligations);
        for right_path in refuse_freed_pointer_value_paths(
            state,
            evaluate_program_expression_paths(state, right, &right_assumptions, budget)?,
            assumptions,
        ) {
            let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations(
                &left_facts,
                &left_obligations,
                &right_path.facts,
                &right_path.obligations,
                assumptions,
            ) else {
                continue;
            };

            match right_path.outcome {
                ExpressionOutcome::Value(value) => {
                    paths.extend(apply(left.clone(), value, facts, obligations));
                }
                ExpressionOutcome::UndefinedBehavior(undefined_behavior) => {
                    paths.push(ExpressionPath {
                        outcome: ExpressionOutcome::UndefinedBehavior(undefined_behavior),
                        facts,
                        obligations,
                    });
                }
                ExpressionOutcome::RuntimeError(error) => {
                    paths.push(ExpressionPath {
                        outcome: ExpressionOutcome::RuntimeError(error),
                        facts,
                        obligations,
                    });
                }
            }
        }
    }

    budget.check_path_width(paths.len())?;
    Ok(paths)
}

fn apply_program_scalar_terms(
    left: ProgramValue,
    right: ProgramValue,
) -> Option<(OldMachineTerm, OldMachineTerm, ScalarWidth)> {
    let width = scalar_width(&left, &right)?;
    let left_term = promote_program_path_value(left, width.format())?;
    let right_term = promote_program_path_value(right, width.format())?;
    Some((left_term, right_term, width))
}

/// A 64-bit arithmetic operator, applied by `WideArithmetic::apply`.
#[derive(Clone, Copy)]
enum WideArithmetic {
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
}

impl WideArithmetic {
    fn apply(
        self,
        left: ProgramValue,
        right: ProgramValue,
        width: ScalarWidth,
        facts: ExecutionFacts,
        obligations: Vec<ProofObligation>,
        assumptions: &PureFactContext,
    ) -> Vec<ExpressionPath> {
        let op = match self {
            Self::Add => MachineBinaryOp::Add,
            Self::Subtract => MachineBinaryOp::Subtract,
            Self::Multiply => MachineBinaryOp::Multiply,
            Self::Divide => MachineBinaryOp::Divide,
            Self::Remainder => MachineBinaryOp::Remainder,
        };
        match width {
            ScalarWidth::Int64 => {
                apply_retained_int64_binary(left, right, op, facts, obligations, assumptions)
            }
            ScalarWidth::UInt64 => {
                apply_retained_uint64_binary(left, right, op, facts, obligations, assumptions)
            }
            ScalarWidth::Int32 | ScalarWidth::UInt32 => unreachable!(),
        }
    }
}

/// Native lower-width inputs already use the usual arithmetic conversion.
/// Its existing word is imported at that boundary. An admitted UInt64
/// operand hands over its producer without a native reading.
fn promote_uint64_operator_input(value: ProgramValue) -> Option<RetainedUInt64> {
    if let ProgramValue::UInt64(word) = value {
        return Some(word);
    }
    if matches!(value, ProgramValue::PointerInteger(_)) {
        return None;
    }
    let format = MachineIntegerType::UInt64;
    RetainedUInt64::from_operator_result(promote_program_path_root(&value, format)?).ok()
}

fn apply_retained_uint64_binary(
    left: ProgramValue,
    right: ProgramValue,
    op: MachineBinaryOp,
    facts: ExecutionFacts,
    mut obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    let (Some(left), Some(right)) = (
        promote_uint64_operator_input(left),
        promote_uint64_operator_input(right),
    ) else {
        return vec![program_type_mismatch_expression_path(facts, obligations)];
    };
    let right = right.into_operator_root();
    if matches!(op, MachineBinaryOp::Divide | MachineBinaryOp::Remainder) {
        #[cfg(test)]
        let _fast = crate::kernel::search::FastOperationScope::enter("unsigned division domain");
        let format = MachineIntegerType::UInt64;
        let zero = KernelTerm::machine_word(format, 0);
        let equals = |left, right| {
            StoredConditionTerm::machine_compare_views(
                format,
                CompareRelation::Equal,
                [left, right].map(MachineOperandView::Shared),
            )
        };
        division_domains::unsigned_requirement(
            &facts,
            equals(&right, &zero),
            || equals(&zero, &right),
            &mut obligations,
            assumptions,
        );
    }
    retained_uint64_operator_path(left.operator_binary(op, right), facts, obligations)
}

fn retained_uint64_operator_path(
    result: Result<RetainedUInt64, KernelTerm>,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
) -> Vec<ExpressionPath> {
    match result {
        Ok(word) => vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(ProgramValue::UInt64(word)),
            facts,
            obligations,
        }],
        Err(_) => vec![program_type_mismatch_expression_path(facts, obligations)],
    }
}

fn apply_program_wide_comparison(
    operator: ComparisonOperator,
    left: ProgramValue,
    right: ProgramValue,
    width: ScalarWidth,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    let Some((left, right, _)) = apply_program_scalar_terms(left, right) else {
        return Vec::new();
    };
    let condition = match (width, operator) {
        (ScalarWidth::Int64, ComparisonOperator::LessThan) => {
            crate::kernel::StoredConditionTerm::int64_signed_less_than(left, right)
        }
        (ScalarWidth::Int64, ComparisonOperator::LessEqual) => {
            crate::kernel::StoredConditionTerm::int64_signed_less_equal(left, right)
        }
        (ScalarWidth::Int64, ComparisonOperator::GreaterThan) => {
            crate::kernel::StoredConditionTerm::int64_signed_greater_than(left, right)
        }
        (ScalarWidth::Int64, ComparisonOperator::GreaterEqual) => {
            crate::kernel::StoredConditionTerm::int64_signed_greater_equal(left, right)
        }
        (ScalarWidth::UInt64, ComparisonOperator::LessThan) => {
            StoredConditionTerm::uint64_less_than(left, right)
        }
        (ScalarWidth::UInt64, ComparisonOperator::LessEqual) => {
            StoredConditionTerm::uint64_less_equal(left, right)
        }
        (ScalarWidth::UInt64, ComparisonOperator::GreaterThan) => {
            StoredConditionTerm::uint64_greater_than(left, right)
        }
        (ScalarWidth::UInt64, ComparisonOperator::GreaterEqual) => {
            StoredConditionTerm::uint64_greater_equal(left, right)
        }
        (ScalarWidth::Int64 | ScalarWidth::UInt64, ComparisonOperator::Equal) => {
            if matches!(width, ScalarWidth::Int64) {
                StoredConditionTerm::int64_equal(left, right)
            } else {
                StoredConditionTerm::uint64_equal(left, right)
            }
        }
        (ScalarWidth::Int64 | ScalarWidth::UInt64, ComparisonOperator::NotEqual) => {
            let equal = if matches!(width, ScalarWidth::Int64) {
                StoredConditionTerm::int64_equal(left, right)
            } else {
                StoredConditionTerm::uint64_equal(left, right)
            };
            return condition_as_program_int32_not_paths(equal, facts, obligations, assumptions);
        }
        (ScalarWidth::Int32 | ScalarWidth::UInt32, _) => unreachable!(),
    };
    condition_as_program_int32_paths(condition, facts, obligations, assumptions)
}

pub(in crate::kernel) fn apply_program_multiply(
    left: ProgramValue,
    right: ProgramValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    if matches!(left, ProgramValue::Int128(_)) || matches!(right, ProgramValue::Int128(_)) {
        return apply_program_int128_multiply(left, right, facts, obligations, assumptions);
    }
    if let Some((left, right, target_type, obligations)) =
        coerce_program_float_operands(&left, &right, &obligations, assumptions)
    {
        return apply_program_float_binary(
            left,
            right,
            target_type,
            FloatBinaryOperator::Multiply,
            facts,
            obligations,
        );
    }
    let (left, right) = promote_program_bool_scalar_operands(left, right);
    if let Some(width @ (ScalarWidth::Int64 | ScalarWidth::UInt64)) = scalar_width(&left, &right) {
        return WideArithmetic::Multiply.apply(left, right, width, facts, obligations, assumptions);
    }
    let scalar_left = matches!(left, crate::kernel::integer32_c_value!(_));
    let scalar_right = matches!(right, crate::kernel::integer32_c_value!(_));
    if !scalar_left || !scalar_right {
        return vec![program_type_mismatch_expression_path(facts, obligations)];
    }
    let facts = facts;
    let Some((left, right, width)) = apply_program_scalar_terms(left, right) else {
        return Vec::new();
    };
    if matches!(width, ScalarWidth::UInt32) {
        vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(uint32(OldMachineTerm::multiply_at(
                crate::kernel::MachineIntegerType::UInt32,
                left,
                right,
            ))),
            facts,
            obligations,
        }]
    } else {
        apply_program_int32_multiply(left, right, facts, obligations, assumptions)
    }
}

/// Signed wide multiplication is exact multiplication followed by the shared
/// checked machine conversion. Range failure is native signed overflow, not
/// a modulo cast or an unbounded Integer result. Other wide operations keep
/// their own admission boundary.
fn apply_program_int128_multiply(
    left: ProgramValue,
    right: ProgramValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    fn observe(value: ProgramValue) -> Option<IntegerTerm> {
        let ty = match value.program_type() {
            // Boolean operands are normalized 0/1. The other narrow types
            // retain their actual numeric interpretation before promotion.
            ProgramType::Bool => MachineIntegerType::UInt8,
            ProgramType::UInt128 => return None,
            ty => MachineIntegerType::from_program_type(ty)?,
        };
        let observed = match crate::kernel::spec::program_value_bitvector_input(&value)? {
            MachineOperandView::Old(term) => IntegerTerm::from_machine(ty, term.clone())?,
            MachineOperandView::Shared(root) => {
                IntegerTerm::Machine(SharedMachineIntegerTerm::observe_shared(ty, root.clone())?)
            }
        };
        Some(observed)
    }
    let (Some(left), Some(right)) = (observe(left), observe(right)) else {
        return vec![program_type_mismatch_expression_path(facts, obligations)];
    };
    wide_multiply_paths(
        [left, right],
        facts,
        obligations,
        assumptions,
        native_checked_wide_result,
    )
}

pub(super) fn retained_wide_multiply_operands(
    left: (MachineIntegerType, MachineOperandView<'_>),
    right: (MachineIntegerType, MachineOperandView<'_>),
) -> Option<[IntegerTerm; 2]> {
    let observe = |(format, operand): (MachineIntegerType, MachineOperandView<'_>)| match operand {
        MachineOperandView::Old(word) => IntegerTerm::from_machine(format, word.clone()),
        MachineOperandView::Shared(root)
            if format != MachineIntegerType::Int128 || format.accepts_wide_operand(operand) =>
        {
            Some(IntegerTerm::Machine(
                SharedMachineIntegerTerm::observe_shared(format, root.clone())?,
            ))
        }
        MachineOperandView::Shared(_) => None,
    };
    if [left.0, right.0].contains(&MachineIntegerType::UInt128)
        || ![left.0, right.0].contains(&MachineIntegerType::Int128)
    {
        return None;
    }
    Some([observe(left)?, observe(right)?])
}

pub(super) fn apply_retained_wide_multiply(
    operands: [IntegerTerm; 2],
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath<ExecutionValue>> {
    wide_multiply_paths(
        operands,
        facts,
        obligations,
        assumptions,
        retained_checked_wide_result,
    )
}

fn resolve_wide_product_operand(
    observed: IntegerTerm,
    assumptions: &PureFactContext,
) -> IntegerTerm {
    // A widening's value is its operand's (rule W): resolve only the
    // operand's indexed equality component, keeping its signedness;
    // unknown values retain both product-bound obligations.
    let reading = observed.value_read();
    if matches!(reading, IntegerTerm::Constant(_)) {
        return reading.clone();
    }
    if let IntegerTerm::Machine(machine) = reading {
        let constant = match machine.ty() {
            MachineIntegerType::Int64 => assumptions
                .wide_constant_from_equalities_view(machine.operand_view())
                .map(|value| IntegerTerm::constant_i64(value as i64)),
            MachineIntegerType::UInt64 => assumptions
                .wide_constant_from_equalities_view(machine.operand_view())
                .map(|value| IntegerTerm::constant(num_bigint::BigInt::from(value))),
            _ => None,
        };
        if let Some(constant) = constant {
            return constant;
        }
    }
    observed
}

fn wide_multiply_paths<V>(
    [left, right]: [IntegerTerm; 2],
    mut facts: ExecutionFacts,
    mut obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    finish: impl FnOnce(MachineIntegerType, &IntegerTerm) -> (V, IntegerTerm),
) -> Vec<ExpressionPath<V>> {
    let destination = MachineIntegerType::Int128;
    if retains_written_statement_domains(assumptions) {
        let product = IntegerTerm::multiply(left, right);
        let domain = Proposition::arithmetic_result_range(destination, product.clone());
        let mut requirement = ProofObligation::verification_condition(domain)
            .with_context("signed multiplication requires a representable result")
            .with_statement_entry_required(true);
        requirement.signed_arithmetic_bound = true;
        obligations.push(requirement);
        return vec![checked_wide_result_path(
            destination,
            product,
            facts,
            obligations,
            finish,
        )];
    }
    let left = resolve_wide_product_operand(left, assumptions);
    let right = resolve_wide_product_operand(right, assumptions);
    let product = IntegerTerm::multiply(left, right);
    let (min, max) = destination.format().bounds();
    let mut paths = Vec::new();
    for (guard, equivalent) in [
        (
            crate::kernel::IntegerComparisonOperator::GreaterEqual
                .condition(product.clone(), IntegerTerm::constant(min.clone())),
            crate::kernel::IntegerComparisonOperator::LessEqual
                .condition(IntegerTerm::constant(min), product.clone()),
        ),
        (
            crate::kernel::IntegerComparisonOperator::LessEqual
                .condition(product.clone(), IntegerTerm::constant(max.clone())),
            crate::kernel::IntegerComparisonOperator::GreaterEqual
                .condition(IntegerTerm::constant(max), product.clone()),
        ),
    ] {
        // Product-bound certificates use <= for either endpoint. Consult the
        // equivalent orientation directly rather than searching ambient facts.
        match decide_stored_with_facts(assumptions, &facts, &guard)
            .or_else(|| decide_stored_with_facts(assumptions, &facts, &equivalent))
        {
            Some(false) => {
                paths.push(ExpressionPath {
                    outcome: ExpressionOutcome::UndefinedBehavior(
                        UndefinedBehavior::SignedOverflow,
                    ),
                    facts,
                    obligations,
                });
                return paths;
            }
            Some(true) => {}
            None => {
                let mut overflow_facts = facts.clone();
                add_condition_path_fact(&mut overflow_facts, assumptions, guard.clone(), false)
                    .expect("unknown wide multiplication bound must have a consistent false path");
                paths.push(ExpressionPath {
                    outcome: ExpressionOutcome::UndefinedBehavior(
                        UndefinedBehavior::SignedOverflow,
                    ),
                    facts: overflow_facts,
                    obligations: obligations.clone(),
                });
                add_condition_path_fact(&mut facts, assumptions, guard, true)
                    .expect("unknown wide multiplication bound must have a consistent true path");
            }
        }
    }
    paths.push(checked_wide_result_path(
        destination,
        product,
        facts,
        obligations,
        finish,
    ));
    paths
}

/// Compare already-resolved wide operands by their full mathematical values.
/// Signedness belongs to the observer, and promotions remain caller-owned.
fn apply_program_int128_comparison(
    operator: ComparisonOperator,
    left: ProgramValue,
    right: ProgramValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    let Some((_, operands)) = left
        .written_integer_operand()
        .zip(right.written_integer_operand())
        .and_then(|(left, right)| matching_wide_integer_operands(left, right))
    else {
        return vec![program_type_mismatch_expression_path(facts, obligations)];
    };
    apply_wide_integer_comparison(operator, operands, facts, obligations, assumptions)
}

pub(super) fn apply_wide_integer_comparison(
    operator: ComparisonOperator,
    [left, right]: [IntegerTerm; 2],
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    let condition = wide_integer_relation(operator).condition(left.clone(), right.clone());
    // Complementary relations have separate Integer nodes. Query the two
    // exact keys without scanning unrelated premises or changing the guard.
    let complement = match operator {
        ComparisonOperator::Equal => ComparisonOperator::NotEqual,
        ComparisonOperator::NotEqual => ComparisonOperator::Equal,
        ComparisonOperator::LessThan => ComparisonOperator::GreaterEqual,
        ComparisonOperator::LessEqual => ComparisonOperator::GreaterThan,
        ComparisonOperator::GreaterThan => ComparisonOperator::LessEqual,
        ComparisonOperator::GreaterEqual => ComparisonOperator::LessThan,
    };
    let known = decide_stored_with_facts(assumptions, &facts, &condition).or_else(|| {
        let opposite = wide_integer_relation(complement).condition(left, right);
        decide_stored_with_facts(assumptions, &facts, &opposite).map(|truth| !truth)
    });
    if let Some(truth) = known {
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(int32(u32::from(truth))),
            facts,
            obligations,
        }];
    }
    condition_as_program_int32_paths(condition, facts, obligations, assumptions)
}

/// One condition representation for native execution and pure-spec transport.
pub(in crate::kernel) fn wide_integer_comparison_condition(
    operator: ComparisonOperator,
    left: &ProgramValue,
    right: &ProgramValue,
) -> Option<StoredConditionTerm> {
    let (_, [left, right]) = matching_wide_integer_operands(
        left.written_integer_operand()?,
        right.written_integer_operand()?,
    )?;
    Some(wide_integer_relation(operator).condition(left, right))
}

/// Observe matched wide formats without exporting a retained operand.
pub(super) fn matching_wide_integer_operands(
    (format, left): (MachineIntegerType, MachineOperandView<'_>),
    (right_format, right): (MachineIntegerType, MachineOperandView<'_>),
) -> Option<(MachineIntegerType, [IntegerTerm; 2])> {
    if format != right_format || format.format().bits() != 128 {
        return None;
    }
    let observe = |operand: MachineOperandView<'_>| match operand {
        MachineOperandView::Old(word) => IntegerTerm::from_machine(format, word.clone()),
        MachineOperandView::Shared(_) if format.accepts_wide_operand(operand) => {
            operand.observe(format)
        }
        MachineOperandView::Shared(_) => None,
    };
    Some((format, [observe(left)?, observe(right)?]))
}

fn wide_integer_relation(operator: ComparisonOperator) -> crate::kernel::IntegerComparisonOperator {
    use crate::kernel::IntegerComparisonOperator as Relation;
    match operator {
        ComparisonOperator::Equal => Relation::Equal,
        ComparisonOperator::NotEqual => Relation::NotEqual,
        ComparisonOperator::LessThan => Relation::LessThan,
        ComparisonOperator::LessEqual => Relation::LessEqual,
        ComparisonOperator::GreaterThan => Relation::GreaterThan,
        ComparisonOperator::GreaterEqual => Relation::GreaterEqual,
    }
}

/// Integer equality and inequality have separate representation nodes. Both
/// spellings denote the same native guard; query each by exact indexed lookup.
fn decide_wide_integer_equality(
    assumptions: &PureFactContext,
    facts: &(impl ExecutionFactSource + ?Sized),
    left: IntegerTerm,
    right: IntegerTerm,
) -> Option<bool> {
    decide_stored_with_facts(
        assumptions,
        facts,
        &crate::kernel::IntegerComparisonOperator::Equal.condition(left.clone(), right.clone()),
    )
    .or_else(|| {
        decide_stored_with_facts(
            assumptions,
            facts,
            &crate::kernel::IntegerComparisonOperator::NotEqual.condition(left, right),
        )
        .map(|value| !value)
    })
}

/// Division on already-resolved wide formats. Promotions belong to the
/// caller; the native guards precede construction of the mathematical term.
fn apply_program_int128_division_like(
    left: ProgramValue,
    right: ProgramValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    remainder: bool,
) -> Vec<ExpressionPath> {
    let Some((destination, operands)) = left
        .written_integer_operand()
        .zip(right.written_integer_operand())
        .and_then(|(left, right)| matching_wide_integer_operands(left, right))
    else {
        return vec![program_type_mismatch_expression_path(facts, obligations)];
    };
    wide_division_paths(
        destination,
        operands,
        facts,
        obligations,
        assumptions,
        remainder,
        native_checked_wide_result,
    )
}

fn native_checked_wide_result(
    destination: MachineIntegerType,
    result: &IntegerTerm,
) -> (ProgramValue, IntegerTerm) {
    let (value, observed) = retained_checked_wide_result(destination, result);
    let value = ProgramValue::from_wide_root(value.shared().expect("typed wide result"))
        .expect("admitted wide result");
    (value, observed)
}

pub(super) fn apply_retained_wide_division_like(
    destination: MachineIntegerType,
    operands: [IntegerTerm; 2],
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    remainder: bool,
) -> Vec<ExpressionPath<ExecutionValue>> {
    wide_division_paths(
        destination,
        operands,
        facts,
        obligations,
        assumptions,
        remainder,
        retained_checked_wide_result,
    )
}

fn retained_checked_wide_result(
    destination: MachineIntegerType,
    result: &IntegerTerm,
) -> (ExecutionValue, IntegerTerm) {
    let root = crate::kernel::machine_integer::wide_spec::result_root(destination, result);
    let observed = MachineOperandView::Shared(&root)
        .observe(destination)
        .expect("typed wide result");
    (ExecutionValue::Shared(root), observed)
}

fn wide_division_paths<V>(
    destination: MachineIntegerType,
    [left, right]: [IntegerTerm; 2],
    mut facts: ExecutionFacts,
    mut obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    remainder: bool,
    finish: impl FnOnce(MachineIntegerType, &IntegerTerm) -> (V, IntegerTerm),
) -> Vec<ExpressionPath<V>> {
    let finish_division = |left, right, facts, obligations| {
        let result = if remainder {
            IntegerTerm::truncating_remainder(left, right)
        } else {
            IntegerTerm::truncating_quotient(left, right)
        };
        checked_wide_result_path(destination, result, facts, obligations, finish)
    };
    let mut paths = Vec::new();
    let zero = crate::kernel::IntegerComparisonOperator::Equal
        .condition(right.clone(), IntegerTerm::constant_i64(0));
    if retains_written_statement_domains(assumptions) {
        let mut domain = Proposition::condition_is(zero, false);
        if destination == MachineIntegerType::Int128 {
            let minimum = crate::kernel::IntegerComparisonOperator::Equal
                .condition(left.clone(), IntegerTerm::constant(i128::MIN.into()));
            let minus_one = crate::kernel::IntegerComparisonOperator::Equal
                .condition(right.clone(), IntegerTerm::constant_i64(-1));
            let representable = Proposition::Or(
                Box::new(Proposition::condition_is(minimum, false)),
                Box::new(Proposition::condition_is(minus_one, false)),
            );
            domain = Proposition::And(Box::new(domain), Box::new(representable));
        }
        obligations.push(
            ProofObligation::verification_condition(domain)
                .with_context("division requires a nonzero divisor and a representable quotient")
                .with_statement_entry_required(true),
        );
        return vec![finish_division(left, right, facts, obligations)];
    }
    match decide_wide_integer_equality(
        assumptions,
        &facts,
        right.clone(),
        IntegerTerm::constant_i64(0),
    ) {
        Some(true) => {
            return vec![ExpressionPath {
                outcome: ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::DivisionByZero),
                facts,
                obligations,
            }];
        }
        Some(false) => {}
        None => {
            let mut bad = facts.clone();
            add_condition_path_fact(&mut bad, assumptions, zero.clone(), true)
                .expect("unknown divisor has a zero path");
            paths.push(ExpressionPath {
                outcome: ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::DivisionByZero),
                facts: bad,
                obligations: obligations.clone(),
            });
            add_condition_path_fact(&mut facts, assumptions, zero, false)
                .expect("unknown divisor has a nonzero path");
        }
    }
    if destination == MachineIntegerType::Int128 {
        let min = crate::kernel::IntegerComparisonOperator::Equal
            .condition(left.clone(), IntegerTerm::constant(i128::MIN.into()));
        let minus_one = crate::kernel::IntegerComparisonOperator::Equal
            .condition(right.clone(), IntegerTerm::constant_i64(-1));
        let a = decide_wide_integer_equality(
            assumptions,
            &facts,
            left.clone(),
            IntegerTerm::constant(i128::MIN.into()),
        );
        let b = decide_wide_integer_equality(
            assumptions,
            &facts,
            right.clone(),
            IntegerTerm::constant_i64(-1),
        );
        let (safe, overflow, known) = match (a, b) {
            (Some(false), _) | (_, Some(false)) => (None, None, Some(false)),
            (Some(true), Some(true)) => (None, None, Some(true)),
            (Some(true), None) => (
                Some(Proposition::condition_is(minus_one.clone(), false)),
                Some(Proposition::condition_is(minus_one, true)),
                None,
            ),
            (None, Some(true)) => (
                Some(Proposition::condition_is(min.clone(), false)),
                Some(Proposition::condition_is(min, true)),
                None,
            ),
            (None, None) => (
                Some(Proposition::Or(
                    Box::new(Proposition::condition_is(min.clone(), false)),
                    Box::new(Proposition::condition_is(minus_one.clone(), false)),
                )),
                Some(Proposition::And(
                    Box::new(Proposition::condition_is(min, true)),
                    Box::new(Proposition::condition_is(minus_one, true)),
                )),
                None,
            ),
        };
        let known = known.or_else(|| {
            let safe = safe.as_ref()?;
            // Keep the complete contract guard available even when a known
            // operand simplified the path guard to a single condition.
            let equality_safe = Proposition::Or(
                Box::new(Proposition::condition_is(
                    crate::kernel::IntegerComparisonOperator::Equal
                        .condition(left.clone(), IntegerTerm::constant(i128::MIN.into())),
                    false,
                )),
                Box::new(Proposition::condition_is(
                    crate::kernel::IntegerComparisonOperator::Equal
                        .condition(right.clone(), IntegerTerm::constant_i64(-1)),
                    false,
                )),
            );
            let inequality_safe = Proposition::Or(
                Box::new(Proposition::condition_is(
                    crate::kernel::IntegerComparisonOperator::NotEqual
                        .condition(left.clone(), IntegerTerm::constant(i128::MIN.into())),
                    true,
                )),
                Box::new(Proposition::condition_is(
                    crate::kernel::IntegerComparisonOperator::NotEqual
                        .condition(right.clone(), IntegerTerm::constant_i64(-1)),
                    true,
                )),
            );
            // Exact comparison keys read value-preserving promotions and
            // retain shared operands inside the complete contract guard.
            use crate::kernel::assumptions::observation_comparisons::PropositionKey;
            let guards = [safe, &equality_safe, &inequality_safe];
            let keys = guards.map(PropositionKey::new);
            if guards.iter().any(|guard| assumptions.proves_exact(guard))
                || facts
                    .iter()
                    .any(|fact| keys.contains(&PropositionKey::new(fact.proposition())))
            {
                Some(false)
            } else {
                None
            }
        });
        match known {
            Some(true) => {
                paths.push(ExpressionPath {
                    outcome: ExpressionOutcome::UndefinedBehavior(
                        UndefinedBehavior::SignedOverflow,
                    ),
                    facts,
                    obligations,
                });
                return paths;
            }
            Some(false) => {}
            None => {
                let mut bad = facts.clone();
                add_path_fact(&mut bad, assumptions, overflow.unwrap())
                    .expect("unknown signed overflow has an overflow path");
                paths.push(ExpressionPath {
                    outcome: ExpressionOutcome::UndefinedBehavior(
                        UndefinedBehavior::SignedOverflow,
                    ),
                    facts: bad,
                    obligations: obligations.clone(),
                });
                add_path_fact(&mut facts, assumptions, safe.unwrap())
                    .expect("unknown signed overflow has a normal path");
            }
        }
    }
    paths.push(finish_division(left, right, facts, obligations));
    paths
}

fn checked_wide_result_path<V>(
    destination: MachineIntegerType,
    exact: IntegerTerm,
    mut facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    finish: impl FnOnce(MachineIntegerType, &IntegerTerm) -> (V, IntegerTerm),
) -> ExpressionPath<V> {
    let (value, observed) = finish(destination, &exact);
    let definition = crate::kernel::IntegerComparisonOperator::Equal.condition(observed, exact);
    if definition.producer_view().constant() != Some(true) {
        facts.push(ExecutionPureFact::certified(Proposition::condition_is(
            definition, true,
        )));
    }
    ExpressionPath {
        outcome: ExpressionOutcome::Value(value),
        facts,
        obligations,
    }
}

#[cfg(test)]
#[test]
fn written_wide_domains_are_stable_under_operand_equalities() {
    let _session = crate::kernel::VerificationSession::enter();
    let left = IntegerTerm::Variable(Variable(994735));
    let right = IntegerTerm::Variable(Variable(994736));
    let entry = PureFactContext::new().retaining_written_statement_domains();
    let known = entry.clone().assume_proposition(Proposition::condition_is(
        crate::kernel::IntegerComparisonOperator::Equal
            .condition(right.clone(), IntegerTerm::constant_i64(2)),
        true,
    ));
    let multiply = |context: &PureFactContext| {
        apply_retained_wide_multiply(
            [left.clone(), right.clone()],
            ExecutionFacts::new(),
            Vec::new(),
            context,
        )
    };
    let divide = |context: &PureFactContext| {
        apply_retained_wide_division_like(
            MachineIntegerType::Int128,
            [left.clone(), right.clone()],
            ExecutionFacts::new(),
            Vec::new(),
            context,
            false,
        )
    };
    for (before, after) in [
        (multiply(&entry), multiply(&known)),
        (divide(&entry), divide(&known)),
    ] {
        let (Ok([before]), Ok([after])) = (<[_; 1]>::try_from(before), <[_; 1]>::try_from(after))
        else {
            panic!("written wide arithmetic has one prepared value");
        };
        assert_eq!(before.outcome, after.outcome);
        assert_eq!(before.obligations.len(), 1);
        assert_eq!(before.obligations, after.obligations);
        assert!(!before.obligations[0].is_assumable());
    }
}

pub(in crate::kernel) fn apply_program_divide(
    left: ProgramValue,
    right: ProgramValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    if matches!(left, ProgramValue::Int128(_) | ProgramValue::UInt128(_))
        || matches!(right, ProgramValue::Int128(_) | ProgramValue::UInt128(_))
    {
        return apply_program_int128_division_like(
            left,
            right,
            facts,
            obligations,
            assumptions,
            false,
        );
    }

    if let Some((left, right, target_type, obligations)) =
        coerce_program_float_operands(&left, &right, &obligations, assumptions)
    {
        return apply_program_float_binary(
            left,
            right,
            target_type,
            FloatBinaryOperator::Divide,
            facts,
            obligations,
        );
    }
    let (left, right) = promote_program_bool_scalar_operands(left, right);
    if let Some(width @ (ScalarWidth::Int64 | ScalarWidth::UInt64)) = scalar_width(&left, &right) {
        return WideArithmetic::Divide.apply(left, right, width, facts, obligations, assumptions);
    }
    let scalar_left = matches!(left, crate::kernel::integer32_c_value!(_));
    let scalar_right = matches!(right, crate::kernel::integer32_c_value!(_));
    if !scalar_left || !scalar_right {
        return vec![program_type_mismatch_expression_path(facts, obligations)];
    }
    let facts = facts;
    let Some((left, right, width)) = apply_program_scalar_terms(left, right) else {
        return Vec::new();
    };
    if matches!(width, ScalarWidth::UInt32) {
        apply_program_uint32_division_like(
            left,
            right,
            facts,
            obligations,
            assumptions,
            OldMachineTerm::unsigned_divide,
        )
    } else {
        apply_program_int32_divide(left, right, facts, obligations, assumptions)
    }
}

pub(in crate::kernel) fn apply_program_remainder(
    left: ProgramValue,
    right: ProgramValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    if matches!(left, ProgramValue::Int128(_) | ProgramValue::UInt128(_))
        || matches!(right, ProgramValue::Int128(_) | ProgramValue::UInt128(_))
    {
        return apply_program_int128_division_like(
            left,
            right,
            facts,
            obligations,
            assumptions,
            true,
        );
    }

    let (left, right) = promote_program_bool_scalar_operands(left, right);
    if let Some(width @ (ScalarWidth::Int64 | ScalarWidth::UInt64)) = scalar_width(&left, &right) {
        return WideArithmetic::Remainder.apply(
            left,
            right,
            width,
            facts,
            obligations,
            assumptions,
        );
    }
    let scalar_left = matches!(left, crate::kernel::integer32_c_value!(_));
    let scalar_right = matches!(right, crate::kernel::integer32_c_value!(_));
    if !scalar_left || !scalar_right {
        return vec![program_type_mismatch_expression_path(facts, obligations)];
    }
    let facts = facts;
    let Some((left, right, width)) = apply_program_scalar_terms(left, right) else {
        return Vec::new();
    };
    if matches!(width, ScalarWidth::UInt32) {
        apply_program_uint32_division_like(
            left,
            right,
            facts,
            obligations,
            assumptions,
            OldMachineTerm::unsigned_remainder,
        )
    } else {
        apply_program_int32_remainder(left, right, facts, obligations, assumptions)
    }
}

/// Whether `word & mask` is zero by construction, without any fact. Evaluation
/// uses this to decide a representation; facts never may.
fn word_low_bits_clear_by_construction(word: &KernelTerm, mask: u64) -> bool {
    if mask == 0 {
        return true;
    }
    let operand = MachineOperandView::Shared(word);
    if let Some(WrittenMachineLeaf::Literal(MachineIntegerType::UInt64, bits)) =
        operand.written_leaf()
    {
        return (bits as u64) & mask == 0;
    }
    if operand.variable().is_some() || operand.written_read_parts().is_some() {
        return false;
    }
    // The remaining shapes use the same fact-free constructor as before.
    StoredConditionTerm::uint64_equal(
        OldMachineTerm::uint64_bitwise_and(
            operand.written_predicate_operand().into_owned(),
            OldMachineTerm::uint64_constant(mask),
        ),
        OldMachineTerm::uint64_constant(0),
    )
    .producer_view()
    .constant()
        == Some(true)
}

/// Derive a tag-clearing equality for the graph without rewriting the evaluated word.
fn bounded_uint64_tag_equation<'a>(
    value: impl Into<MachineOperandView<'a>>,
    assumptions: &PureFactContext,
) -> Option<StoredConditionTerm> {
    let value = KernelTerm::retained_machine_operand(MachineIntegerType::UInt64, value.into());
    crate::kernel::spec::bitwise_tag_equation(&value, assumptions)
}

pub(in crate::kernel) fn apply_program_bitwise_binary(
    left: ProgramValue,
    right: ProgramValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    operation: BitwiseOperation,
) -> Vec<ExpressionPath> {
    if is_wide_pointer_value(&left) || is_wide_pointer_value(&right) {
        return vec![thin_pointer_required_path(
            "a bitwise operation",
            facts,
            obligations,
        )];
    }
    let tag_source = |value: &ProgramValue, mask: &ProgramValue| match value {
        ProgramValue::PointerInteger(record) => {
            let bits = super::pointer_tags::tag_word(mask);
            // A bound read from the operand's own structure; facts never choose it.
            let bound = bits.as_ref().and_then(|bits| {
                let bits = MachineOperandView::Shared(bits);
                bits.uint64_constant().or_else(|| {
                    matches!(operation, BitwiseOperation::Or)
                        .then(|| super::pointer_tags::tag_bound(bits))
                        .flatten()
                })
            });
            let word = matches!(record.kind, PointerIntegerKind::Word { .. });
            let supported = match (operation, bound) {
                (BitwiseOperation::And, Some(mask)) => {
                    (!mask).checked_add(1).is_some_and(u64::is_power_of_two)
                }
                (BitwiseOperation::Or, Some(mask)) if mask < 8 => true,
                (BitwiseOperation::Or, _) if !word => true,
                // A variable tag on an opaque word is checked at the cast. An
                // operand that itself carries a pointer is not a tag: which
                // of two carriers is the pointer is never chosen from facts.
                (BitwiseOperation::Or, None) => {
                    bits.is_some() && !matches!(mask, ProgramValue::PointerInteger(_))
                }
                _ => false,
            };
            supported.then(|| {
                let mut retained = record.clone();
                if let PointerIntegerKind::Word {
                    changed_bits,
                    unchecked,
                } = &mut retained.kind
                {
                    match (operation, bound) {
                        (BitwiseOperation::And, Some(mask)) => {
                            *changed_bits &= mask;
                            for check in unchecked.iter_mut() {
                                if check.kind == WordTagCheckKind::VariableTag {
                                    check.mask &= mask;
                                }
                            }
                            unchecked.retain(|check| check.mask != 0);
                        }
                        (BitwiseOperation::Or, Some(mask)) => *changed_bits |= mask,
                        (BitwiseOperation::Or, None) => unchecked.push(WordTagCheck {
                            operand: bits.expect("a supported variable tag has bits"),
                            mask: !0,
                            kind: WordTagCheckKind::VariableTag,
                        }),
                        _ => unreachable!("opaque words only retain tag operations"),
                    }
                }
                retained
            })
        }
        _ => None,
    };
    // Either operand can carry the pointer; a bounded tag may itself be an opaque word.
    let tag_sources = [tag_source(&left, &right), tag_source(&right, &left)];
    let (left, right) = promote_program_bool_scalar_operands(left, right);
    if scalar_width(&left, &right) == Some(ScalarWidth::UInt64) {
        let op = match operation {
            BitwiseOperation::And => MachineBinaryOp::BitwiseAnd,
            BitwiseOperation::Or => MachineBinaryOp::BitwiseOr,
            BitwiseOperation::Xor => MachineBinaryOp::BitwiseXor,
        };
        let mut paths =
            apply_retained_uint64_binary(left, right, op, facts, obligations, assumptions);
        if op == MachineBinaryOp::BitwiseAnd {
            for path in &mut paths {
                if let ExpressionOutcome::Value(ProgramValue::UInt64(word)) = &path.outcome {
                    let root = word.clone().into_operator_root();
                    if let Some(equation) =
                        bounded_uint64_tag_equation(MachineOperandView::Shared(&root), assumptions)
                    {
                        path.facts
                            .push(ExecutionPureFact::new(Proposition::condition_is(
                                equation, true,
                            )));
                    }
                }
            }
        }
        return tag_sources.into_iter().fold(paths, |paths, source| {
            retain_tagged_representation(paths, source)
        });
    }
    if scalar_width(&left, &right) == Some(ScalarWidth::Int64) {
        let op = match operation {
            BitwiseOperation::And => MachineBinaryOp::BitwiseAnd,
            BitwiseOperation::Or => MachineBinaryOp::BitwiseOr,
            BitwiseOperation::Xor => MachineBinaryOp::BitwiseXor,
        };
        let paths = apply_retained_int64_binary(left, right, op, facts, obligations, assumptions);
        return tag_sources.into_iter().fold(paths, |paths, source| {
            retain_tagged_representation(paths, source)
        });
    }
    let scalar_left = matches!(left, crate::kernel::integer32_c_value!(_));
    let scalar_right = matches!(right, crate::kernel::integer32_c_value!(_));
    if !scalar_left || !scalar_right {
        return vec![program_type_mismatch_expression_path(facts, obligations)];
    }
    let facts = facts;
    let Some((left, right, width)) = apply_program_scalar_terms(left, right) else {
        return Vec::new();
    };
    vec![ExpressionPath {
        outcome: ExpressionOutcome::Value(if matches!(width, ScalarWidth::UInt32) {
            uint32(match operation {
                BitwiseOperation::And => OldMachineTerm::bitwise_and_at(
                    crate::kernel::MachineIntegerType::UInt32,
                    left,
                    right,
                ),
                BitwiseOperation::Or => OldMachineTerm::bitwise_or_at(
                    crate::kernel::MachineIntegerType::UInt32,
                    left,
                    right,
                ),
                BitwiseOperation::Xor => OldMachineTerm::bitwise_xor_at(
                    crate::kernel::MachineIntegerType::UInt32,
                    left,
                    right,
                ),
            })
        } else {
            int32(match operation {
                BitwiseOperation::And => OldMachineTerm::bitwise_and(left, right),
                BitwiseOperation::Or => OldMachineTerm::bitwise_or(left, right),
                BitwiseOperation::Xor => OldMachineTerm::bitwise_xor(left, right),
            })
        }),
        facts,
        obligations,
    }]
}

pub(in crate::kernel) fn apply_program_bitwise_not(
    value: ProgramValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
) -> Vec<ExpressionPath> {
    if is_wide_pointer_value(&value) {
        return vec![thin_pointer_required_path(
            "a bitwise operation",
            facts,
            obligations,
        )];
    }
    match value.numeric_value().clone() {
        // Rule C1: C promotes a `Bool` to its cast at `int32` first.
        ProgramValue::Bool(value) => vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(int32(OldMachineTerm::bitwise_not(
                OldMachineTerm::bool_word_as(MachineIntegerType::Int32, value.old_form()),
            ))),
            facts,
            obligations,
        }],
        value @ (ProgramValue::Int32(_) | ProgramValue::UInt32(_)) => {
            let Some((format, operand)) = value.written_integer_operand() else {
                unreachable!("ordinary 32-bit word");
            };
            let Ok(word) = operand.try_written_predicate_operand() else {
                return vec![program_type_mismatch_expression_path(facts, obligations)];
            };
            let word = OldMachineTerm::bitwise_not_at(format, word.into_owned());
            let value = if format == MachineIntegerType::Int32 {
                int32(word)
            } else {
                uint32(word)
            };
            vec![ExpressionPath {
                outcome: ExpressionOutcome::Value(value),
                facts,
                obligations,
            }]
        }
        narrow @ (ProgramValue::Int8(_)
        | ProgramValue::Int16(_)
        | ProgramValue::UInt8(_)
        | ProgramValue::UInt16(_)) => {
            // C promotes a narrow operand to `int32` first: its widening.
            let Some(value) = promote_program_path_value(narrow, MachineIntegerType::Int32) else {
                return Vec::new();
            };
            vec![ExpressionPath {
                outcome: ExpressionOutcome::Value(int32(OldMachineTerm::bitwise_not(value))),
                facts,
                obligations,
            }]
        }
        ProgramValue::Int64(value) => {
            let format = MachineIntegerType::Int64;
            let operand = value.into_operator_root();
            let root = match MachineOperandView::Shared(&operand).int64_constant() {
                Some(bits) => KernelTerm::machine_word(format, u128::from(!bits as u64)),
                None => {
                    KernelTerm::machine_unary_shared(format, MachineUnaryOp::BitwiseNot, operand)
                }
            };
            let Ok(result) = RetainedInt64::from_operator_result(root) else {
                return vec![program_type_mismatch_expression_path(facts, obligations)];
            };
            vec![ExpressionPath {
                outcome: ExpressionOutcome::Value(ProgramValue::Int64(result)),
                facts,
                obligations,
            }]
        }
        ProgramValue::UInt64(value) => {
            retained_uint64_operator_path(value.operator_complement(), facts, obligations)
        }
        _ => vec![program_type_mismatch_expression_path(facts, obligations)],
    }
}

/// GNU C defines arithmetic on `void *` as arithmetic on a character
/// pointer, so its operand is the byte view that converting to a character
/// pointer forms (C11 6.3.2.3p7): the allocation's bytes, not the member the
/// pointer was formed from. Linux's `container_of` steps back from a member
/// this way.
fn gnu_void_arithmetic_operand(pointer: Pointer) -> Pointer {
    if pointer.program_type() == ProgramType::VoidPointer {
        pointer.with_root_bounds()
    } else {
        pointer
    }
}

pub(super) fn pointer_value_step_width(
    pointer: &Pointer,
    expression_width: Option<u32>,
) -> Option<u32> {
    // GNU C treats void-pointer arithmetic as byte arithmetic. Other
    // pointers still require the expression's existing pointee evidence.
    if pointer.program_type() == ProgramType::VoidPointer {
        Some(1)
    } else {
        expression_width
    }
}

fn pointer_operation_step_width(
    left_step_width: Option<u32>,
    right_step_width: Option<u32>,
) -> Option<u32> {
    match (left_step_width, right_step_width) {
        (Some(left), Some(right)) if left != right => None,
        (Some(width), _) | (_, Some(width)) => Some(width),
        (None, None) => Some(4),
    }
}

fn pointer_element_index(pointer: &Address, byte_width: u32) -> Option<OldMachineTerm> {
    pointer_index_from_offset_term(&pointer.offset, byte_width)
}

fn pointer_element_indices(
    left: &Address,
    right: &Address,
    byte_width: u32,
) -> Option<(OldMachineTerm, OldMachineTerm)> {
    let zero = OldMachineTerm::constant(0);
    let (left_offset, right_offset) = (&left.offset, &right.offset);
    let relative = match (left_offset.view(), right_offset.view()) {
        _ if left_offset == right_offset => Some((zero.clone(), zero.clone())),
        (OffsetView::Add(left_base, left_addend), OffsetView::Add(right_base, right_addend))
            if left_base == right_base =>
        {
            Some((
                pointer_index_from_offset_term(left_addend, byte_width)?,
                pointer_index_from_offset_term(right_addend, byte_width)?,
            ))
        }
        (OffsetView::Add(base, addend), _) if base == right_offset => Some((
            pointer_index_from_offset_term(addend, byte_width)?,
            zero.clone(),
        )),
        (_, OffsetView::Add(base, addend)) if base == left_offset => Some((
            zero.clone(),
            pointer_index_from_offset_term(addend, byte_width)?,
        )),
        _ => None,
    };
    relative.or_else(|| {
        Some((
            pointer_element_index(left, byte_width)?,
            pointer_element_index(right, byte_width)?,
        ))
    })
}

/// The displacements added after the operands' shared coordinate. Pointer
/// formation adds to the left spine, so compare terms from the base out.
fn pointer_difference_offsets<'a>(
    left: &'a Address,
    right: &'a Address,
) -> Option<(Vec<&'a AddressOffset>, Vec<&'a AddressOffset>)> {
    fn offset_spine(mut offset: &AddressOffset) -> Vec<&AddressOffset> {
        let mut spine = Vec::new();
        while let OffsetView::Add(base, displacement) = offset.view() {
            spine.push(displacement);
            offset = base;
        }
        spine.push(offset);
        spine
    }

    // Sharing provenance does not make two independently loaded addresses
    // the same coordinate origin. External parameters, by contrast, already
    // use one shared address space and store their coordinates in the offset.
    if left.base != right.base {
        return None;
    }
    let mut left = offset_spine(&left.offset);
    let mut right = offset_spine(&right.offset);
    while matches!((left.last(), right.last()), (Some(l), Some(r)) if l == r) {
        left.pop();
        right.pop();
    }
    Some((left, right))
}

/// `left - right` in elements of `byte_width` bytes when the two addresses
/// share no written base: the signed difference of their address bits,
/// divided by the element width. C defines the result only for pointers into
/// one array object (C11 6.5.6p9), where the distance is a whole number of
/// elements, so the truncating quotient is exact.
fn symbolic_pointer_difference(left: &Address, right: &Address, byte_width: u32) -> OldMachineTerm {
    let bytes = OldMachineTerm::int64_from_uint64_bits(OldMachineTerm::uint64_subtract(
        crate::kernel::KernelTerm::written_object_pointer_word(
            MachineIntegerType::UInt64,
            left,
            None,
        ),
        crate::kernel::KernelTerm::written_object_pointer_word(
            MachineIntegerType::UInt64,
            right,
            None,
        ),
    ));
    if byte_width == 1 {
        bytes
    } else {
        OldMachineTerm::int64_divide(bytes, OldMachineTerm::int64_constant(i64::from(byte_width)))
    }
}

const INDEX_NOT_ADMITTED: &str = "an element index is not built from recorded program reads";

/// The pointer difference could not form its result from its operands'
/// terms. The program and proof cannot cause this: it is an internal error.
fn pointer_difference_refusal(
    reason: &'static str,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
) -> ExpressionPath {
    ExpressionPath {
        outcome: ExpressionOutcome::RuntimeError(RuntimeError::InternalRefusal {
            operation: "a pointer difference",
            reason,
        }),
        facts,
        obligations,
    }
}

fn apply_pointer_difference(
    left: &Address,
    right: &Address,
    byte_width: u32,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    let mut guards = Vec::new();
    let mut index = |offsets: Vec<&AddressOffset>| -> Option<SharedMachineIntegerTerm> {
        // Pointer formation folds consecutive constant advances. Check an
        // unsigned element index plus that advance in its original type:
        // n + k fits ptrdiff_t iff n <= PTRDIFF_MAX - k for k >= 0.
        if let [first, second] = offsets.as_slice()
            && let OffsetView::Constant(bytes) = first.view()
            && let OffsetView::Int64Scaled {
                index: value,
                byte_width: stride,
                unsigned: true,
            } = second.view()
            && byte_width != 0
            && stride == i64::from(byte_width)
            && bytes >= 0
            && bytes % stride == 0
        {
            let advance = bytes / stride;
            guards.push(PointerFormationGuard {
                condition: crate::kernel::assumptions::wide_index_comparison(
                    CompareRelation::LessEqual,
                    value.operand_view(),
                    MachineOperandView::Old(&OldMachineTerm::uint64_constant(
                        (i64::MAX - advance) as u64,
                    )),
                ),
                value: true,
            });
            let signed = value.checking_cast_operand(MachineIntegerType::Int64);
            return Some(SharedMachineIntegerTerm::intern(
                MachineIntegerType::Int64,
                OldMachineTerm::int64_add(
                    signed.value().clone(),
                    OldMachineTerm::int64_constant(advance),
                ),
            ));
        }
        let mut sum: Option<SharedMachineIntegerTerm> = None;
        for offset in offsets.into_iter().rev() {
            let term = exact_pointer_index_i64_with_guards(offset, Some(byte_width), &mut guards)?;
            sum = Some(match sum {
                None => term,
                Some(previous) => exact_offset_operation(
                    crate::kernel::machine_integer::Operation::Add,
                    previous.operand_view(),
                    term.operand_view(),
                    &mut guards,
                ),
            });
        }
        Some(sum.unwrap_or_else(|| {
            SharedMachineIntegerTerm::intern(
                MachineIntegerType::Int64,
                OldMachineTerm::int64_constant(0),
            )
        }))
    };
    let indices = pointer_difference_offsets(left, right)
        .and_then(|(left, right)| Some((index(left)?, index(right)?)));
    let Some((left, right)) = indices else {
        // The operands are built on different terms, such as two reads of
        // one field across a store. Their distance is the difference of
        // their addresses in elements, whatever the facts say; the proof
        // relates it to their offsets. Same-object provenance was already
        // decided or owed by the caller's guard.
        let written = symbolic_pointer_difference(left, right, byte_width);
        let Some(result) = RetainedInt64::from_exact_word(written) else {
            return vec![pointer_difference_refusal(
                "its address distance is not an admitted program word",
                facts,
                obligations,
            )];
        };
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(ProgramValue::Int64(result)),
            facts,
            obligations,
        }];
    };
    // Check the signed readings in construction order, before subtracting
    // and checking the range of the ptrdiff_t result.
    let conditions = guards
        .into_iter()
        .rev()
        .map(|guard| {
            debug_assert!(guard.value);
            guard.condition
        })
        .collect();
    apply_pointer_provenance_guards(
        conditions,
        facts,
        obligations,
        assumptions,
        move |facts, obligations| {
            let admit = |word: &SharedMachineIntegerTerm| {
                word.shared_operand()
                    .cloned()
                    .and_then(|root| RetainedInt64::from_operator_result(root).ok())
                    .or_else(|| RetainedInt64::from_exact_word(word.value().clone()))
            };
            let Some(left) = admit(&left) else {
                return vec![pointer_difference_refusal(
                    INDEX_NOT_ADMITTED,
                    facts,
                    obligations,
                )];
            };
            if right.operand_view().int64_constant() == Some(0) {
                return vec![ExpressionPath {
                    outcome: ExpressionOutcome::Value(ProgramValue::Int64(left)),
                    facts,
                    obligations,
                }];
            }
            let Some(right) = admit(&right) else {
                return vec![pointer_difference_refusal(
                    INDEX_NOT_ADMITTED,
                    facts,
                    obligations,
                )];
            };
            // The widened coordinates implement pointer subtraction. They
            // are not two C integer operands supplied by this statement.
            let internal;
            let assumptions = if assumptions.retains_written_statement_domains() {
                internal = assumptions.clone().without_written_statement_domains();
                &internal
            } else {
                assumptions
            };
            WideArithmetic::Subtract.apply(
                ProgramValue::Int64(left),
                ProgramValue::Int64(right),
                ScalarWidth::Int64,
                facts,
                obligations,
                assumptions,
            )
        },
    )
}

pub(in crate::kernel) fn pointer_order_condition(
    left: OldMachineTerm,
    right: OldMachineTerm,
    operator: ComparisonOperator,
) -> StoredConditionTerm {
    match operator {
        ComparisonOperator::LessThan => StoredConditionTerm::signed_less_than(left, right),
        ComparisonOperator::LessEqual => StoredConditionTerm::signed_less_equal(left, right),
        ComparisonOperator::GreaterThan => StoredConditionTerm::signed_greater_than(left, right),
        ComparisonOperator::GreaterEqual => StoredConditionTerm::signed_greater_equal(left, right),
        ComparisonOperator::Equal | ComparisonOperator::NotEqual => {
            unreachable!("pointer order condition received equality operator")
        }
    }
}

fn uint32_order_condition(
    left: OldMachineTerm,
    right: OldMachineTerm,
    operator: ComparisonOperator,
) -> StoredConditionTerm {
    match operator {
        ComparisonOperator::LessThan => StoredConditionTerm::unsigned_less_than(left, right),
        ComparisonOperator::LessEqual => StoredConditionTerm::unsigned_less_equal(left, right),
        ComparisonOperator::GreaterThan => StoredConditionTerm::unsigned_greater_than(left, right),
        ComparisonOperator::GreaterEqual => {
            StoredConditionTerm::unsigned_greater_equal(left, right)
        }
        ComparisonOperator::Equal | ComparisonOperator::NotEqual => {
            unreachable!("uint32 order condition received equality operator")
        }
    }
}

fn apply_same_allocation_pointer_operation(
    state: &ExecutionState,
    left: Pointer,
    right: Pointer,
    context: &'static str,
    mut facts: ExecutionFacts,
    mut obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    apply: impl FnOnce(Address, Address, ExecutionFacts, Vec<ProofObligation>) -> Vec<ExpressionPath>,
) -> Vec<ExpressionPath> {
    if retains_written_statement_domains(assumptions) {
        // This domain proves both nonnull guards and the common allocation.
        // An explicit proof is owed at entry, before adding it to the path.
        let domain = same_allocation_proposition(&left, &right);
        obligations.push(
            ProofObligation::verification_condition(domain.clone())
                .with_context(context)
                .with_statement_entry_required(true),
        );
        if add_path_fact(&mut facts, assumptions, domain).is_none() {
            return Vec::new();
        }
        return apply(
            left.into_pointer(),
            right.into_pointer(),
            facts,
            obligations,
        );
    }
    let left_is_null = pointer_object_is_null_condition(left.address());
    apply_pointer_object_nonnull_guard(
        state,
        &left.clone(),
        left_is_null,
        facts,
        obligations,
        assumptions,
        move |facts, obligations| {
            let right_is_null = pointer_object_is_null_condition(right.address());
            apply_pointer_object_nonnull_guard(
                state,
                &right.clone(),
                right_is_null,
                facts,
                obligations,
                assumptions,
                move |facts, obligations| {
                    let (guard_left, guard_right) = (left.clone(), right.clone());
                    apply_same_allocation_guard(
                        &guard_left,
                        &guard_right,
                        context,
                        facts,
                        obligations,
                        assumptions,
                        move |facts, obligations| {
                            apply(
                                left.into_pointer(),
                                right.into_pointer(),
                                facts,
                                obligations,
                            )
                        },
                    )
                },
            )
        },
    )
}

/// `same_allocation(left, right)`, the precondition of a relational
/// comparison or subtraction (`design/pointer-model.md`): decided from the
/// two provenances, or else the path continues with the fact and the
/// undefined-behavior path records its negation. Both raise as written.
fn apply_same_allocation_guard(
    left: &Pointer,
    right: &Pointer,
    context: &'static str,
    mut facts: ExecutionFacts,
    mut obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    apply: impl FnOnce(ExecutionFacts, Vec<ProofObligation>) -> Vec<ExpressionPath>,
) -> Vec<ExpressionPath> {
    let fact = same_allocation_proposition(left, right);
    if assumptions.knows_same_allocation(left, right) || facts.contains_proposition(&fact) {
        return apply(facts, obligations);
    }
    let same = StoredConditionTerm::address_equal(left.provenance(), right.provenance());
    match decide_stored_with_facts(assumptions, &facts, &same) {
        Some(true) => apply(facts, obligations),
        Some(false) => vec![ExpressionPath {
            outcome: ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::PointerArithmetic),
            facts,
            obligations,
        }],
        // Undecided here: C's precondition is the proof's to establish. It
        // becomes an obligation at the operation, stated as written, and the
        // path continues under it; the operation itself decides nothing more.
        None => {
            obligations
                .push(ProofObligation::verification_condition(fact.clone()).with_context(context));
            if add_path_fact(&mut facts, assumptions, fact).is_none() {
                return Vec::new();
            }
            apply(facts, obligations)
        }
    }
}

fn apply_pointer_object_nonnull_guard(
    state: &ExecutionState,
    pointer: &Pointer,
    is_null: StoredConditionTerm,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    apply: impl FnOnce(ExecutionFacts, Vec<ProofObligation>) -> Vec<ExpressionPath>,
) -> Vec<ExpressionPath> {
    // A pointer a stated `same_allocation` names has an allocation, so it is
    // not null.
    if pointer_has_object_provenance_evidence(state, pointer.address(), assumptions, &facts)
        || assumptions.allocation_known_nonnull(pointer.provenance())
    {
        let mut facts = facts;
        if add_condition_path_fact(&mut facts, assumptions, is_null, false).is_none() {
            return Vec::new();
        }
        return apply(facts, obligations);
    }
    apply_pointer_provenance_guard(is_null, false, facts, obligations, assumptions, apply)
}

fn pointer_has_object_provenance_evidence(
    state: &ExecutionState,
    pointer: &Address,
    assumptions: &PureFactContext,
    facts: &(impl ExecutionFactSource + ?Sized),
) -> bool {
    let decide = |condition: StoredConditionTerm| {
        decide_stored_with_facts(assumptions, facts, &condition) == Some(true)
    };
    let establishes_object = |fact: &ResourceFact| {
        let Some(range) = fact.memory_range() else {
            return false;
        };
        (!fact.is_own() || fact.has_proven_positive_quantity(assumptions))
            && decide(pointer_object_identity_condition(pointer, range.base()))
            && decide(match range.wide_bounds() {
                Some((start, end)) => {
                    StoredConditionTerm::uint64_less_than(start.clone(), end.clone())
                }
                None => StoredConditionTerm::signed_less_than(
                    range.start().clone(),
                    range.end().clone(),
                ),
            })
    };
    state
        .resources()
        .memory_object_evidence(pointer, assumptions)
        .is_some_and(establishes_object)
        || assumptions
            .composition_object_resources
            .memory_object_evidence(pointer, assumptions)
            .is_some_and(establishes_object)
        || assumptions
            .memory_loadable_candidates_for_object(pointer)
            .any(|proposition| {
                let Proposition::MemoryLoadable {
                    memory,
                    base,
                    bytes,
                    wide,
                    ..
                } = proposition
                else {
                    unreachable!("viewability object index contains only viewability facts")
                };
                // A wide fact's count is an unsigned 64-bit term.
                let positive = if *wide {
                    StoredConditionTerm::uint64_less_than(
                        OldMachineTerm::constant(0),
                        bytes.old_form().clone(),
                    )
                } else {
                    StoredConditionTerm::signed_greater_than(
                        bytes.old_form().clone(),
                        OldMachineTerm::constant(0),
                    )
                };
                crate::kernel::reasoning::memory_range_still_available(
                    memory,
                    state.memory(),
                    base,
                    assumptions,
                ) && decide(positive)
            })
}

/// Whether two pointers' known bounds put them in the same array object, as
/// pointer subtraction requires (C 6.5.6p9).
enum SameArray {
    Holds,
    Refuted,
    /// The same array exactly when every one of these conditions holds.
    When(Vec<StoredConditionTerm>),
}

/// Two pointers whose bounds are both known designate the same array exactly
/// when those bounds are the same: the same member subobject (start and
/// width), or both the whole object. When either side's bounds are not known
/// (a pointer from a parameter or loaded from memory), its array is the
/// object the same-object check already compares.
fn pointer_subtraction_same_array(left: &Pointer, right: &Pointer) -> SameArray {
    if !left.bounds_are_known() || !right.bounds_are_known() {
        return SameArray::Holds;
    }
    match (left.bounds(), right.bounds()) {
        (None, None) => SameArray::Holds,
        (Some(left), Some(right)) => {
            if left.width().as_const().is_some()
                && right.width().as_const().is_some()
                && left.width() != right.width()
            {
                return SameArray::Refuted;
            }
            if left.start() == right.start() && left.width() == right.width() {
                return SameArray::Holds;
            }
            if left.width() != right.width() {
                // Symbolic widths that are not the same term: the bounds are
                // the same subobject only if both parts agree.
                return SameArray::When(vec![
                    StoredConditionTerm::address_equal(
                        &left.start().clone(),
                        &right.start().clone(),
                    ),
                    StoredConditionTerm::int32_equal(left.width().clone(), right.width().clone()),
                ]);
            }
            SameArray::When(vec![StoredConditionTerm::address_equal(
                &left.start().clone(),
                &right.start().clone(),
            )])
        }
        // A member subobject and a whole object are different arrays.
        _ => SameArray::Refuted,
    }
}

/// [`apply_pointer_provenance_guard`] for each condition in turn: the path
/// continues where all hold, and each one's failure is undefined behavior.
fn apply_pointer_provenance_guards(
    mut conditions: Vec<StoredConditionTerm>,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    apply: impl FnOnce(ExecutionFacts, Vec<ProofObligation>) -> Vec<ExpressionPath>,
) -> Vec<ExpressionPath> {
    let Some(condition) = conditions.pop() else {
        return apply(facts, obligations);
    };
    apply_pointer_provenance_guard(
        condition,
        true,
        facts,
        obligations,
        assumptions,
        move |facts, obligations| {
            apply_pointer_provenance_guards(conditions, facts, obligations, assumptions, apply)
        },
    )
}

fn apply_pointer_provenance_guard(
    condition: StoredConditionTerm,
    expected: bool,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    apply: impl FnOnce(ExecutionFacts, Vec<ProofObligation>) -> Vec<ExpressionPath>,
) -> Vec<ExpressionPath> {
    match decide_stored_with_facts(assumptions, &facts, &condition) {
        Some(value) if value == expected => apply(facts, obligations),
        Some(_) => vec![ExpressionPath {
            outcome: ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::PointerArithmetic),
            facts,
            obligations,
        }],
        None => {
            let mut valid_facts = facts.clone();
            add_condition_path_fact(&mut valid_facts, assumptions, condition.clone(), expected)
                .expect("valid pointer provenance guard should be consistent");
            let mut paths = apply(valid_facts, obligations.clone());

            let mut invalid_facts = facts;
            add_condition_path_fact(&mut invalid_facts, assumptions, condition, !expected)
                .expect("invalid pointer provenance guard should be consistent");
            paths.push(ExpressionPath {
                outcome: ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::PointerArithmetic),
                facts: invalid_facts,
                obligations,
            });
            paths
        }
    }
}

pub(in crate::kernel) fn pointer_object_identity_condition(
    left: &Address,
    right: &Address,
) -> StoredConditionTerm {
    StoredConditionTerm::address_equal(&left.object_identity(), &right.object_identity())
}

pub(in crate::kernel) fn pointer_object_is_null_condition(
    pointer: &Address,
) -> StoredConditionTerm {
    pointer_is_null_condition(pointer.object_base())
}

/// The kernel fact `same_allocation(left, right)`: one predicate, which
/// raises to itself (`design/pointer-model.md`).
pub(in crate::kernel) fn same_allocation_proposition(
    left: &Pointer,
    right: &Pointer,
) -> Proposition {
    Proposition::Predicate {
        name: crate::kernel::SAME_ALLOCATION_PREDICATE_NAME.to_string(),
        arguments: vec![
            Term::ExecutionState(Box::new(ExecutionState::new())),
            Term::ProgramValue(ProgramValue::Pointer(left.clone()).into()),
            Term::ProgramValue(ProgramValue::Pointer(right.clone()).into()),
        ],
    }
}

/// The two owned members of the held resources that hold the compared
/// addresses, as one composition: distinct owned members are separate, so
/// the addresses inside them differ. Each side is looked up under its own
/// spelling and the spellings exact equalities give it, through the base
/// index, as a store's member is; nothing is opened and nothing else is
/// visited. The composition is assumed for the comparison and kept as a path
/// fact, as `functions::store_opened_instance_composition` keeps a store's,
/// so the pointer disequality rule reads the same two members wherever the
/// comparison is re-asked. `None` when either side lies in no owned member,
/// or both lie in one. String literal storage is not a holder: two
/// occurrences with identical bytes may be one object, so their ranges are
/// deliberately never separated.
fn compared_pointer_holders_composition(
    state: &ExecutionState,
    left: &Address,
    right: &Address,
    assumptions: &PureFactContext,
) -> Option<(ResourceContext, Proposition)> {
    let resources = state.resources();
    let holder = |pointer: &Address| {
        assumptions
            .pointer_equality_component(pointer)
            .into_iter()
            .find_map(|(spelling, _)| {
                crate::instrumentation::record_deterministic_work(1);
                assumptions
                    .owned_member_holding_access(resources, &spelling, 1)
                    .filter(|range| !matches!(range.base().base, AddressBase::StringLiteral { .. }))
                    .cloned()
            })
    };
    let left_member = holder(left)?;
    let right_member = holder(right)?;
    if left_member == right_member {
        return None;
    }
    let separation = Proposition::ResourceSeparate {
        left: Box::new(Resource::Memory(left_member.clone())),
        right: Box::new(Resource::Memory(right_member.clone())),
    };
    let composition = ResourceContext::new_with_equalities(assumptions).unchecked_with_facts(
        [left_member, right_member]
            .into_iter()
            .map(ResourceFact::own_memory),
    );
    Some((composition, separation))
}

pub(super) fn apply_program_comparison(
    state: &ExecutionState,
    operator: ComparisonOperator,
    left: ProgramValue,
    right: ProgramValue,
    left_step_width: Option<u32>,
    right_step_width: Option<u32>,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    if is_wide_pointer_value(&left) || is_wide_pointer_value(&right) {
        return vec![thin_pointer_required_path(
            "an ordered pointer comparison",
            facts,
            obligations,
        )];
    }
    if matches!(left, ProgramValue::Int128(_) | ProgramValue::UInt128(_))
        || matches!(right, ProgramValue::Int128(_) | ProgramValue::UInt128(_))
    {
        return apply_program_int128_comparison(
            operator,
            left,
            right,
            facts,
            obligations,
            assumptions,
        );
    }

    if let Some((left, right, target_type, obligations)) =
        coerce_program_float_operands(&left, &right, &obligations, assumptions)
    {
        return apply_program_float_comparison(
            left,
            right,
            target_type,
            operator,
            facts,
            obligations,
            assumptions,
        );
    }
    let (left, right) = promote_program_bool_scalar_operands(left, right);
    if let Some(width @ (ScalarWidth::Int64 | ScalarWidth::UInt64)) = scalar_width(&left, &right) {
        return apply_program_wide_comparison(
            operator,
            left,
            right,
            width,
            facts,
            obligations,
            assumptions,
        );
    }
    match (left, right) {
        (ProgramValue::Pointer(left), ProgramValue::Pointer(right)) => {
            if !pointer_types_compatible(&left, &right) {
                return vec![program_type_mismatch_expression_path(facts, obligations)];
            }
            let Some(byte_width) = pointer_operation_step_width(left_step_width, right_step_width)
            else {
                return vec![program_type_mismatch_expression_path(facts, obligations)];
            };
            apply_same_allocation_pointer_operation(
                state,
                left,
                right,
                "pointer comparison requires both pointers in one object (C11 6.5.8p5)",
                facts,
                obligations,
                assumptions,
                move |left, right, facts, obligations| {
                    let Some((left, right)) = pointer_element_indices(&left, &right, byte_width)
                    else {
                        return vec![ExpressionPath {
                            outcome: ExpressionOutcome::RuntimeError(
                                RuntimeError::UnsupportedPointerComparisonOffsets,
                            ),
                            facts,
                            obligations,
                        }];
                    };
                    condition_as_program_int32_paths(
                        pointer_order_condition(left, right, operator),
                        facts,
                        obligations,
                        assumptions,
                    )
                },
            )
        }
        (
            left @ (crate::kernel::integer32_c_value!(_)),
            right @ (crate::kernel::integer32_c_value!(_)),
        ) if scalar_width(&left, &right) == Some(ScalarWidth::UInt32) => {
            let facts = facts;
            let Some(left) = promote_program_path_value(left, MachineIntegerType::UInt32) else {
                return Vec::new();
            };
            let Some(right) = promote_program_path_value(right, MachineIntegerType::UInt32) else {
                return Vec::new();
            };
            condition_as_program_int32_paths(
                uint32_order_condition(left, right, operator),
                facts,
                obligations,
                assumptions,
            )
        }
        (
            left @ (crate::kernel::int_promoted_c_value!(_)),
            right @ (crate::kernel::int_promoted_c_value!(_)),
        ) => {
            let facts = facts;
            let Some(left) = promote_program_path_value(left, MachineIntegerType::Int32) else {
                return Vec::new();
            };
            let Some(right) = promote_program_path_value(right, MachineIntegerType::Int32) else {
                return Vec::new();
            };
            condition_as_program_int32_paths(
                pointer_order_condition(left, right, operator),
                facts,
                obligations,
                assumptions,
            )
        }
        _ => vec![program_type_mismatch_expression_path(facts, obligations)],
    }
}

pub(in crate::kernel) fn apply_program_subtract(
    state: &ExecutionState,
    left: ProgramValue,
    right: ProgramValue,
    left_step_width: Option<u32>,
    right_step_width: Option<u32>,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    if is_wide_pointer_value(&left) || is_wide_pointer_value(&right) {
        return vec![thin_pointer_required_path(
            "pointer arithmetic",
            facts,
            obligations,
        )];
    }
    if let Some((left, right, target_type, obligations)) =
        coerce_program_float_operands(&left, &right, &obligations, assumptions)
    {
        return apply_program_float_binary(
            left,
            right,
            target_type,
            FloatBinaryOperator::Subtract,
            facts,
            obligations,
        );
    }
    let (left, right) = promote_program_bool_scalar_operands(left, right);
    if let Some(width @ (ScalarWidth::Int64 | ScalarWidth::UInt64)) = scalar_width(&left, &right) {
        return WideArithmetic::Subtract.apply(left, right, width, facts, obligations, assumptions);
    }
    match (left, right) {
        (
            left @ (crate::kernel::int_promoted_c_value!(_)),
            right @ (crate::kernel::int_promoted_c_value!(_)),
        ) => {
            let facts = facts;
            let Some(left) = promote_program_path_value(left, MachineIntegerType::Int32) else {
                return Vec::new();
            };
            let Some(right) = promote_program_path_value(right, MachineIntegerType::Int32) else {
                return Vec::new();
            };
            apply_program_int32_subtract(left, right, facts, obligations, assumptions)
        }
        (
            left @ (crate::kernel::integer32_c_value!(_)),
            right @ (crate::kernel::integer32_c_value!(_)),
        ) if scalar_width(&left, &right) == Some(ScalarWidth::UInt32) => {
            let facts = facts;
            let Some(left) = promote_program_path_value(left, MachineIntegerType::UInt32) else {
                return Vec::new();
            };
            let Some(right) = promote_program_path_value(right, MachineIntegerType::UInt32) else {
                return Vec::new();
            };
            vec![ExpressionPath {
                outcome: ExpressionOutcome::Value(uint32(OldMachineTerm::subtract_at(
                    crate::kernel::MachineIntegerType::UInt32,
                    left,
                    right,
                ))),
                facts,
                obligations,
            }]
        }
        (ProgramValue::Pointer(pointer), right @ (crate::kernel::int_promoted_c_value!(_))) => {
            let facts = facts;
            let Some(right) = promote_program_path_value(right, MachineIntegerType::Int32) else {
                return Vec::new();
            };
            let Some(byte_width) = pointer_operation_step_width(
                pointer_value_step_width(&pointer, left_step_width),
                None,
            ) else {
                return vec![program_type_mismatch_expression_path(facts, obligations)];
            };
            let pointer = gnu_void_arithmetic_operand(pointer);
            pointer_offset_by_elements_paths(
                state,
                pointer,
                MachineOperandView::Old(&OldMachineTerm::subtract(
                    OldMachineTerm::constant(0),
                    right,
                )),
                byte_width,
                false,
                false,
                facts,
                obligations,
                assumptions,
            )
        }
        (
            ProgramValue::Pointer(pointer),
            right @ (ProgramValue::UInt32(_) | ProgramValue::Int64(_) | ProgramValue::UInt64(_)),
        ) => {
            let Some(byte_width) = pointer_operation_step_width(
                pointer_value_step_width(&pointer, left_step_width),
                None,
            ) else {
                return vec![program_type_mismatch_expression_path(facts, obligations)];
            };
            let pointer = gnu_void_arithmetic_operand(pointer);
            let (offset, unsigned) = match right {
                ProgramValue::UInt32(value) => {
                    let Some(word) = value.export_written_word() else {
                        return vec![program_type_mismatch_expression_path(facts, obligations)];
                    };
                    (OldMachineTerm::uint64_from_32(word), true)
                }
                ProgramValue::Int64(value) => (
                    MachineOperandView::Shared(value.operand_root())
                        .written_predicate_operand()
                        .into_owned(),
                    false,
                ),
                value @ ProgramValue::UInt64(_) => {
                    let Some(word) = crate::kernel::spec::program_value_bitvector_term(&value)
                    else {
                        return vec![program_type_mismatch_expression_path(facts, obligations)];
                    };
                    (word, true)
                }
                _ => unreachable!(),
            };
            // Negate the mathematical displacement, not a wrapping unsigned
            // C value. Guard the conversion/negation before reusing addition's
            // pointer formation and object-bound checks.
            let guard = if unsigned {
                PointerFormationGuard {
                    condition: StoredConditionTerm::uint64_less_equal(
                        offset.clone(),
                        OldMachineTerm::uint64_constant(i64::MAX as u64),
                    ),
                    value: true,
                }
            } else {
                PointerFormationGuard {
                    condition: StoredConditionTerm::int64_signed_subtract_overflows(
                        OldMachineTerm::int64_constant(0),
                        offset.clone(),
                    ),
                    value: false,
                }
            };
            let guarded = apply_pointer_formation_guards(
                pointer,
                vec![guard],
                facts,
                obligations,
                assumptions,
            );
            let offset = if unsigned {
                OldMachineTerm::int64_from_uint64_bits(offset)
            } else {
                offset
            };
            let negated = OldMachineTerm::int64_subtract(OldMachineTerm::int64_constant(0), offset);
            guarded
                .into_iter()
                .flat_map(|path| {
                    let ExpressionOutcome::Value(ProgramValue::Pointer(pointer)) = path.outcome
                    else {
                        return vec![path];
                    };
                    // Keep the existing zero-displacement treatment for null and
                    // otherwise unbounded pointers independent of integer width.
                    let (negated, wide) = if negated.int64_as_const() == Some(0) {
                        (OldMachineTerm::constant(0), false)
                    } else {
                        (negated.clone(), true)
                    };
                    pointer_offset_by_elements_paths(
                        state,
                        pointer,
                        MachineOperandView::Old(&negated),
                        byte_width,
                        false,
                        wide,
                        path.facts,
                        path.obligations,
                        assumptions,
                    )
                })
                .collect()
        }
        (ProgramValue::Pointer(left), ProgramValue::Pointer(right)) => {
            if left.program_type() != right.program_type() {
                return vec![program_type_mismatch_expression_path(facts, obligations)];
            }
            let Some(byte_width) = pointer_operation_step_width(
                pointer_value_step_width(&left, left_step_width),
                pointer_value_step_width(&right, right_step_width),
            ) else {
                return vec![program_type_mismatch_expression_path(facts, obligations)];
            };
            // C 6.5.6p9: both pointers point into the same array object. The
            // same-object check below compares whole objects; an array that is
            // a member of one is narrower, and a pointer formed from a member
            // carries that member as its known bounds.
            let same_array = match pointer_subtraction_same_array(&left, &right) {
                SameArray::Holds => None,
                SameArray::Refuted => {
                    return vec![ExpressionPath {
                        outcome: ExpressionOutcome::UndefinedBehavior(
                            UndefinedBehavior::PointerArithmetic,
                        ),
                        facts,
                        obligations,
                    }];
                }
                SameArray::When(conditions) => Some(conditions),
            };
            apply_same_allocation_pointer_operation(
                state,
                left,
                right,
                "pointer subtraction requires both pointers in one object (C11 6.5.6p9)",
                facts,
                obligations,
                assumptions,
                move |left, right, facts, obligations| {
                    apply_pointer_provenance_guards(
                        same_array.unwrap_or_default(),
                        facts,
                        obligations,
                        assumptions,
                        |facts, obligations| {
                            apply_pointer_difference(
                                &left,
                                &right,
                                byte_width,
                                facts,
                                obligations,
                                assumptions,
                            )
                        },
                    )
                },
            )
        }
        _ => vec![program_type_mismatch_expression_path(facts, obligations)],
    }
}

#[derive(Clone)]
struct PointerFormationGuard {
    condition: StoredConditionTerm,
    value: bool,
}

/// Observe the completed C integer index exactly. Facts may establish access
/// bounds, but cannot choose a different address representation.
pub(in crate::kernel) fn pointer_index_term(value: ProgramValue) -> Option<PointerIndex> {
    match value.numeric_value() {
        ProgramValue::PointerInteger(_) => unreachable!("numeric projection"),
        value @ (ProgramValue::Bool(_)
        | ProgramValue::Int8(_)
        | ProgramValue::Int16(_)
        | ProgramValue::Int32(_)
        | ProgramValue::UInt8(_)
        | ProgramValue::UInt16(_)) => Some(PointerIndex::Int32(promote_program_path_root(
            value,
            MachineIntegerType::Int32,
        )?)),
        _ => pointer_wide_index_term(value.numeric_value().clone())
            .map(|(word, unsigned)| PointerIndex::Wide(word, unsigned)),
    }
}

/// A pointer arithmetic index at the operation's width: an `int32` index
/// root, the C promotion of every value narrower than 32 bits or signed at
/// 32, or a 64-bit written word and its signedness.
pub(in crate::kernel) enum PointerIndex {
    Int32(KernelTerm),
    Wide(OldMachineTerm, bool),
}

impl PointerIndex {
    /// The address `elements` of `byte_width` bytes past `address`.
    pub(in crate::kernel) fn offset_address(&self, address: &Address, byte_width: u32) -> Address {
        match self {
            Self::Int32(root) => address.offset_by_shared_elements(
                MachineOperandView::Shared(root).retain(MachineIntegerType::Int32),
                byte_width,
            ),
            Self::Wide(word, unsigned) => {
                address.offset_by_typed_elements(word.clone(), byte_width, *unsigned, true)
            }
        }
    }
}

/// The 64-bit written index word of an unsigned 32-bit or 64-bit value, and
/// whether it is unsigned.
fn pointer_wide_index_term(value: ProgramValue) -> Option<(OldMachineTerm, bool)> {
    match value {
        ProgramValue::UInt32(value) => Some((
            OldMachineTerm::uint64_from_32(value.export_written_word()?),
            true,
        )),

        ProgramValue::Int64(value) => Some((
            MachineOperandView::Shared(value.operand_root())
                .written_predicate_operand()
                .into_owned(),
            false,
        )),
        // A 64-bit index keeps its own form, so a body's access and a
        // contract's place name one address in one spelling.
        value @ ProgramValue::UInt64(_) => Some((
            crate::kernel::spec::program_value_bitvector_term(&value)?,
            true,
        )),
        // Narrower values are `int32` indexes; the rest index nothing.
        _ => None,
    }
}

/// `pointer` displaced by `index` elements of `byte_width` bytes. An
/// `int32` index displaces by its root; a 64-bit index by its canonical
/// written word.
fn pointer_offset_by_index_paths(
    state: &ExecutionState,
    pointer: Pointer,
    index: PointerIndex,
    byte_width: u32,
    mut facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    match index {
        PointerIndex::Int32(root) => pointer_offset_by_elements_paths(
            state,
            pointer,
            MachineOperandView::Shared(&root),
            byte_width,
            false,
            false,
            facts,
            obligations,
            assumptions,
        ),
        PointerIndex::Wide(word, unsigned) => {
            let offset = canonicalized_offset_index_term(word, &mut facts);
            pointer_offset_by_elements_paths(
                state,
                pointer,
                MachineOperandView::Old(&offset),
                byte_width,
                unsigned,
                true,
                facts,
                obligations,
                assumptions,
            )
        }
    }
}

/// The address offset still uses the written compatibility form. A selected
/// unsigned word can supply it directly without a public scalar conversion.
pub(super) fn pointer_add_unsigned_word_paths(
    state: &ExecutionState,
    pointer: Pointer,
    offset: OldMachineTerm,
    byte_width: u32,
    mut facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    let offset = canonicalized_offset_index_term(offset, &mut facts);
    pointer_offset_by_elements_paths(
        state,
        gnu_void_arithmetic_operand(pointer),
        MachineOperandView::Old(&offset),
        byte_width,
        true,
        true,
        facts,
        obligations,
        assumptions,
    )
}

fn pointer_offset_by_elements_paths(
    state: &ExecutionState,
    pointer: Pointer,
    offset: MachineOperandView<'_>,
    byte_width: u32,
    unsigned: bool,
    wide: bool,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    if pointer.is_wide() {
        return vec![thin_pointer_required_path(
            "pointer arithmetic",
            facts,
            obligations,
        )];
    }
    let value = pointer;
    let pointer = value.address().clone();

    // C11 6.5.6p8 defines additive pointer arithmetic only for a pointer that
    // designates an element of an array object or one past its end. A null
    // pointer designates no object, so the sum has no value to compare or
    // dereference; without this the displaced pointer carried a nonzero
    // offset and compared unequal to null, which decided a branch C leaves
    // undefined. Displacing by zero is left alone: it is the shape real code
    // writes, and C23 defines it.
    let zero_term = match (wide, unsigned) {
        (true, true) => OldMachineTerm::uint64_constant(0),
        (true, false) => OldMachineTerm::int64_constant(0),
        (false, _) => OldMachineTerm::constant(0),
    };
    let zero = match offset {
        MachineOperandView::Old(offset) => {
            let condition = if wide {
                StoredConditionTerm::int64_equal(offset.clone(), zero_term)
            } else {
                StoredConditionTerm::int32_equal(offset.clone(), zero_term)
            };
            crate::kernel::canonical_condition_fact(&Proposition::condition_is(condition, true))
        }
        MachineOperandView::Shared(_) => Proposition::condition_is(
            StoredConditionTerm::machine_compare_views(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [offset, MachineOperandView::Old(&zero_term)],
            ),
            true,
        ),
    };
    // A C machine index needs scalar equality evidence, not alpha matching
    // against logical requirements. The latter forces the deferred identity
    // index for every ambient fact even when this zero test misses.
    let zero_is_known = |context: &PureFactContext| {
        context.proves_exact(&zero)
            || context.contains_known(&zero)
            || matches!(&zero, Proposition::ConditionIs(condition, value)
                if PureFactContext::decide_intrinsic_operand(condition.producer_view()) == Some(*value))
            || (wide && context.wide_constant_from_equalities_view(offset) == Some(0))
    };
    let literally_zero = matches!(&zero, Proposition::ConditionIs(condition, value)
        if PureFactContext::decide_intrinsic_operand(condition.producer_view()) == Some(*value));
    let written_null_domain = pointer.is_in_null_block()
        && retains_written_statement_domains(assumptions)
        && !literally_zero;
    let displaces = !written_null_domain
        && !(zero_is_known(assumptions)
            || (!facts.is_empty()
                && zero_is_known(&assumptions_with_path_context(assumptions, &facts, &[]))));
    if pointer.is_in_null_block() && displaces {
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::PointerArithmetic),
            facts,
            obligations,
        }];
    }

    let mut obligations = obligations;
    if written_null_domain {
        obligations.push(
            ProofObligation::verification_condition(zero)
                .with_context("null pointer arithmetic requires zero displacement")
                .with_statement_entry_required(true),
        );
    }

    // Only a literal zero offset spells the result as the pointer itself;
    // an offset the facts prove zero keeps its written displacement.
    let result = if literally_zero {
        pointer.clone()
    } else {
        match offset {
            MachineOperandView::Old(offset) => {
                pointer.offset_by_typed_elements(offset.clone(), byte_width, unsigned, wide)
            }
            MachineOperandView::Shared(_) => pointer
                .offset_by_shared_elements(offset.retain(MachineIntegerType::Int32), byte_width),
        }
    };
    // A byte displacement `i * K` keeps its written spelling. When the facts
    // decide the product does not wrap, the path keeps that it is defined,
    // as the range of its exact value, so the equality graph relates the
    // byte offset to element `i` at stride `K` (`byte_product_offsets`).
    // The term is the same either way.
    let mut facts = facts;
    let defined = match offset {
        _ if literally_zero => None,
        MachineOperandView::Old(offset) => {
            byte_product_defined(offset, byte_width, unsigned, wide, &facts, assumptions)
        }
        MachineOperandView::Shared(_) => {
            byte_product_defined_view(offset, byte_width, &facts, assumptions)
        }
    };
    if let Some(defined) = defined {
        // Only a path whose facts are already contradictory can refuse it,
        // and such a path decides every condition; it needs no relation.
        let _ = add_path_fact(&mut facts, assumptions, defined);
    }
    // The formation checks may use the facts: a displacement they prove zero
    // is checked as the pointer itself.
    let checked = if displaces {
        result.clone()
    } else {
        pointer.clone()
    };
    let mut guards = Vec::new();
    let mut owed = Vec::new();

    // Pointer offsets are exact i64 terms, but the source index is a signed
    // int32. Once a pointer has a known element index, the next addition must
    // stay in that signed domain when its next operand is also int32. A
    // wide operand needs a wide addition guard instead. This catches the cumulative case
    // `data + INT_MAX + 1`, even though each individual source operand is a
    // valid int32.
    // An unsigned 64-bit operand decided to be at most `INT_MAX` cannot
    // overflow the sum with a signed 32-bit index, so it owes no guard:
    // the guard below reads the operand as signed, which order facts over
    // an unsigned value do not decide.
    let small_unsigned = wide && unsigned && assumptions.uint64_index_fits_int32_view(offset);
    if let Some(index) = pointer_index_from_offset(&pointer, byte_width)
        && index != OldMachineTerm::constant(0)
        && !matches!(offset, MachineOperandView::Old(word) if *word == OldMachineTerm::constant(0))
        && !small_unsigned
    {
        guards.push(PointerFormationGuard {
            condition: match offset {
                MachineOperandView::Old(offset) if wide => {
                    StoredConditionTerm::int64_signed_add_overflows(
                        OldMachineTerm::int64_from_32(index),
                        offset.clone(),
                    )
                }
                MachineOperandView::Old(offset) => {
                    StoredConditionTerm::signed_add_overflows(index, offset.clone())
                }
                MachineOperandView::Shared(_) => StoredConditionTerm::machine_overflows_views(
                    MachineIntegerType::Int32,
                    OverflowOperation::Add,
                    [MachineOperandView::Old(&index), offset],
                ),
            },
            value: false,
        });
    }

    // A resource-backed read may legitimately refer to storage that has not
    // been materialized in the byte map yet. Let that explicit memory range
    // extend the concrete materialization bound; it is still only consulted
    // when the result (including a range endpoint) is provably in the range.
    let membership =
        held_range_membership(state, assumptions, &facts, &pointer, &checked, byte_width);
    if !matches!(membership, HeldRangeMembership::Inside) {
        let Some(bounds) = address_base_bounds(state, &checked, byte_width, assumptions) else {
            return Vec::new();
        };
        guards.extend(bounds);
        // C11 6.5.6p8 defines the sum only for a result inside the array
        // object or one past its end. When the state does not record the
        // block's size (every pointer parameter, and every symbolic or
        // loaded pointer), the ranges it holds in that block are the only
        // bounds it knows, so the result must lie in one of them, one-past
        // end included. A range decided to exclude the result drops out: when
        // the facts exclude it from every range the formation is refused, and
        // when exactly one range is left undecided its bounds are owed, as
        // refused paths carrying their negation. The normal path does not
        // assume them: a specification term `p + i` is evaluated through this
        // same operation and keeps the facts it had, and a proof that
        // verified before the bound existed sees the same facts. A block
        // with no range that resolves the result owes nothing here; the
        // access through the pointer is what is refused then. Displacing by
        // zero is left alone, as for null.
        if displaces && state.memory().block_size(&checked.base).is_none() {
            match membership {
                HeldRangeMembership::Inside => {
                    unreachable!("a contained pointer owes no formation guard")
                }
                HeldRangeMembership::Undecided(range_guards) => {
                    let Some(refused) = owed_guard_paths(
                        range_guards,
                        &facts,
                        &obligations,
                        assumptions,
                        &UndefinedBehavior::PointerArithmetic,
                    ) else {
                        return vec![ExpressionPath {
                            outcome: ExpressionOutcome::UndefinedBehavior(
                                UndefinedBehavior::PointerArithmetic,
                            ),
                            facts,
                            obligations,
                        }];
                    };
                    owed = refused;
                }
                HeldRangeMembership::Outside => {
                    return vec![ExpressionPath {
                        outcome: ExpressionOutcome::UndefinedBehavior(
                            UndefinedBehavior::PointerArithmetic,
                        ),
                        facts,
                        obligations,
                    }];
                }
                HeldRangeMembership::Unknown => {}
            }
        }
    }

    // A pointer into a subobject stays in it, one past its end included.
    match subobject_formation_guards(
        &value,
        &checked,
        &facts,
        &obligations,
        assumptions,
        state.resources(),
    ) {
        Ok(subobject) => guards.extend(subobject),
        Err(()) => {
            owed.push(ExpressionPath {
                outcome: ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::PointerArithmetic),
                facts,
                obligations,
            });
            return owed;
        }
    }
    owed.extend(apply_pointer_formation_guards(
        value.with_address(result),
        guards,
        facts,
        obligations,
        assumptions,
    ));
    owed
}

/// That a byte displacement `index * stride`, an `int32` product by a
/// constant from two to `INT_MAX`, is defined, when the facts decide it does
/// not overflow: the range of its exact value, which `defined(index * stride)`
/// states.
///
/// The C multiplication that produced the product refused its overflowing
/// path, so the facts decide it: as a path fact when the operands left it
/// open, or from their bounds. The range is stated on the product's own
/// operands, the ones the equality graph rebuilds the product from. One
/// decision on the operation's operands; no fact is scanned.
fn byte_product_defined(
    offset: &OldMachineTerm,
    byte_width: u32,
    unsigned: bool,
    wide: bool,
    facts: &(impl ExecutionFactSource + ?Sized),
    assumptions: &PureFactContext,
) -> Option<Proposition> {
    if byte_width != 1 || unsigned || wide {
        return None;
    }
    let binary_term!(Int32, Multiply, left, right) = offset else {
        return None;
    };
    let stride = match (left.as_const(), right.as_const()) {
        (None, Some(stride)) | (Some(stride), None) => stride,
        _ => return None,
    };
    if !(2..=i32::MAX as u32).contains(&stride) {
        return None;
    }
    // Decided as the multiplication stated it, with exact loads normalized.
    let decided = StoredConditionTerm::signed_multiply_overflows(
        normalize_exact_memory_loads_in_bitvector(left, assumptions),
        normalize_exact_memory_loads_in_bitvector(right, assumptions),
    );
    if decide_stored_with_facts(assumptions, facts, &decided) != Some(false) {
        return None;
    }
    let query = crate::kernel::machine_integer::definedness::OverflowQueryView::from_operands(
        MachineIntegerType::Int32,
        crate::kernel::machine_integer::Operation::Multiply,
        [left.as_ref(), right.as_ref()].map(MachineOperandView::Old),
    )?;
    let [upper, lower] = query.bounds();
    Some(Proposition::And(Box::new(upper), Box::new(lower)))
}

/// [`byte_product_defined`] for an `int32` index root: `i * K` with a
/// constant stride `K` in `2..=INT_MAX`, decided not to overflow, yields the
/// bounds of its exact value. The decision reads the multiplication's own
/// operands; facts only decide it.
fn byte_product_defined_view(
    offset: MachineOperandView<'_>,
    byte_width: u32,
    facts: &(impl ExecutionFactSource + ?Sized),
    assumptions: &PureFactContext,
) -> Option<Proposition> {
    if byte_width != 1 {
        return None;
    }
    let (MachineIntegerType::Int32, MachineBinaryOp::Multiply, [left, right]) = offset.binary()?
    else {
        return None;
    };
    let stride = match (left.word32_constant(), right.word32_constant()) {
        (None, Some(stride)) | (Some(stride), None) => stride,
        _ => return None,
    };
    if !(2..=i32::MAX as u32).contains(&stride) {
        return None;
    }
    let decided = StoredConditionTerm::machine_overflows_views(
        MachineIntegerType::Int32,
        OverflowOperation::Multiply,
        [left, right],
    );
    if decide_stored_with_facts(assumptions, facts, &decided) != Some(false) {
        return None;
    }
    let query = crate::kernel::machine_integer::definedness::OverflowQueryView::from_operands(
        MachineIntegerType::Int32,
        crate::kernel::machine_integer::Operation::Multiply,
        [left, right],
    )?;
    let [upper, lower] = query.bounds();
    Some(Proposition::And(Box::new(upper), Box::new(lower)))
}

pub(in crate::kernel) fn pointer_offset_by_bytes_paths(
    state: &ExecutionState,
    pointer: Pointer,
    bytes: impl Into<crate::kernel::LayoutOffset>,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    if pointer.is_wide() {
        return vec![thin_pointer_required_path(
            "a member offset",
            facts,
            obligations,
        )];
    }
    let bytes = bytes.into();
    let value = pointer;
    let pointer = value.address().clone();
    if pointer.base.is_function() && bytes != crate::kernel::LayoutOffset::Bytes(0) {
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::RuntimeError(
                RuntimeError::UnsupportedFunctionPointerOffset,
            ),
            facts,
            obligations,
        }];
    }
    let result = pointer.offset_by_layout(bytes);
    let Some(mut guards) = address_base_bounds(state, &result, 1, assumptions) else {
        return Vec::new();
    };
    match subobject_formation_guards(
        &value,
        &result,
        &facts,
        &obligations,
        assumptions,
        state.resources(),
    ) {
        Ok(subobject) => guards.extend(subobject),
        Err(()) => {
            return vec![ExpressionPath {
                outcome: ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::PointerArithmetic),
                facts,
                obligations,
            }];
        }
    }
    apply_pointer_formation_guards(
        value.with_address(result),
        guards,
        facts,
        obligations,
        assumptions,
    )
}

fn pointer_index_from_offset(pointer: &Address, byte_width: u32) -> Option<OldMachineTerm> {
    if pointer.base != AddressBase::ExternalArgument {
        return pointer_index_from_offset_term(&pointer.offset, byte_width);
    }

    // External argument pointers carry a symbolic shared-memory offset, not
    // an element index from the beginning of an object. Only the additions
    // structurally introduced after that opaque base participate in the
    // cumulative-index check. Concrete zero-based test pointers retain the
    // direct fallback so their first large addition is checked on the next
    // operation as well.
    pointer
        .offset
        .as_const()
        .and_then(|offset| pointer_index_from_concrete_offset(offset, byte_width))
        .or_else(|| pointer_arithmetic_index(&pointer.offset, byte_width))
}

fn pointer_index_from_offset_term(
    offset: &AddressOffset,
    byte_width: u32,
) -> Option<OldMachineTerm> {
    if byte_width == 1 {
        byte_offset_from_pointer_offset(offset)
    } else {
        element_index_from_offset(offset, byte_width)
    }
}

fn pointer_index_from_concrete_offset(offset: i64, byte_width: u32) -> Option<OldMachineTerm> {
    if byte_width == 0 || offset % i64::from(byte_width) != 0 {
        return None;
    }
    let index = offset / i64::from(byte_width);
    (i32::MIN as i64..=i32::MAX as i64)
        .contains(&index)
        .then_some(OldMachineTerm::constant((index as i32) as u32))
}

fn pointer_arithmetic_index(offset: &AddressOffset, byte_width: u32) -> Option<OldMachineTerm> {
    let OffsetView::Add(left, right) = offset.view() else {
        return None;
    };
    let right = pointer_index_from_offset_term(right, byte_width)?;
    let left = match left.view() {
        OffsetView::Add(..) => pointer_arithmetic_index(left, byte_width)?,
        // The first addend is the pointer's opaque base. It is not an
        // element displacement, even if its byte representation happens to
        // be aligned.
        _ => OldMachineTerm::constant(0),
    };
    Some(OldMachineTerm::add(left, right))
}

fn pointer_offset_contains_int64_scaled(offset: &AddressOffset) -> bool {
    match offset.view() {
        OffsetView::Int64Scaled { .. } => true,
        OffsetView::Add(left, right) => {
            pointer_offset_contains_int64_scaled(left)
                || pointer_offset_contains_int64_scaled(right)
        }
        OffsetView::Constant(_) | OffsetView::Variable(_) | OffsetView::Int32Scaled { .. } => false,
    }
}

/// Build the selected exact byte-coordinate operation and its ordinary range
/// obligations. This is checking reconstruction, never Surface lowering.
fn exact_offset_operation(
    operation: crate::kernel::machine_integer::Operation,
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
    guards: &mut Vec<PointerFormationGuard>,
) -> SharedMachineIntegerTerm {
    use crate::kernel::machine_integer::{Operation, definedness::OverflowQueryView};
    let ty = MachineIntegerType::Int64;
    // A wide coordinate uses signed bits after its unsigned maximum-index
    // guard. Keep literal observations in that format too; the stored operand
    // retains its written unsigned spelling.
    let signed_literal = |value: MachineOperandView<'_>| {
        value
            .literal()?
            .int64_as_const()
            .map(OldMachineTerm::int64_constant)
    };
    let a_literal = signed_literal(left);
    let b_literal = signed_literal(right);
    let observed = [
        a_literal
            .as_ref()
            .map(MachineOperandView::Old)
            .unwrap_or(left),
        b_literal
            .as_ref()
            .map(MachineOperandView::Old)
            .unwrap_or(right),
    ];
    let (a, b) = (left.int64_constant(), right.int64_constant());
    let bounds = if let (Some(a), Some(b)) = (a, b) {
        // Native overflow constructors decide two constant readings directly.
        // Retain that cheap decision as ordinary constant range propositions.
        let (a, b) = (IntegerTerm::constant_i64(a), IntegerTerm::constant_i64(b));
        let exact = match operation {
            Operation::Add => IntegerTerm::add(a, b),
            Operation::Multiply => IntegerTerm::multiply(a, b),
            Operation::Subtract => unreachable!("coordinate construction uses sum and scale"),
        };
        crate::kernel::machine_integer::definedness::ordinary_bounds(ty, exact)
    } else {
        OverflowQueryView::from_operands(ty, operation, observed)
            .expect("signed coordinate operation")
            .bounds()
    };
    for bound in bounds {
        let Proposition::ConditionIs(condition, value) = bound else {
            unreachable!("ordinary range bound");
        };
        guards.push(PointerFormationGuard {
            condition: condition.clone(),
            value,
        });
    }
    let op = match operation {
        Operation::Add => MachineBinaryOp::Add,
        Operation::Multiply => MachineBinaryOp::Multiply,
        Operation::Subtract => unreachable!("coordinate construction uses sum and scale"),
    };
    // Match the native signed-wide constructors: recursive constant readings,
    // and the zero/one product identities, but no symbolic add-zero folding.
    if operation == Operation::Multiply {
        if b == Some(1) {
            return left.retain(ty);
        }
        if a == Some(1) {
            return right.retain(ty);
        }
        if a == Some(0) || b == Some(0) {
            return SharedMachineIntegerTerm::intern(ty, OldMachineTerm::int64_constant(0));
        }
    }
    if let (Some(a), Some(b)) = (a, b) {
        return SharedMachineIntegerTerm::intern(
            ty,
            OldMachineTerm::machine_binary(
                ty,
                op,
                OldMachineTerm::int64_constant(a),
                OldMachineTerm::int64_constant(b),
            ),
        );
    }
    let result = KernelTerm::machine_binary_shared(
        ty,
        op,
        [left, right].map(|value| KernelTerm::retained_machine_operand(ty, value)),
    );
    MachineOperandView::Shared(&result).retain(ty)
}

fn exact_pointer_offset_i64_with_guards(
    offset: &AddressOffset,
    guards: &mut Vec<PointerFormationGuard>,
) -> Option<SharedMachineIntegerTerm> {
    exact_pointer_index_i64_with_guards(offset, None, guards)
}

fn exact_pointer_index_i64_with_guards(
    offset: &AddressOffset,
    element_width: Option<u32>,
    guards: &mut Vec<PointerFormationGuard>,
) -> Option<SharedMachineIntegerTerm> {
    use crate::kernel::machine_integer::Operation;
    use MachineIntegerType as T;
    use MachineOperandView as V;
    let width = i64::from(element_width.unwrap_or(1));
    let scale = |bytes: i64| (width > 0 && bytes % width == 0).then(|| bytes / width);
    match offset.view() {
        OffsetView::Constant(value) => Some(SharedMachineIntegerTerm::intern(
            T::Int64,
            OldMachineTerm::int64_constant(scale(value)?),
        )),
        OffsetView::Variable(_) => None,
        OffsetView::Add(left, right) => {
            let left = exact_pointer_index_i64_with_guards(left, element_width, guards)?;
            let right = exact_pointer_index_i64_with_guards(right, element_width, guards)?;
            Some(exact_offset_operation(
                Operation::Add,
                left.operand_view(),
                right.operand_view(),
                guards,
            ))
        }
        OffsetView::Int32Scaled {
            index: value,
            byte_width,
        } => {
            let scale = scale(byte_width)?;
            let left = value
                .operand_view()
                .retain(T::Int32)
                .checking_cast_operand(T::Int64);
            if element_width.is_some() && scale == 1 {
                return Some(left);
            }
            Some(exact_offset_operation(
                Operation::Multiply,
                left.operand_view(),
                V::Old(&OldMachineTerm::int64_constant(scale)),
                guards,
            ))
        }
        OffsetView::Int64Scaled { byte_width: 0, .. } => Some(SharedMachineIntegerTerm::intern(
            T::Int64,
            OldMachineTerm::int64_constant(0),
        )),
        OffsetView::Int64Scaled {
            index: value,
            byte_width,
            unsigned,
        } => {
            let scale = scale(byte_width)?;
            if unsigned {
                let width = u64::try_from(scale).ok().filter(|width| *width > 0)?;
                guards.push(PointerFormationGuard {
                    condition: crate::kernel::assumptions::wide_index_comparison(
                        CompareRelation::LessEqual,
                        value.operand_view(),
                        V::Old(&OldMachineTerm::uint64_constant(i64::MAX as u64 / width)),
                    ),
                    value: true,
                });
            }
            let signed;
            let value = if element_width.is_some() {
                signed = value.checking_cast_operand(T::Int64);
                if scale == 1 {
                    return Some(signed);
                }
                &signed
            } else {
                &value
            };
            Some(exact_offset_operation(
                Operation::Multiply,
                value.operand_view(),
                V::Old(&OldMachineTerm::int64_constant(scale)),
                guards,
            ))
        }
    }
}

fn formation_comparison(
    format: MachineIntegerType,
    relation: CompareRelation,
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
) -> StoredConditionTerm {
    crate::kernel::machine_integer::comparison::condition_for_operand_views(
        format,
        relation,
        [left, right],
    )
}

/// Divide an admitted byte size by a positive stride, or use its exact
/// written element count when the size spells a checked product.
fn wide_allocation_element_limit(
    size: &AllocationSize,
    stride: i64,
    format: MachineIntegerType,
) -> KernelTerm {
    use MachineIntegerType as T;
    debug_assert!(stride > 0);
    if stride == 1 {
        return size.wide_byte_operand(format);
    }
    if size.kind() == AllocationSizeKind::UInt64
        && let Ok(width) = u32::try_from(stride)
        && let Some(count) = size.stored_element_count(width)
    {
        let count = KernelTerm::written_machine_operand_view(T::UInt64, count.operand_view());
        if format == T::UInt64 {
            return count;
        }
        return crate::kernel::spec::execution_machine_cast(
            &ExecutionValue::Shared(count.clone()),
            T::Int64,
            IntegerCastMode::CConversion,
        )
        .unwrap_or_else(|| count.with_machine_observation_type(T::Int64));
    }
    let bytes = size.wide_byte_operand(format);
    let value = MachineOperandView::Shared(&bytes);
    let literal = match format {
        T::Int64 => value.int64_constant().map(|n| (n / stride) as u64),
        T::UInt64 => value.uint64_constant().map(|n| n / stride as u64),
        _ => unreachable!("wide bound format"),
    };
    if let Some(bits) = literal {
        return KernelTerm::machine_word(format, u128::from(bits));
    }
    let divisor = KernelTerm::machine_word(format, stride as u128);
    KernelTerm::machine_binary_shared(format, MachineBinaryOp::Divide, [bytes, divisor])
}

fn address_base_bounds(
    state: &ExecutionState,
    pointer: &Address,
    byte_width: u32,
    assumptions: &PureFactContext,
) -> Option<Vec<PointerFormationGuard>> {
    // The block's byte count is read through its size kind: a 32-bit
    // size (in `0..=INT32_MAX`) zero extends into the 64-bit comparisons
    // and is an `int32` in the 32-bit ones. A 64-bit size (at most
    // `PTRDIFF_MAX`) is compared with a sign-extended 32-bit offset instead.
    let Some(allocation_size) = state.memory().block_allocation_size(&pointer.base).cloned() else {
        return Some(Vec::new());
    };

    // Concrete offsets can exceed the signed bitvector representation. Check
    // those directly against the byte-sized block instead of silently
    // rebuilding them through a wrapping int32 term.
    if let (Some(offset), Some(size)) = (
        pointer.offset.as_const(),
        allocation_size
            .int32_byte_operand()
            .and_then(MachineOperandView::word32_constant),
    ) {
        if offset < 0 || offset > i64::from(size) {
            return Some(vec![PointerFormationGuard {
                condition: StoredConditionTerm::signed_less_equal(
                    OldMachineTerm::constant(1),
                    OldMachineTerm::constant(0),
                ),
                value: true,
            }]);
        }
        return Some(Vec::new());
    }

    // A field of a symbolic layout lies inside its object: its address in
    // a block of `sizeof(L)` is in bounds by the layout's rule, by lookup.
    if let Some((None, layout, _)) =
        crate::kernel::SymbolicLayoutName::field_displacement(&pointer.offset)
        && *allocation_size.bytes() == layout.size_term()
    {
        return Some(Vec::new());
    }

    if allocation_size.kind() == AllocationSizeKind::UInt64
        && retains_written_statement_domains(assumptions)
        && let Some(guards) = written_accumulated_wide_block_bounds(
            &pointer.offset,
            &allocation_size,
            byte_width,
            assumptions,
        )
    {
        return Some(guards);
    }

    if allocation_size.kind() == AllocationSizeKind::UInt64
        && let Some(guards) =
            wide_element_block_bounds(&pointer.offset, &allocation_size, assumptions)
    {
        return Some(guards);
    }

    if let OffsetView::Int64Scaled {
        index: value,
        byte_width: scale,
        unsigned,
    } = pointer.offset.view()
        && scale > 0
    {
        // Compare the original 64-bit element count to the number of elements
        // the block can hold. Rebuilding it as a 32-bit residue can certify an
        // index several GiB past the block as a small in-bounds number.
        // A 64-bit size states its element count where its byte count
        // spells one (it was admitted exact, so `n * w` holds `n`).
        let format = if unsigned {
            MachineIntegerType::UInt64
        } else {
            MachineIntegerType::Int64
        };
        let limit = wide_allocation_element_limit(&allocation_size, scale, format);
        let mut guards = Vec::new();
        if !unsigned {
            guards.push(PointerFormationGuard {
                condition: formation_comparison(
                    MachineIntegerType::Int64,
                    CompareRelation::GreaterEqual,
                    value.operand_view(),
                    MachineOperandView::Old(&OldMachineTerm::int64_constant(0)),
                ),
                value: true,
            });
        }
        guards.push(PointerFormationGuard {
            condition: formation_comparison(
                format,
                CompareRelation::LessEqual,
                value.operand_view(),
                MachineOperandView::Shared(&limit),
            ),
            value: true,
        });
        return Some(guards);
    }

    if pointer_offset_contains_int64_scaled(&pointer.offset) {
        let mut guards = Vec::new();
        let Some(offset) = exact_pointer_offset_i64_with_guards(&pointer.offset, &mut guards)
        else {
            // An opaque pointer-offset variable cannot be reinterpreted as a
            // 32-bit residue. Refuse to construct an unchecked normal path.
            return None;
        };
        guards.extend([
            PointerFormationGuard {
                condition: formation_comparison(
                    MachineIntegerType::Int64,
                    CompareRelation::GreaterEqual,
                    offset.operand_view(),
                    MachineOperandView::Old(&OldMachineTerm::int64_constant(0)),
                ),
                value: true,
            },
            PointerFormationGuard {
                condition: formation_comparison(
                    MachineIntegerType::Int64,
                    CompareRelation::LessEqual,
                    offset.operand_view(),
                    MachineOperandView::Shared(
                        &allocation_size.wide_byte_operand(MachineIntegerType::Int64),
                    ),
                ),
                value: true,
            },
        ]);
        return Some(guards);
    }

    if allocation_size.kind() == AllocationSizeKind::UInt64 {
        return wide_block_bounds_of_32_bit_offset(&pointer.offset, &allocation_size);
    }
    let block_size = allocation_size.int32_byte_operand()?;
    if byte_width == 1
        && let Some(guards) = strided_block_bounds(&pointer.offset, block_size)
    {
        return Some(guards);
    }

    let offset = if byte_width == 1 {
        shared_byte_offset_from_pointer_offset(&pointer.offset)
    } else {
        shared_element_index_from_offset(&pointer.offset, byte_width)
    };
    let Some(offset) = offset else {
        return Some(Vec::new());
    };
    let Some(size) = element_count_from_byte_operand(block_size, byte_width) else {
        return Some(Vec::new());
    };

    Some(vec![
        PointerFormationGuard {
            condition: crate::kernel::assumptions::index_comparison(
                CompareRelation::GreaterEqual,
                offset.operand_view(),
                MachineOperandView::Old(&OldMachineTerm::constant(0)),
            ),
            value: true,
        },
        PointerFormationGuard {
            condition: crate::kernel::assumptions::index_comparison(
                CompareRelation::LessEqual,
                offset.operand_view(),
                MachineOperandView::Shared(&size),
            ),
            value: true,
        },
    ])
}

/// Reuse the written element bounds of an exactly accumulated signed index.
fn written_accumulated_wide_block_bounds(
    offset: &AddressOffset,
    size: &AllocationSize,
    byte_width: u32,
    assumptions: &PureFactContext,
) -> Option<Vec<PointerFormationGuard>> {
    use super::retained_expression::{
        written_int32_element_index, written_wide_pointer_index_bounds,
    };

    let OffsetView::Add(..) = offset.view() else {
        return None;
    };
    let index = written_int32_element_index(offset, byte_width, &mut |[left, right]| {
        let overflow = StoredConditionTerm::signed_add_overflows(left.clone(), right.clone());
        (assumptions.decide_boolean_operand(overflow.producer_view()) == Some(false)).then_some(())
    })?;
    let count = size.stored_element_count(byte_width)?;
    let (lower, upper) = written_wide_pointer_index_bounds(
        MachineIntegerType::Int32,
        MachineOperandView::Old(&index),
        MachineOperandView::Old(&OldMachineTerm::uint64_constant(0)),
        count.operand_view(),
        CompareRelation::LessEqual,
    )?;
    Some(
        [lower, upper]
            .map(|condition| PointerFormationGuard {
                condition,
                value: true,
            })
            .into(),
    )
}

/// The formation bound of an address in a block with a 64-bit size `n *
/// k` (a constant `k`), stated over its elements: a constant byte offset `c`
/// is `ceil(c / k) <= n` (`c <= bytes` for another size), and `i * k + c`
/// with `0 <= c < k` (a field of element `i` of a struct array,
/// [`scaled_element_offset`]) is `0 <= i` and `i <= n` when `c == 0`, else
/// `i < n` ([`wide_index_bound_conditions`]).
///
/// The byte spelling `offset <= n * k` compares with the wrapping `uint64`
/// product, which the facts about `n` do not decide. The element spelling is
/// equivalent because the size was admitted with `n <= PTRDIFF_MAX / k`
/// decided (`uint64_allocation_size_bytes_are_exact` in `eval/statements.rs`),
/// so `n * k` is the mathematical byte count, as [`AllocationSize::element_count`]
/// reads it; then `0 <= i <= n` also rules out overflow of an `int64`
/// product `i * k`. `None` for another offset or size shape, which the
/// caller compares in bytes.
///
/// [`scaled_element_offset`]: crate::kernel::reasoning::scaled_element_offset
/// [`wide_index_bound_conditions`]: crate::kernel::reasoning::wide_index_bound_conditions
fn wide_element_block_bounds(
    offset: &AddressOffset,
    size: &AllocationSize,
    assumptions: &PureFactContext,
) -> Option<Vec<PointerFormationGuard>> {
    let guard = |condition| PointerFormationGuard {
        condition,
        value: true,
    };
    if let OffsetView::Constant(bytes) = offset.view() {
        let bytes = u64::try_from(bytes).ok()?;
        let (count, bound) =
            crate::kernel::reasoning::uint64_size_in_elements(size.byte_operand(), bytes);
        let bound = KernelTerm::machine_word(MachineIntegerType::UInt64, bound.into());
        return Some(vec![guard(
            StoredConditionTerm::written_unsigned_word64_order_views(
                CompareRelation::LessEqual,
                MachineOperandView::Shared(&bound),
                count,
            ),
        )]);
    }
    if matches!(offset.view(), OffsetView::Int32Scaled { .. }) {
        // A bare 32-bit index keeps its own rule.
        return None;
    }
    let element = crate::kernel::reasoning::scaled_element_offset(offset)?;
    if !(0..element.stride).contains(&element.field) {
        return None;
    }
    let count = size.stored_element_count(u32::try_from(element.stride).ok()?)?;
    Some(
        crate::kernel::reasoning::wide_index_bound_conditions(
            &element.index,
            element.signed,
            count.operand_view(),
            element.field != 0,
            assumptions,
        )
        .into_iter()
        .map(guard)
        .collect(),
    )
}

/// The formation bound of a pointer with a 32-bit offset into a block with a
/// 64-bit size, at 64 bits: `0 <= i <= count` for one scaled `int32` index
/// `i` (with the block's element count where its size spells one), else
/// `0 <= offset <= bytes` over the exact 64-bit byte offset. An offset with
/// no exact reading has no checked normal path.
fn wide_block_bounds_of_32_bit_offset(
    offset: &AddressOffset,
    size: &AllocationSize,
) -> Option<Vec<PointerFormationGuard>> {
    if let OffsetView::Int32Scaled {
        index: value,
        byte_width: scale,
    } = offset.view()
        && scale > 0
    {
        u32::try_from(scale).ok()?;
        let limit = wide_allocation_element_limit(size, scale, MachineIntegerType::Int64);
        return Some(vec![
            PointerFormationGuard {
                condition: formation_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::GreaterEqual,
                    value.operand_view(),
                    MachineOperandView::Old(&OldMachineTerm::constant(0)),
                ),
                value: true,
            },
            PointerFormationGuard {
                condition: formation_comparison(
                    MachineIntegerType::Int64,
                    CompareRelation::LessEqual,
                    value
                        .operand_view()
                        .retain(MachineIntegerType::Int32)
                        .checking_cast_operand(MachineIntegerType::Int64)
                        .operand_view(),
                    MachineOperandView::Shared(&limit),
                ),
                value: true,
            },
        ]);
    }
    let mut guards = Vec::new();
    let offset = exact_pointer_offset_i64_with_guards(offset, &mut guards)?;
    guards.extend([
        PointerFormationGuard {
            condition: formation_comparison(
                MachineIntegerType::Int64,
                CompareRelation::GreaterEqual,
                offset.operand_view(),
                MachineOperandView::Old(&OldMachineTerm::int64_constant(0)),
            ),
            value: true,
        },
        PointerFormationGuard {
            condition: formation_comparison(
                MachineIntegerType::Int64,
                CompareRelation::LessEqual,
                offset.operand_view(),
                MachineOperandView::Shared(&size.wide_byte_operand(MachineIntegerType::Int64)),
            ),
            value: true,
        },
    ]);
    Some(guards)
}

/// The formation bound of a byte pointer into a struct array, stated over its
/// element index.
///
/// `items + i * stride + field` stays inside a block of `count * stride`
/// bytes exactly when `0 <= i` and either `i <= count` (the field is at the
/// start of its element, so one past the last element is a valid address) or
/// `i < count` (any other field inside the element). This is the scalar
/// element bound with the struct size as the element width; the byte
/// spelling `0 <= i * stride + field <= bytes` says the same thing in terms
/// a linear order check cannot read.
fn strided_block_bounds(
    offset: &AddressOffset,
    block_size: MachineOperandView<'_>,
) -> Option<Vec<PointerFormationGuard>> {
    let (index, stride, field) = match offset.view() {
        OffsetView::Int32Scaled { index, byte_width } => (index, byte_width, 0),
        OffsetView::Add(left, right) => match (left.view(), right.view()) {
            (OffsetView::Int32Scaled { index, byte_width }, OffsetView::Constant(field))
            | (OffsetView::Constant(field), OffsetView::Int32Scaled { index, byte_width }) => {
                (index, byte_width, field)
            }
            _ => return None,
        },
        _ => return None,
    };
    if stride < 2 || !(0..stride).contains(&field) {
        return None;
    }
    let count = element_count_from_byte_operand(block_size, u32::try_from(stride).ok()?)?;
    let upper = if field == 0 {
        crate::kernel::assumptions::index_comparison(
            CompareRelation::LessEqual,
            index.operand_view(),
            MachineOperandView::Shared(&count),
        )
    } else {
        crate::kernel::assumptions::index_comparison(
            CompareRelation::LessThan,
            index.operand_view(),
            MachineOperandView::Shared(&count),
        )
    };
    Some(vec![
        PointerFormationGuard {
            condition: crate::kernel::assumptions::index_comparison(
                CompareRelation::GreaterEqual,
                index.operand_view(),
                MachineOperandView::Old(&OldMachineTerm::constant(0)),
            ),
            value: true,
        },
        PointerFormationGuard {
            condition: upper,
            value: true,
        },
    ])
}

/// How a formed pointer relates to the memory ranges the state holds in its
/// block: the `owns` and `views` ranges of the current resources and of
/// every admitted composition, and the `viewable` spans the facts hold for
/// its object. A range contains the pointer when `start <= index <= end` in
/// the range's own element coordinates, so the one-past end counts.
///
/// This is intentionally a small, structural query. Every lookup is keyed:
/// the ranges by the pointer's block, the spans by its object identity,
/// and the pointer is resolved against each range's base by exact offset
/// arithmetic, never by searching the resource algebra. `ExternalArgument`
/// is the one block every pointer parameter shares, so a formation there
/// costs one resolution per range the contract holds.
///
/// Only a range based in the pointer's own object judges it. Two parameters
/// `p` and `q` share a block, and the index of `q + i` relative to `p`
/// resolves to the residue `(q + i) - p`, which an alias `p == q` published
/// as an offset equality never decides; a range of `p` therefore neither
/// refutes nor bounds `q + i`, and can only confirm it when both bounds are
/// decided anyway. The store through `q` is still checked against `p`'s
/// range by the resource algebra, which reads the alias.
enum HeldRangeMembership {
    /// Some held range contains the pointer, its one-past end included.
    Inside,
    /// No range is decided to contain the pointer and one range is left
    /// undecided: the guards that place the pointer inside it.
    Undecided(Vec<PointerFormationGuard>),
    /// Every range the pointer resolves in is decided not to contain it.
    Outside,
    /// No held range resolves the pointer, or several are left undecided
    /// and none of them is based at the displaced operand.
    Unknown,
}

#[derive(Default)]
struct HeldRangeSurvey {
    refuted: bool,
    /// The undecided resource ranges: whether the displaced operand is the
    /// range's base, and the guards that place the result inside it.
    undecided: Vec<(bool, Vec<PointerFormationGuard>)>,
    /// A `viewable` span is undecided. Its byte-scaled bounds are not the
    /// element shape the formation guard rules read, so it is never a guard
    /// source, and it keeps a resource range from standing in for it alone.
    undecided_span: bool,
}

impl HeldRangeSurvey {
    /// Records how `start <= index <= end` decides, and whether it holds.
    /// A range that does not `judge` the pointer can only confirm it: its
    /// refutation and its open bounds are not recorded.
    fn consider(
        &mut self,
        assumptions: &PureFactContext,
        facts: &(impl ExecutionFactSource + ?Sized),
        start: MachineOperandView<'_>,
        index: MachineOperandView<'_>,
        end: MachineOperandView<'_>,
        judge: bool,
        from_operand: bool,
        guard_source: bool,
        wide: bool,
    ) -> bool {
        // A wide range orders its unsigned 64-bit bounds and index.
        let format = if wide {
            MachineIntegerType::UInt64
        } else {
            MachineIntegerType::Int32
        };
        let order = |left, right| {
            crate::kernel::machine_integer::comparison::condition_for_operand_views(
                format,
                CompareRelation::LessEqual,
                [left, right],
            )
        };
        let lower = order(start, index);
        let upper = order(index, end);
        match (
            decide_stored_with_facts(assumptions, facts, &lower),
            decide_stored_with_facts(assumptions, facts, &upper),
        ) {
            (Some(true), Some(true)) => true,
            _ if !judge => false,
            (Some(false), _) | (_, Some(false)) => {
                self.refuted = true;
                false
            }
            _ => {
                if guard_source {
                    self.undecided.push((
                        from_operand,
                        vec![
                            PointerFormationGuard {
                                condition: lower,
                                value: true,
                            },
                            PointerFormationGuard {
                                condition: upper,
                                value: true,
                            },
                        ],
                    ));
                } else {
                    self.undecided_span = true;
                }
                false
            }
        }
    }

    fn membership(self) -> HeldRangeMembership {
        let Self {
            refuted,
            mut undecided,
            undecided_span,
        } = self;
        if undecided_span {
            return HeldRangeMembership::Unknown;
        }
        match undecided.len() {
            0 if refuted => HeldRangeMembership::Outside,
            0 => HeldRangeMembership::Unknown,
            1 => {
                HeldRangeMembership::Undecided(undecided.pop().expect("one undecided held range").1)
            }
            _ => {
                // Several ranges could hold the result. The one the displaced
                // operand is the base of is the range the arithmetic is
                // relative to; with no such range, or two, the disjunction
                // has no single guard and the formation owes nothing here.
                let mut from_operand = undecided
                    .into_iter()
                    .filter(|(from_operand, _)| *from_operand);
                match (from_operand.next(), from_operand.next()) {
                    (Some((_, guards)), None) => HeldRangeMembership::Undecided(guards),
                    _ => HeldRangeMembership::Unknown,
                }
            }
        }
    }
}

#[cfg(test)]
thread_local! {
    /// The compositions `held_range_membership` surveyed.
    static HELD_RANGE_COMPOSITIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn held_range_membership(
    state: &ExecutionState,
    assumptions: &PureFactContext,
    facts: &(impl ExecutionFactSource + ?Sized),
    operand: &Address,
    pointer: &Address,
    byte_width: u32,
) -> HeldRangeMembership {
    let mut survey = HeldRangeSurvey::default();
    let object = pointer.object_base();
    // The stated compositions with owned memory in the pointer's block
    // (`CompositionMemberIndex`), not every composition the path stated.
    for resources in std::iter::once(state.resources()).chain(
        assumptions
            .composition_members
            .listed_under([], [&pointer.base]),
    ) {
        #[cfg(test)]
        HELD_RANGE_COMPOSITIONS.with(|visits| visits.set(visits.get() + 1));
        for fact in resources.memory_facts_in_block(&pointer.base) {
            let Some(range) = fact.memory_range() else {
                continue;
            };
            if range.element_width() != byte_width {
                continue;
            }
            if let Some((start, end)) = range.wide_bounds() {
                let Some(index) =
                    pointer.shared_wide_element_index_from_base(range.base(), byte_width)
                else {
                    continue;
                };
                if survey.consider(
                    assumptions,
                    facts,
                    MachineOperandView::Old(start),
                    index.operand_view(),
                    MachineOperandView::Old(end),
                    range.base().object_base() == object,
                    range.base() == operand,
                    true,
                    true,
                ) {
                    return HeldRangeMembership::Inside;
                }
                continue;
            }
            // A 64-bit index keeps its own form in the pointer. Against a
            // range of 32-bit indices it is read as one where it is proved
            // to fit.
            let Some(index) =
                pointer_index_from_base(pointer, range.base(), byte_width).or_else(|| {
                    crate::kernel::reasoning::shared_element_index_from_offset_with_facts(
                        &pointer.offset_from_base(range.base())?,
                        byte_width,
                        assumptions,
                    )
                })
            else {
                continue;
            };
            if survey.consider(
                assumptions,
                facts,
                range.start_operand(),
                index.operand_view(),
                range.end_operand(),
                range.base().object_base() == object,
                range.base() == operand,
                true,
                false,
            ) {
                return HeldRangeMembership::Inside;
            }
        }
    }
    for proposition in assumptions.memory_loadable_candidates_for_object(pointer) {
        let Proposition::MemoryLoadable {
            memory,
            base,
            bytes,
            wide: false,
            ..
        } = proposition
        else {
            continue;
        };
        if !crate::kernel::reasoning::memory_range_still_available(
            memory,
            state.memory(),
            base,
            assumptions,
        ) {
            continue;
        }
        let Some(offset) = shared_pointer_byte_offset_from_base(pointer, base) else {
            continue;
        };
        if survey.consider(
            assumptions,
            facts,
            MachineOperandView::Old(&OldMachineTerm::constant(0)),
            offset.operand_view(),
            bytes.operand_view(),
            true,
            false,
            false,
            false,
        ) {
            return HeldRangeMembership::Inside;
        }
    }
    survey.membership()
}

fn pointer_index_from_base(
    pointer: &Address,
    base: &Address,
    byte_width: u32,
) -> Option<SharedMachineIntegerTerm> {
    match byte_width {
        0 => None,
        1 => shared_pointer_byte_offset_from_base(pointer, base),
        width => pointer.shared_element_index_from_base_with_width(base, width),
    }
}

/// Splits the paths on the formation guards. The formed value keeps the
/// operand's type, volatility and subobject bounds. It drops the operand's
/// `const` pointee qualifier, as formation always has; the write-through-const
/// check reads the lvalue's static type.
fn apply_pointer_formation_guards(
    pointer: Pointer,
    guards: Vec<PointerFormationGuard>,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    let mut normal = vec![ExpressionPath {
        outcome: ExpressionOutcome::Value(ProgramValue::Pointer(pointer)),
        facts,
        obligations,
    }];
    let mut paths = Vec::new();

    for guard in guards {
        let mut next = Vec::new();
        for path in normal {
            match decide_stored_with_facts(assumptions, &path.facts, &guard.condition) {
                Some(known) if known == guard.value => next.push(path),
                Some(_) => paths.push(ExpressionPath {
                    outcome: ExpressionOutcome::UndefinedBehavior(
                        UndefinedBehavior::PointerArithmetic,
                    ),
                    facts: path.facts,
                    obligations: path.obligations,
                }),
                None => {
                    let mut valid_facts = path.facts.clone();
                    add_arithmetic_branch_fact(
                        &mut valid_facts,
                        assumptions,
                        guard.condition.clone(),
                        guard.value,
                    )
                    .expect("pointer formation guard should be consistent");
                    next.push(ExpressionPath {
                        outcome: path.outcome.clone(),
                        facts: valid_facts,
                        obligations: path.obligations.clone(),
                    });

                    let invalid_value = !guard.value;
                    let mut invalid_facts = path.facts;
                    add_arithmetic_branch_fact(
                        &mut invalid_facts,
                        assumptions,
                        guard.condition.clone(),
                        invalid_value,
                    )
                    .expect("pointer formation guard should be consistent");
                    paths.push(ExpressionPath {
                        outcome: ExpressionOutcome::UndefinedBehavior(
                            UndefinedBehavior::PointerArithmetic,
                        ),
                        facts: invalid_facts,
                        obligations: path.obligations,
                    });
                }
            }
        }
        normal = next;
    }

    paths.extend(normal);
    paths
}

/// The refused paths `guards` owe on a path with `facts`, without assuming
/// the guards on that path: one path per guard the facts leave open,
/// carrying the guard's negation under `refusal`. A guard the facts decide
/// as required owes nothing. `None` when the facts decide a guard against
/// its required value, so the path itself is refused.
///
/// This differs from a formation guard of a block with a recorded size,
/// which the normal path assumes: the normal path here keeps exactly the
/// facts it had, so a proof that verified before the guard existed sees the
/// same facts, and only the refused path is new.
fn owed_guard_paths(
    guards: Vec<PointerFormationGuard>,
    facts: &(impl ExecutionFactSource + ?Sized),
    obligations: &[ProofObligation],
    assumptions: &PureFactContext,
    refusal: &UndefinedBehavior,
) -> Option<Vec<ExpressionPath>> {
    let mut refused = Vec::new();
    for guard in guards {
        match decide_stored_with_facts(assumptions, facts, &guard.condition) {
            Some(known) if known == guard.value => {}
            Some(_) => return None,
            None => {
                let mut refused_facts = facts.persistent_facts();
                add_arithmetic_branch_fact(
                    &mut refused_facts,
                    assumptions,
                    guard.condition,
                    !guard.value,
                )
                .expect("an undecided guard's negation should be consistent");
                refused.push(ExpressionPath {
                    outcome: ExpressionOutcome::UndefinedBehavior(refusal.clone()),
                    facts: refused_facts,
                    obligations: obligations.to_vec(),
                });
            }
        }
    }
    Some(refused)
}

/// Keep checked C addition values shallow when adjoining constant offsets.
/// This runs only after the operation's original overflow guard is checked;
/// it does not reassociate the C expression or discard intermediate guards.
/// Keep the combined offset signed-representable for interval reconstruction.
fn program_int32_add_value(left: OldMachineTerm, right: OldMachineTerm) -> OldMachineTerm {
    if let (
        binary_term!(Int32, Add, base, trailing),
        Some((
            crate::kernel::MachineIntegerType::Int32 | crate::kernel::MachineIntegerType::UInt32,
            right,
        )),
    ) = (&left, &right.written_literal_bits())
        && let Some((
            crate::kernel::MachineIntegerType::Int32 | crate::kernel::MachineIntegerType::UInt32,
            trailing,
        )) = &trailing.as_ref().written_literal_bits()
        && let Some(offset) =
            (constant_u32(*trailing) as i32).checked_add(constant_u32(*right) as i32)
    {
        return OldMachineTerm::add(
            base.as_ref().clone(),
            OldMachineTerm::constant(offset as u32),
        );
    }
    OldMachineTerm::add(left, right)
}

pub(in crate::kernel) fn apply_program_int32_add(
    left: OldMachineTerm,
    right: OldMachineTerm,
    facts: ExecutionFacts,
    mut obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    if let Some(requirement) = retained_signed_arithmetic_requirement(
        MachineIntegerType::Int32,
        MachineBinaryOp::Add,
        [
            MachineOperandView::Old(&left),
            MachineOperandView::Old(&right),
        ],
        assumptions,
    ) {
        obligations.push(requirement);
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(int32(program_int32_add_value(left, right))),
            facts,
            obligations,
        }];
    }
    let overflow = StoredConditionTerm::signed_add_overflows(
        assumptions.simplify_bitvector_under_assumptions(&left),
        assumptions.simplify_bitvector_under_assumptions(&right),
    );
    let decision = crate::instrumentation::measure_operation(
        "kernel",
        "independent kernel execution",
        "int32 add overflow decision",
        || decide_stored_with_facts(assumptions, &facts, &overflow),
    );
    match decision {
        Some(true) => vec![ExpressionPath {
            outcome: ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::SignedOverflow),
            facts,
            obligations,
        }],
        Some(false) => vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(int32(program_int32_add_value(left, right))),
            facts,
            obligations,
        }],
        None => {
            if let Some(requirement) =
                conditional_signed_overflow_requirement(overflow.producer_view())
            {
                let mut obligations = obligations;
                obligations.push(requirement);
                return vec![ExpressionPath {
                    outcome: ExpressionOutcome::Value(int32(program_int32_add_value(left, right))),
                    facts,
                    obligations,
                }];
            }
            let mut normal_facts = facts.clone();
            add_arithmetic_branch_fact(&mut normal_facts, assumptions, overflow.clone(), false)
                .expect("unknown overflow fact should be consistent");

            let mut overflow_facts = facts;
            add_arithmetic_branch_fact(&mut overflow_facts, assumptions, overflow, true)
                .expect("unknown overflow fact should be consistent");

            vec![
                ExpressionPath {
                    outcome: ExpressionOutcome::Value(int32(program_int32_add_value(left, right))),
                    facts: normal_facts,
                    obligations: obligations.clone(),
                },
                ExpressionPath {
                    outcome: ExpressionOutcome::UndefinedBehavior(
                        UndefinedBehavior::SignedOverflow,
                    ),
                    facts: overflow_facts,
                    obligations,
                },
            ]
        }
    }
}

pub(in crate::kernel) fn apply_program_int32_subtract(
    left: OldMachineTerm,
    right: OldMachineTerm,
    facts: ExecutionFacts,
    mut obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    if let Some(requirement) = retained_signed_arithmetic_requirement(
        MachineIntegerType::Int32,
        MachineBinaryOp::Subtract,
        [
            MachineOperandView::Old(&left),
            MachineOperandView::Old(&right),
        ],
        assumptions,
    ) {
        obligations.push(requirement);
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(int32(OldMachineTerm::subtract(left, right))),
            facts,
            obligations,
        }];
    }
    let overflow = StoredConditionTerm::signed_subtract_overflows(left.clone(), right.clone());
    split_on_undefined_behavior(
        overflow,
        UndefinedBehavior::SignedOverflow,
        facts,
        obligations,
        assumptions,
        |facts, obligations| {
            vec![ExpressionPath {
                outcome: ExpressionOutcome::Value(int32(OldMachineTerm::subtract(left, right))),
                facts,
                obligations,
            }]
        },
    )
}

pub(in crate::kernel) fn apply_program_int32_multiply(
    left: OldMachineTerm,
    right: OldMachineTerm,
    facts: ExecutionFacts,
    mut obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    if let Some(requirement) = retained_signed_arithmetic_requirement(
        MachineIntegerType::Int32,
        MachineBinaryOp::Multiply,
        [
            MachineOperandView::Old(&left),
            MachineOperandView::Old(&right),
        ],
        assumptions,
    ) {
        obligations.push(requirement);
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(int32(OldMachineTerm::multiply(left, right))),
            facts,
            obligations,
        }];
    }
    let overflow = StoredConditionTerm::signed_multiply_overflows(
        normalize_exact_memory_loads_in_bitvector(&left, assumptions),
        normalize_exact_memory_loads_in_bitvector(&right, assumptions),
    );
    split_on_undefined_behavior(
        overflow,
        UndefinedBehavior::SignedOverflow,
        facts,
        obligations,
        assumptions,
        |facts, obligations| {
            vec![ExpressionPath {
                outcome: ExpressionOutcome::Value(int32(OldMachineTerm::multiply(left, right))),
                facts,
                obligations,
            }]
        },
    )
}

pub(in crate::kernel) fn apply_program_int32_divide(
    left: OldMachineTerm,
    right: OldMachineTerm,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    apply_program_int32_division_like(
        left,
        right,
        facts,
        obligations,
        assumptions,
        OldMachineTerm::divide,
    )
}

pub(in crate::kernel) fn apply_program_int32_remainder(
    left: OldMachineTerm,
    right: OldMachineTerm,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    apply_program_int32_division_like(
        left,
        right,
        facts,
        obligations,
        assumptions,
        OldMachineTerm::remainder,
    )
}

fn apply_program_int32_division_like(
    left: OldMachineTerm,
    right: OldMachineTerm,
    facts: ExecutionFacts,
    mut obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    result: fn(OldMachineTerm, OldMachineTerm) -> OldMachineTerm,
) -> Vec<ExpressionPath> {
    let format = MachineIntegerType::Int32;
    let zero = StoredConditionTerm::machine_compare(
        format,
        CompareRelation::Equal,
        right.clone(),
        OldMachineTerm::constant(0),
    );
    if let Some(requirement) = division_domains::retained_signed_requirement(
        format,
        [(&left).into(), (&right).into()],
        &zero,
        assumptions,
    ) {
        obligations.push(requirement);
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(int32(result(left, right))),
            facts,
            obligations,
        }];
    }
    let decision = division_domains::decide_zero((&right).into(), &zero, assumptions, &facts);
    division_domains::split_zero(
        decision,
        zero,
        facts,
        obligations,
        assumptions,
        |facts, obligations| {
            division_domains::apply_nonzero(left, right, facts, obligations, assumptions, result)
        },
    )
}

fn apply_retained_int64_binary(
    left: ProgramValue,
    right: ProgramValue,
    op: MachineBinaryOp,
    facts: ExecutionFacts,
    mut obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    let format = MachineIntegerType::Int64;
    let promote = |value: ProgramValue| {
        if let ProgramValue::Int64(word) = value.numeric_value() {
            return Some(ExecutionValue::from(ProgramValue::Int64(word.clone())));
        }
        let root = promote_program_path_root(&value, format)?;
        Some(ExecutionValue::from(ProgramValue::Int64(
            RetainedInt64::from_operator_result(root).ok()?,
        )))
    };
    let (Some(left), Some(right)) = (promote(left), promote(right)) else {
        return vec![program_type_mismatch_expression_path(facts, obligations)];
    };
    let Some(ExecutionValue::Shared(root)) =
        super::retained_expression::retained_binary(op, &left, &right)
    else {
        return vec![program_type_mismatch_expression_path(facts, obligations)];
    };
    let Ok(result) = RetainedInt64::from_operator_result(root) else {
        return vec![program_type_mismatch_expression_path(facts, obligations)];
    };
    let result = ProgramValue::Int64(result);
    let operands = [&left, &right].map(|value| value.machine().expect("promoted signed word").1);
    if matches!(
        op,
        MachineBinaryOp::Add | MachineBinaryOp::Subtract | MachineBinaryOp::Multiply
    ) && let Some(requirement) =
        retained_signed_arithmetic_requirement(format, op, operands, assumptions)
    {
        obligations.push(requirement);
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(result),
            facts,
            obligations,
        }];
    }
    let operation = match op {
        MachineBinaryOp::Add => OverflowOperation::Add,
        MachineBinaryOp::Subtract => OverflowOperation::Subtract,
        MachineBinaryOp::Multiply => OverflowOperation::Multiply,
        MachineBinaryOp::Divide | MachineBinaryOp::Remainder => {
            return division_domains::retained_paths(
                format,
                operands,
                result.into(),
                facts,
                obligations,
                assumptions,
            )
            .into_iter()
            .map(ExpressionPath::into_native)
            .collect();
        }
        MachineBinaryOp::BitwiseAnd | MachineBinaryOp::BitwiseOr | MachineBinaryOp::BitwiseXor => {
            return vec![ExpressionPath {
                outcome: ExpressionOutcome::Value(result),
                facts,
                obligations,
            }];
        }
        _ => unreachable!("wide arithmetic operation"),
    };
    let overflow = if let [Some(left), Some(right)] =
        operands.map(MachineOperandView::written_literal)
        && let Some(value) = left.overflows(format, operation, &right)
    {
        StoredConditionTerm::constant(value)
    } else {
        StoredConditionTerm::machine_overflows_views(format, operation, operands)
    };
    split_on_undefined_behavior(
        overflow,
        UndefinedBehavior::SignedOverflow,
        facts,
        obligations,
        assumptions,
        |facts, obligations| {
            vec![ExpressionPath {
                outcome: ExpressionOutcome::Value(result),
                facts,
                obligations,
            }]
        },
    )
}

/// Keep the unsigned divisor domain unless it is already among the path facts.
fn apply_program_uint32_division_like(
    left: OldMachineTerm,
    right: OldMachineTerm,
    facts: ExecutionFacts,
    mut obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    result: fn(OldMachineTerm, OldMachineTerm) -> OldMachineTerm,
) -> Vec<ExpressionPath> {
    #[cfg(test)]
    let _fast = crate::kernel::search::FastOperationScope::enter("unsigned division domain");
    let zero = OldMachineTerm::constant(0);
    let equals = |left, right| {
        StoredConditionTerm::machine_compare(
            MachineIntegerType::UInt32,
            CompareRelation::Equal,
            left,
            right,
        )
    };
    let zero_divisor = equals(right.clone(), zero.clone());
    division_domains::unsigned_requirement(
        &facts,
        zero_divisor,
        || equals(zero, right.clone()),
        &mut obligations,
        assumptions,
    );
    vec![ExpressionPath {
        outcome: ExpressionOutcome::Value(uint32(result(left, right))),
        facts,
        obligations,
    }]
}

fn promote_program_shift_count(value: ProgramValue) -> Option<(OldMachineTerm, bool, bool)> {
    match value.numeric_value().clone() {
        ProgramValue::PointerInteger(_) => unreachable!("numeric projection"),
        ProgramValue::Bool(value) => Some((
            OldMachineTerm::bool_word_as(MachineIntegerType::Int32, value.old_form()),
            false,
            false,
        )),
        ProgramValue::UInt32(value) => Some((value.export_written_word()?, true, false)),
        ProgramValue::Int32(value) => Some((value.export_written_word()?, false, false)),
        // C promotes a narrow count to `int32` first: its widening.
        narrow @ (ProgramValue::UInt8(_)
        | ProgramValue::Int8(_)
        | ProgramValue::Int16(_)
        | ProgramValue::UInt16(_)) => Some((
            promote_program_path_value(narrow, MachineIntegerType::Int32)?,
            false,
            false,
        )),
        // The retained 64-bit counts enter through the typed shift contract.
        ProgramValue::Int64(_) | ProgramValue::UInt64(_) => None,
        ProgramValue::Int128(_)
        | ProgramValue::UInt128(_)
        | ProgramValue::Void
        | ProgramValue::Pointer(_)
        | ProgramValue::Parameter(_)
        | ProgramValue::Float32(_)
        | ProgramValue::Float64(_) => None,
    }
}

/// The C-expression carrier used by Rust resource arguments preserves the
/// same word and mandatory count debts as logical Rust shift expressions.
fn apply_rust_shift(
    op: crate::kernel::MachineBinaryOp,
    left: ProgramValue,
    right: ProgramValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    let inherited_count = obligations.len();
    let Some(mut path) = apply_spec_rust_shift(op, &left, &right, &facts, &obligations) else {
        return vec![program_type_mismatch_expression_path(facts, obligations)];
    };
    if path.obligations.len() == inherited_count {
        return vec![path];
    }
    // Structural lowering always produces the same value and count debts.
    // The execution carrier consumes those already established by its input
    // context, just as other checked C-expression operators do. Pending
    // obligations are not hypotheses, and inherited debts remain untouched.
    let context = assumptions_with_path_context(assumptions, &facts, &[]);
    let count_requirements = path.obligations.split_off(inherited_count);
    path.obligations
        .extend(count_requirements.into_iter().filter(|obligation| {
            !crate::kernel::reasoning::path_facts::required_obligation_is_exactly_discharged(
                &context,
                obligation.proposition(),
            )
        }));
    vec![path]
}

pub(in crate::kernel) fn apply_rust_shift_left(
    left: ProgramValue,
    right: ProgramValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    apply_rust_shift(
        crate::kernel::MachineBinaryOp::ShiftLeft,
        left,
        right,
        facts,
        obligations,
        assumptions,
    )
}

pub(in crate::kernel) fn apply_rust_shift_right(
    left: ProgramValue,
    right: ProgramValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    apply_rust_shift(
        crate::kernel::MachineBinaryOp::ShiftRight,
        left,
        right,
        facts,
        obligations,
        assumptions,
    )
}

pub(in crate::kernel) fn apply_program_shift_left(
    left: ProgramValue,
    right: ProgramValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    if let ProgramValue::UInt64(word) = left.numeric_value() {
        return apply_retained_uint64_shift(
            word.clone(),
            right,
            MachineBinaryOp::ShiftLeft,
            facts,
            obligations,
            assumptions,
        );
    }
    if let ProgramValue::UInt64(count) = right.numeric_value() {
        return apply_program_shift_with_retained_count(
            MachineBinaryOp::ShiftLeft,
            &left,
            count,
            facts,
            obligations,
            assumptions,
        );
    }
    if retains_written_statement_domains(assumptions)
        || left.numeric_value().program_type() == ProgramType::Int64
        || right.numeric_value().program_type() == ProgramType::Int64
    {
        let Some(operands) = shift_operands_with_signed_word(&left, &right) else {
            return vec![program_type_mismatch_expression_path(facts, obligations)];
        };
        return apply_typed_program_shift(
            MachineBinaryOp::ShiftLeft,
            operands,
            facts,
            obligations,
            assumptions,
        );
    }
    let facts = facts;
    let Some((right, unsigned_count, right_is_64_bit)) = promote_program_shift_count(right) else {
        return vec![program_type_mismatch_expression_path(facts, obligations)];
    };
    // C promotes a narrow shifted operand to `int32` first: its widening,
    // or a `Bool`'s cast (rule C1).
    let left = match left.numeric_value().clone() {
        narrow @ (ProgramValue::Bool(_)
        | ProgramValue::Int8(_)
        | ProgramValue::Int16(_)
        | ProgramValue::UInt8(_)
        | ProgramValue::UInt16(_)) => {
            match promote_program_path_value(narrow, MachineIntegerType::Int32) {
                Some(word) => int32(word),
                None => return vec![program_type_mismatch_expression_path(facts, obligations)],
            }
        }
        left => left,
    };
    let Some((format, operand)) = left.written_integer_operand() else {
        return vec![program_type_mismatch_expression_path(facts, obligations)];
    };
    let Ok(left) = operand.try_written_predicate_operand() else {
        return vec![program_type_mismatch_expression_path(facts, obligations)];
    };
    let left = left.into_owned();
    match format {
        MachineIntegerType::UInt32 => apply_program_int32_with_valid_shift_count(
            left,
            right,
            facts,
            obligations,
            assumptions,
            unsigned_count,
            right_is_64_bit,
            |left, right, facts, obligations, _, _| {
                vec![ExpressionPath {
                    outcome: ExpressionOutcome::Value(uint32(OldMachineTerm::uint32_shift_left(
                        left, right,
                    ))),
                    facts,
                    obligations,
                }]
            },
        ),
        MachineIntegerType::Int32 => apply_program_int32_with_valid_shift_count(
            left,
            right,
            facts,
            obligations,
            assumptions,
            unsigned_count,
            right_is_64_bit,
            apply_program_int32_shift_left_valid_count,
        ),
        _ => vec![program_type_mismatch_expression_path(facts, obligations)],
    }
}

pub(in crate::kernel) fn apply_program_shift_right(
    left: ProgramValue,
    right: ProgramValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    if let ProgramValue::UInt64(word) = left.numeric_value() {
        return apply_retained_uint64_shift(
            word.clone(),
            right,
            MachineBinaryOp::ShiftRight,
            facts,
            obligations,
            assumptions,
        );
    }
    if let ProgramValue::UInt64(count) = right.numeric_value() {
        return apply_program_shift_with_retained_count(
            MachineBinaryOp::ShiftRight,
            &left,
            count,
            facts,
            obligations,
            assumptions,
        );
    }
    if retains_written_statement_domains(assumptions)
        || left.numeric_value().program_type() == ProgramType::Int64
        || right.numeric_value().program_type() == ProgramType::Int64
    {
        let Some(operands) = shift_operands_with_signed_word(&left, &right) else {
            return vec![program_type_mismatch_expression_path(facts, obligations)];
        };
        return apply_typed_program_shift(
            MachineBinaryOp::ShiftRight,
            operands,
            facts,
            obligations,
            assumptions,
        );
    }
    let facts = facts;
    let Some((right, unsigned_count, right_is_64_bit)) = promote_program_shift_count(right) else {
        return vec![program_type_mismatch_expression_path(facts, obligations)];
    };
    // C promotes a narrow shifted operand to `int32` first: its widening,
    // or a `Bool`'s cast (rule C1).
    let left = match left.numeric_value().clone() {
        narrow @ (ProgramValue::Bool(_)
        | ProgramValue::Int8(_)
        | ProgramValue::Int16(_)
        | ProgramValue::UInt8(_)
        | ProgramValue::UInt16(_)) => {
            match promote_program_path_value(narrow, MachineIntegerType::Int32) {
                Some(word) => int32(word),
                None => return vec![program_type_mismatch_expression_path(facts, obligations)],
            }
        }
        left => left,
    };
    let Some((format, operand)) = left.written_integer_operand() else {
        return vec![program_type_mismatch_expression_path(facts, obligations)];
    };
    let Ok(left) = operand.try_written_predicate_operand() else {
        return vec![program_type_mismatch_expression_path(facts, obligations)];
    };
    let left = left.into_owned();
    match format {
        MachineIntegerType::UInt32 => apply_program_int32_with_valid_shift_count(
            left,
            right,
            facts,
            obligations,
            assumptions,
            unsigned_count,
            right_is_64_bit,
            |left, right, facts, obligations, _, _| {
                vec![ExpressionPath {
                    outcome: ExpressionOutcome::Value(uint32(OldMachineTerm::logical_shift_right(
                        left, right,
                    ))),
                    facts,
                    obligations,
                }]
            },
        ),
        MachineIntegerType::Int32 => apply_program_int32_with_valid_shift_count(
            left,
            right,
            facts,
            obligations,
            assumptions,
            unsigned_count,
            right_is_64_bit,
            |left, right, facts, obligations, _, _| {
                vec![ExpressionPath {
                    outcome: ExpressionOutcome::Value(int32(
                        OldMachineTerm::arithmetic_shift_right(left, right),
                    )),
                    facts,
                    obligations,
                }]
            },
        ),
        _ => vec![program_type_mismatch_expression_path(facts, obligations)],
    }
}

fn shift_operands_with_signed_word(
    left: &ProgramValue,
    right: &ProgramValue,
) -> Option<crate::kernel::spec::ShiftOperands> {
    let values = [left, right].map(ProgramValue::numeric_value);
    let bool_words = values.map(|value| match value {
        ProgramValue::Bool(word) => Some(OldMachineTerm::bool_word_as(
            MachineIntegerType::Int32,
            word.old_form(),
        )),
        _ => None,
    });
    let view = |index: usize| {
        bool_words[index]
            .as_ref()
            .map(|word| (MachineIntegerType::Int32, MachineOperandView::Old(word)))
            .or_else(|| values[index].written_integer_operand())
    };
    let (left_format, left) = view(0)?;
    let (right_format, right) = view(1)?;
    crate::kernel::spec::ShiftOperands::new(left_format, left, right_format, right)
}

/// Both C evaluation and logical shifts check the full unsigned count before
/// selecting the low word for a 32-bit result. Callers choose explicitly
/// whether the language permits projection of a complete pointer integer.
fn shift_operands_with_retained_count(
    left: &ProgramValue,
    count: &RetainedUInt64,
) -> Option<crate::kernel::spec::ShiftOperands> {
    let width = scalar_width(left, left)?;
    let format = width.format();
    let count = count.clone().into_operator_root();
    if let ProgramValue::Int64(word) = left.numeric_value() {
        return Some(
            crate::kernel::spec::ShiftOperands::with_retained_uint64_count(
                format,
                MachineOperandView::Shared(word.operand_root()),
                count,
            ),
        );
    }
    let left = promote_program_path_root(left, format)?;
    Some(
        crate::kernel::spec::ShiftOperands::with_retained_uint64_count(
            format,
            MachineOperandView::Shared(&left),
            count,
        ),
    )
}

/// Admit the checked shift result at the shifted operand's written width.
fn written_mixed_shift_result(
    format: MachineIntegerType,
    result: KernelTerm,
) -> Option<ProgramValue> {
    if format == MachineIntegerType::Int64 {
        return RetainedInt64::from_operator_result(result)
            .ok()
            .map(ProgramValue::Int64);
    }
    ProgramValue::from_word32_root(&result).or_else(|| {
        let word = result
            .written_operator()
            .or_else(|| result.written_machine_atom())?;
        Some(match format {
            MachineIntegerType::Int32 => int32(word),
            MachineIntegerType::UInt32 => uint32(word),
            _ => unreachable!("mixed shift result carrier"),
        })
    })
}

fn apply_program_shift_with_retained_count(
    op: MachineBinaryOp,
    left: &ProgramValue,
    count: &RetainedUInt64,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    let Some(operands) = shift_operands_with_retained_count(left.numeric_value(), count) else {
        return vec![program_type_mismatch_expression_path(facts, obligations)];
    };
    apply_typed_program_shift(op, operands, facts, obligations, assumptions)
}

fn apply_typed_program_shift(
    op: MachineBinaryOp,
    operands: crate::kernel::spec::ShiftOperands,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    let format = operands.format;
    super::retained_expression::c_shift_paths(op, operands, facts, obligations, assumptions)
        .into_iter()
        .map(|path| ExpressionPath {
            outcome: match path.outcome {
                ExpressionOutcome::Value(root) => match written_mixed_shift_result(format, root) {
                    Some(value) => ExpressionOutcome::Value(value),
                    None => ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
                },
                ExpressionOutcome::RuntimeError(error) => ExpressionOutcome::RuntimeError(error),
                ExpressionOutcome::UndefinedBehavior(behavior) => {
                    ExpressionOutcome::UndefinedBehavior(behavior)
                }
            },
            facts: path.facts,
            obligations: path.obligations,
        })
        .collect()
}

#[test]
fn signed_and_narrow_shifts_keep_the_public_uint64_count_without_tree_export() {
    use crate::kernel::KernelTermExport;
    use MachineIntegerType as T;

    let _session = crate::kernel::VerificationSession::enter();
    let site = ExecutionState::new()
        .begin_function_entry_memory()
        .program_point();
    let kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
    let assumptions = PureFactContext::new();
    let facts = ExecutionFacts::default();
    let exports = KernelTermExport::machine_export_count();
    for id in [997_644, 997_646] {
        let cell = Address::symbolic(Variable(id));
        let read = symbolic_load_value(&site, &cell, ProgramType::UInt64).unwrap();
        let point = site
            .point_for_read(&cell, kind)
            .unwrap_or_else(|| site.clone().for_exact_read());
        for (left, result_format) in [
            (ProgramValue::int64_literal(-8), T::Int64),
            (
                ProgramValue::UInt8(crate::kernel::RetainedUInt8::from_written_word(
                    OldMachineTerm::narrow_constant(T::UInt8, 8),
                )),
                T::Int32,
            ),
        ] {
            let paths = apply_program_shift_right(
                left.clone(),
                read.clone(),
                facts.clone(),
                Vec::new(),
                &assumptions,
            );
            assert_eq!(paths.len(), 2);
            assert!(matches!(
                paths[1].outcome,
                ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::InvalidShift)
            ));
            let logical = apply_spec_machine_arithmetic(
                MachineBinaryOp::ShiftRight,
                SpecDivision::Total,
                &left,
                &read,
                &facts,
                &[],
            )
            .expect("a logical result with a retained count");
            assert_eq!(logical.obligations.len(), 1);
            for outcome in [&paths[0].outcome, &logical.outcome] {
                let ExpressionOutcome::Value(result) = outcome else {
                    panic!("expected a value path with the checked count");
                };
                assert_eq!(result.program_type(), result_format.program_type());
                let (_, word) = result.written_integer_operand().unwrap();
                let (_, MachineBinaryOp::ShiftRight, [_, count]) = word.binary().unwrap() else {
                    panic!("shift result must retain its count");
                };
                let MachineOperandView::Shared(root) = count else {
                    panic!("the result must borrow the selected producer");
                };
                let read = if result_format == T::Int32 {
                    assert_eq!(root.ty(), &KernelType::Program(ProgramType::UInt32));
                    let KernelTermNode::MachineCast {
                        encoding: MachineCastSpelling::UInt32From64,
                        operand,
                        ..
                    } = root.node()
                    else {
                        panic!("expected a checked low word");
                    };
                    MachineOperandView::Shared(operand)
                } else {
                    assert_eq!(root.ty(), &KernelType::Program(ProgramType::UInt64));
                    count
                };
                let (written, address, written_kind) = read.written_read_point().unwrap();
                assert!(written.written_read_key() == point.written_read_key());
                assert_eq!((address, written_kind), (cell.clone(), kind));
                assert_eq!(read_access_width(written, &cell, kind), Some(8));
            }
        }
    }

    let big =
        RetainedUInt64::from_operator_result(KernelTerm::machine_word(T::UInt64, 1 << 32)).unwrap();
    // C makes an explicit numeric projection of a complete integer word.
    let big = ProgramValue::UInt64(big).complete_word(Address::symbolic(Variable(997_648)));
    let left = crate::kernel::test_terms::int32_literal_value(1);
    let outcome = apply_program_shift_left(
        left.clone(),
        big.clone(),
        facts.clone(),
        Vec::new(),
        &assumptions,
    )
    .pop()
    .unwrap()
    .outcome;
    assert!(matches!(
        outcome,
        ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::InvalidShift)
    ));
    assert!(
        apply_spec_machine_arithmetic(
            MachineBinaryOp::ShiftLeft,
            SpecDivision::Total,
            &left,
            &big,
            &facts,
            &[],
        )
        .is_none()
    );
    let one = RetainedUInt64::from_operator_result(KernelTerm::machine_word(T::UInt64, 1)).unwrap();
    let one = ProgramValue::UInt64(one);
    let mut left = ProgramValue::Int64(crate::kernel::RetainedInt64::from_test_word(
        OldMachineTerm::var(Variable(997_650)),
    ));
    for _ in 0..2 {
        let shifted = apply_spec_rust_shift(MachineBinaryOp::ShiftLeft, &left, &one, &facts, &[])
            .expect("Rust's unsigned intermediate stays within the shift");
        assert!(shifted.obligations.is_empty());
        let ExpressionOutcome::Value(result @ ProgramValue::Int64(_)) = shifted.outcome else {
            panic!("a Rust shift keeps its signed result carrier");
        };
        left = result;
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

fn retained_uint64_shift_count(
    value: ProgramValue,
    limit: u32,
) -> Option<(KernelTerm, Option<StoredConditionTerm>, StoredConditionTerm)> {
    if let ProgramValue::UInt64(word) = value.numeric_value() {
        let format = MachineIntegerType::UInt64;
        let count = word.clone().into_operator_root();
        let endpoint = KernelTerm::machine_word(format, limit.into());
        let too_large = StoredConditionTerm::machine_compare_views(
            format,
            CompareRelation::GreaterEqual,
            [&count, &endpoint].map(MachineOperandView::Shared),
        );
        return Some((count, None, too_large));
    }
    if let ProgramValue::Int64(word) = value.numeric_value() {
        let format = MachineIntegerType::Int64;
        let count = word.operand_root();
        let check = |relation, bound| {
            let bound = KernelTerm::machine_word(format, bound);
            StoredConditionTerm::machine_compare_views(
                format,
                relation,
                [count, &bound].map(MachineOperandView::Shared),
            )
        };
        let negative = check(CompareRelation::LessThan, 0);
        let too_large = check(CompareRelation::GreaterEqual, u128::from(limit));
        return Some((count.clone(), Some(negative), too_large));
    }
    let (word, unsigned, wide) = promote_program_shift_count(value)?;
    let check_format = match (unsigned, wide) {
        (true, true) => MachineIntegerType::UInt64,
        (true, false) => MachineIntegerType::UInt32,
        (false, true) => MachineIntegerType::Int64,
        (false, false) => MachineIntegerType::Int32,
    };
    // The count is widened for the shift operation. Check its bounds before
    // widening so the proof sees the range of the promoted count expression.
    let check = |relation, bound: u32| {
        let bound = match check_format {
            MachineIntegerType::Int64 => OldMachineTerm::int64_constant(i64::from(bound)),
            MachineIntegerType::UInt64 => OldMachineTerm::uint64_constant(u64::from(bound)),
            _ => OldMachineTerm::uint32_constant(bound),
        };
        let condition =
            StoredConditionTerm::machine_compare(check_format, relation, word.clone(), bound);
        // A fixed right shift of a promoted unsigned count can establish a
        // bound without a path assumption. Use the same rule as proof search
        // before creating an invalid execution path.
        let valid = Proposition::condition_is(condition.clone(), false);
        if crate::kernel::proof::arithmetic_special::promoted_right_shift_bound(&valid)
            == Some(true)
        {
            StoredConditionTerm::constant(false)
        } else {
            condition
        }
    };
    let negative = (!unsigned).then(|| check(CompareRelation::LessThan, 0));
    let too_large = check(CompareRelation::GreaterEqual, limit);
    let (format, count) = match (unsigned, wide) {
        (true, true) => (MachineIntegerType::UInt64, word),
        (true, false) => (
            MachineIntegerType::UInt64,
            OldMachineTerm::uint64_from_32(word),
        ),
        (false, true) => (MachineIntegerType::Int64, word),
        (false, false) => (
            MachineIntegerType::Int64,
            OldMachineTerm::int64_from_32(word),
        ),
    };
    Some((
        KernelTerm::owned_written_machine_operand(format, count),
        negative,
        too_large,
    ))
}

fn apply_retained_uint64_shift(
    left: RetainedUInt64,
    right: ProgramValue,
    operation: MachineBinaryOp,
    facts: ExecutionFacts,
    mut obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    let Some((count, negative, too_large)) = retained_uint64_shift_count(right, 64) else {
        return vec![program_type_mismatch_expression_path(facts, obligations)];
    };
    let finish = move |facts, obligations| {
        retained_uint64_operator_path(left.operator_binary(operation, count), facts, obligations)
    };
    if retains_written_statement_domains(assumptions) {
        let bounds = negative
            .into_iter()
            .chain([too_large])
            .map(|condition| Proposition::condition_is(condition, false));
        if let Some(domain) = Proposition::arithmetic_domain(bounds) {
            obligations.push(
                ProofObligation::verification_condition(domain)
                    .with_context("shift requires a valid count")
                    .with_statement_entry_required(true),
            );
        }
        return finish(facts, obligations);
    }
    let Some(negative) = negative else {
        return split_on_undefined_behavior(
            too_large,
            UndefinedBehavior::InvalidShift,
            facts,
            obligations,
            assumptions,
            finish,
        );
    };
    // Signed counts owe both bounds, in the same order as the native guard.
    split_on_undefined_behavior(
        negative,
        UndefinedBehavior::InvalidShift,
        facts,
        obligations,
        assumptions,
        |facts, obligations| {
            split_on_undefined_behavior(
                too_large,
                UndefinedBehavior::InvalidShift,
                facts,
                obligations,
                assumptions,
                finish,
            )
        },
    )
}

fn apply_program_int32_with_valid_shift_count(
    left: OldMachineTerm,
    right: OldMachineTerm,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    unsigned_count: bool,
    right_is_64_bit: bool,
    apply_valid_count: ValidShiftCountEvaluator,
) -> Vec<ExpressionPath> {
    if right_is_64_bit {
        return apply_program_int32_with_valid_wide_shift_count(
            left,
            right,
            facts,
            obligations,
            assumptions,
            unsigned_count,
            apply_valid_count,
        );
    }
    if unsigned_count {
        return apply_program_int32_with_nonnegative_shift_count(
            left,
            right,
            facts,
            obligations,
            assumptions,
            true,
            apply_valid_count,
        );
    }
    let negative_count =
        StoredConditionTerm::signed_less_than(right.clone(), OldMachineTerm::constant(0));
    match decide_stored_with_facts(assumptions, &facts, &negative_count) {
        Some(true) => {
            return vec![ExpressionPath {
                outcome: ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::InvalidShift),
                facts,
                obligations,
            }];
        }
        Some(false) => {
            return apply_program_int32_with_nonnegative_shift_count(
                left,
                right,
                facts,
                obligations,
                assumptions,
                false,
                apply_valid_count,
            );
        }
        None => {}
    }

    let mut normal_facts = facts.clone();
    add_condition_path_fact(
        &mut normal_facts,
        assumptions,
        negative_count.clone(),
        false,
    )
    .expect("unknown negative shift-count fact should be consistent");

    let mut invalid_facts = facts;
    add_condition_path_fact(&mut invalid_facts, assumptions, negative_count, true)
        .expect("unknown negative shift-count fact should be consistent");

    let mut paths = apply_program_int32_with_nonnegative_shift_count(
        left,
        right,
        normal_facts,
        obligations.clone(),
        assumptions,
        false,
        apply_valid_count,
    );
    paths.push(ExpressionPath {
        outcome: ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::InvalidShift),
        facts: invalid_facts,
        obligations,
    });
    paths
}

fn apply_program_int32_with_valid_wide_shift_count(
    left: OldMachineTerm,
    right: OldMachineTerm,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    unsigned_count: bool,
    apply_valid_count: ValidShiftCountEvaluator,
) -> Vec<ExpressionPath> {
    if unsigned_count {
        return apply_program_int32_with_nonnegative_wide_shift_count(
            left,
            right,
            facts,
            obligations,
            assumptions,
            true,
            apply_valid_count,
        );
    }

    let negative_count = crate::kernel::StoredConditionTerm::int64_signed_less_than(
        right.clone(),
        OldMachineTerm::int64_constant(0),
    );
    split_on_undefined_behavior(
        negative_count,
        UndefinedBehavior::InvalidShift,
        facts,
        obligations,
        assumptions,
        |facts, obligations| {
            apply_program_int32_with_nonnegative_wide_shift_count(
                left,
                right,
                facts,
                obligations,
                assumptions,
                false,
                apply_valid_count,
            )
        },
    )
}

fn apply_program_int32_with_nonnegative_wide_shift_count(
    left: OldMachineTerm,
    right: OldMachineTerm,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    unsigned_count: bool,
    apply_valid_count: ValidShiftCountEvaluator,
) -> Vec<ExpressionPath> {
    let too_large_count = if unsigned_count {
        StoredConditionTerm::uint64_greater_equal(
            right.clone(),
            OldMachineTerm::uint64_constant(32),
        )
    } else {
        crate::kernel::StoredConditionTerm::int64_signed_greater_equal(
            right.clone(),
            OldMachineTerm::int64_constant(32),
        )
    };
    split_on_undefined_behavior(
        too_large_count,
        UndefinedBehavior::InvalidShift,
        facts,
        obligations,
        assumptions,
        |facts, obligations| {
            apply_valid_count(
                left,
                OldMachineTerm::uint32_from_64(right),
                facts,
                obligations,
                assumptions,
                unsigned_count,
            )
        },
    )
}

fn apply_program_int32_with_nonnegative_shift_count(
    left: OldMachineTerm,
    right: OldMachineTerm,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    unsigned_count: bool,
    apply_valid_count: ValidShiftCountEvaluator,
) -> Vec<ExpressionPath> {
    let too_large_count = if unsigned_count {
        StoredConditionTerm::unsigned_greater_equal(right.clone(), OldMachineTerm::constant(32))
    } else {
        StoredConditionTerm::signed_greater_equal(right.clone(), OldMachineTerm::constant(32))
    };
    split_on_undefined_behavior(
        too_large_count,
        UndefinedBehavior::InvalidShift,
        facts,
        obligations,
        assumptions,
        |facts, obligations| {
            apply_valid_count(left, right, facts, obligations, assumptions, unsigned_count)
        },
    )
}

fn apply_program_int32_shift_left_valid_count(
    left: OldMachineTerm,
    right: OldMachineTerm,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    unsigned_count: bool,
) -> Vec<ExpressionPath> {
    let negative_left =
        StoredConditionTerm::signed_less_than(left.clone(), OldMachineTerm::constant(0));
    match decide_stored_with_facts(assumptions, &facts, &negative_left) {
        Some(true) => {
            return vec![ExpressionPath {
                outcome: ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::InvalidShift),
                facts,
                obligations,
            }];
        }
        Some(false) => {
            return apply_program_int32_shift_left_nonnegative(
                left,
                right,
                facts,
                obligations,
                assumptions,
                unsigned_count,
            );
        }
        None => {}
    }

    let mut normal_facts = facts.clone();
    add_condition_path_fact(&mut normal_facts, assumptions, negative_left.clone(), false)
        .expect("unknown negative left-shift operand fact should be consistent");

    let mut invalid_facts = facts;
    add_condition_path_fact(&mut invalid_facts, assumptions, negative_left, true)
        .expect("unknown negative left-shift operand fact should be consistent");

    let mut paths = apply_program_int32_shift_left_nonnegative(
        left,
        right,
        normal_facts,
        obligations.clone(),
        assumptions,
        unsigned_count,
    );
    paths.push(ExpressionPath {
        outcome: ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::InvalidShift),
        facts: invalid_facts,
        obligations,
    });
    paths
}

fn apply_program_int32_shift_left_nonnegative(
    left: OldMachineTerm,
    right: OldMachineTerm,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    unsigned_count: bool,
) -> Vec<ExpressionPath> {
    let fits = if signed_shift_fits_from_bounds(
        MachineIntegerType::Int32,
        MachineOperandView::Old(&left),
        MachineOperandView::Old(&right),
        unsigned_count,
        assumptions,
        &facts,
    ) {
        StoredConditionTerm::constant(true)
    } else {
        StoredConditionTerm::signed_shift_result_fits(
            MachineIntegerType::Int32,
            left.clone(),
            right.clone(),
            unsigned_count,
        )
    };
    signed_shift_result_path(fits, facts, obligations, assumptions, || {
        int32(OldMachineTerm::shift_left(left, right))
    })
}

/// The shift path has already checked the count and the left operand's sign.
/// Use their own indexed upper bounds. After count validation, its low word
/// or the source of an exact widening is the same nonnegative count.
pub(super) fn signed_shift_fits_from_bounds(
    format: MachineIntegerType,
    left: MachineOperandView<'_>,
    count: MachineOperandView<'_>,
    unsigned_count: bool,
    assumptions: &PureFactContext,
    facts: &ExecutionFacts,
) -> bool {
    use MachineIntegerType::{Int32, Int64, UInt32, UInt64};
    let bits = format.format().bits();
    let upper = left
        .written_literal()
        .and_then(|word| word.constant_at(format))
        .and_then(|value| value.to_i128())
        .or_else(|| {
            let interval = if format == Int64 {
                assumptions.indexed_signed_wide_constant_interval_view(left)
            } else {
                assumptions.indexed_constant_interval_view(left, false)
            };
            interval.map(|(_, upper)| i128::from(upper))
        });
    let Some(upper) = upper else {
        return false;
    };
    if upper == 0 {
        return true;
    }
    if upper < 0 {
        return false;
    }
    let limit = bits - (upper as u128).ilog2() - 1;
    let count_format = match (format, unsigned_count) {
        (Int32, true) => UInt32,
        (Int64, true) => UInt64,
        _ => format,
    };
    let fits = |format, count| bounded_shift_count(format, count, limit, assumptions, facts);
    if fits(count_format, count) {
        return true;
    }
    let Some((_, source, destination, operand)) = count.cast() else {
        return false;
    };
    if destination.format().bits() != bits {
        return false;
    }
    match (source.format().bits(), bits) {
        (32, 64) => fits(source, operand),
        (64, 32) if unsigned_count => fits(UInt64, operand),
        (64, 32) => assumptions
            .indexed_signed_wide_constant_interval_view(operand)
            .is_some_and(|(lower, upper)| lower >= 0 && upper < i64::from(limit)),
        _ => false,
    }
}

fn bounded_shift_count(
    format: MachineIntegerType,
    count: MachineOperandView<'_>,
    limit: u32,
    assumptions: &PureFactContext,
    facts: &ExecutionFacts,
) -> bool {
    use MachineIntegerType::{Int32, Int64, UInt32, UInt64};
    crate::instrumentation::record_deterministic_work(1);
    // Validity has already excluded negative counts. A remainder's
    // magnitude is below the magnitude of its nonzero literal divisor.
    if let Some((operation_format, MachineBinaryOp::Remainder, [_, divisor])) = count.binary()
        && operation_format == format
        && let Some(divisor) = divisor
            .literal()
            .and_then(|term| format.constant_from_term(&term))
        && let Some(divisor) = divisor.to_i128()
        && (1..=u128::from(limit)).contains(&divisor.unsigned_abs())
    {
        return true;
    }
    let endpoint = crate::kernel::machine_integer::range::constant_word(format, &limit.into())
        .expect("shift count limit fits word");
    let condition = condition_for_operand_views(
        format,
        CompareRelation::LessThan,
        [count, MachineOperandView::Old(&endpoint)],
    );
    if indexed_condition_value(assumptions, facts, &condition) == Some(true) {
        return true;
    }
    if facts
        .indexed_guard_upper_bound(format, count)
        .is_some_and(|upper| upper < u64::from(limit))
    {
        return true;
    }
    let small = |upper| (0..i64::from(limit)).contains(&upper);
    match format {
        Int32 | UInt32 => {
            assumptions
                .indexed_constant_interval_view(count, format == UInt32)
                .is_some_and(|(_, upper)| small(upper))
                || i64::from(count.unsigned32_upper_bound()) < i64::from(limit)
        }
        Int64 => assumptions
            .indexed_signed_wide_constant_interval_view(count)
            .is_some_and(|(_, upper)| small(upper)),
        UInt64 => assumptions
            .indexed_unsigned_wide_upper_bound_view(count)
            .is_some_and(|upper| upper < u64::from(limit)),
        _ => false,
    }
}

/// Decide a fixed comparison from its exact context or path index, without
/// scanning additional path facts. Retain the written comparison otherwise.
fn indexed_condition_value(
    assumptions: &PureFactContext,
    facts: &ExecutionFacts,
    condition: &StoredConditionTerm,
) -> Option<bool> {
    if let Some(value) = condition.producer_view().constant() {
        return Some(value);
    }
    assumptions
        .known_stored_condition_value(condition)
        .or_else(|| {
            [true, false].into_iter().find(|truth| {
                facts.contains_indexed_proposition(&Proposition::condition_is(
                    condition.clone(),
                    *truth,
                ))
            })
        })
}

/// After validating the count and operand sign, retain an undecided
/// representability check as a requirement on the shift's value path.
pub(super) fn signed_shift_result_path<V>(
    fits: StoredConditionTerm,
    facts: ExecutionFacts,
    mut obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    result: impl FnOnce() -> V,
) -> Vec<ExpressionPath<V>> {
    let outcome = match decide_stored_with_facts(assumptions, &facts, &fits) {
        Some(false) => ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::SignedOverflow),
        decision => {
            if decision.is_none() {
                let mut obligation =
                    ProofObligation::verification_condition(Proposition::condition_is(fits, true))
                        .with_context("signed overflow from a left shift must be ruled out");
                obligation.signed_arithmetic_bound = true;
                obligations.push(obligation);
            }
            ExpressionOutcome::Value(result())
        }
    };
    vec![ExpressionPath {
        outcome,
        facts,
        obligations,
    }]
}

pub(in crate::kernel) fn evaluate_program_equal_paths(
    state: &ExecutionState,
    left: &ProgramExpression,
    right: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    evaluate_program_equality_paths(
        state,
        ComparisonOperator::Equal,
        left,
        right,
        assumptions,
        budget,
    )
}

pub(in crate::kernel) fn evaluate_program_not_equal_paths(
    state: &ExecutionState,
    left: &ProgramExpression,
    right: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    evaluate_program_equality_paths(
        state,
        ComparisonOperator::NotEqual,
        left,
        right,
        assumptions,
        budget,
    )
}

fn evaluate_program_equality_paths(
    state: &ExecutionState,
    operator: ComparisonOperator,
    left: &ProgramExpression,
    right: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    evaluate_program_value_binary_paths(
        state,
        left,
        right,
        assumptions,
        budget,
        |left, right, facts, obligations| {
            apply_program_equality(
                state,
                operator,
                left,
                right,
                facts,
                obligations,
                assumptions,
            )
        },
    )
}

/// `==` or `!=` (`operator` is one of the two) over two C values.
pub(super) fn apply_program_equality(
    state: &ExecutionState,
    operator: ComparisonOperator,
    left: ProgramValue,
    right: ProgramValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    if is_wide_pointer_value(&left) || is_wide_pointer_value(&right) {
        return vec![thin_pointer_required_path(
            "a pointer comparison",
            facts,
            obligations,
        )];
    }
    let negated = operator == ComparisonOperator::NotEqual;
    // Two values of one abstract type are equal exactly when the values of
    // that rigid type they are are; a value of an abstract type compares
    // with nothing else.
    match (&left, &right) {
        (ProgramValue::Parameter(left), ProgramValue::Parameter(right))
            if left.algebraic_type == right.algebraic_type =>
        {
            return condition_as_program_int32_paths_valued(
                StoredConditionTerm::algebraic_equal(left, right),
                facts,
                obligations,
                assumptions,
                negated,
            );
        }
        (ProgramValue::Parameter(_), _) | (_, ProgramValue::Parameter(_)) => {
            return vec![program_type_mismatch_expression_path(facts, obligations)];
        }
        _ => {}
    }
    if matches!(left, ProgramValue::Int128(_) | ProgramValue::UInt128(_))
        || matches!(right, ProgramValue::Int128(_) | ProgramValue::UInt128(_))
    {
        return apply_program_int128_comparison(
            operator,
            left,
            right,
            facts,
            obligations,
            assumptions,
        );
    }

    if let Some((left, right, target_type, obligations)) =
        coerce_program_float_operands(&left, &right, &obligations, assumptions)
    {
        return apply_program_float_comparison(
            left,
            right,
            target_type,
            operator,
            facts,
            obligations,
            assumptions,
        );
    }
    // Rule C1a: two `Bool`s' integer values are equal exactly when the
    // `Bool`s are, so `a == b` over `bool`s is their logical equality.
    if let (ProgramValue::Bool(left_word), ProgramValue::Bool(right_word)) =
        (left.numeric_value(), right.numeric_value())
        && left_word.cast_operand().is_some()
        && right_word.cast_operand().is_some()
    {
        let equality = KernelTerm::boolean_equal([left_word.truth(), right_word.truth()]);
        return stored_condition_as_program_int32_paths(
            StoredConditionTerm::from_root(equality).expect("Boolean equality"),
            facts,
            obligations,
            assumptions,
            negated,
        );
    }
    let (left, right) = promote_program_bool_scalar_operands(left, right);
    if let Some(width @ (ScalarWidth::Int64 | ScalarWidth::UInt64)) = scalar_width(&left, &right) {
        let facts = facts;
        let Some((left, right, _)) = apply_program_scalar_terms(left, right) else {
            return Vec::new();
        };
        let condition = if matches!(width, ScalarWidth::Int64) {
            StoredConditionTerm::int64_equal(left, right)
        } else {
            StoredConditionTerm::uint64_equal(left, right)
        };
        return condition_as_program_int32_paths_valued(
            condition,
            facts,
            obligations,
            assumptions,
            negated,
        );
    }
    match (left, right) {
        (ProgramValue::Pointer(left), ProgramValue::Pointer(right)) => {
            if !pointer_types_compatible(&left, &right) {
                vec![program_type_mismatch_expression_path(facts, obligations)]
            } else {
                let (left, right) = (left.into_pointer(), right.into_pointer());
                let mut facts = facts;
                if let Some((holders, separation)) =
                    compared_pointer_holders_composition(state, &left, &right, assumptions)
                {
                    facts.push(ExecutionPureFact::new(Proposition::ResourceComposition(
                        holders,
                    )));
                    // This is the separation projection of the selected owned
                    // pair, constructed with its composition. Publish it once
                    // for the shared address-class lookup, not for all owners.
                    facts.push(ExecutionPureFact::new(separation));
                }
                let (compared_left, compared_right) = (left.clone(), right.clone());
                apply_pointer_adjacency_guard(
                    state,
                    &compared_left,
                    &compared_right,
                    facts,
                    obligations,
                    assumptions,
                    move |facts, obligations| {
                        condition_as_program_int32_paths_valued(
                            program_pointer_comparison_condition(left, right),
                            facts,
                            obligations,
                            assumptions,
                            negated,
                        )
                    },
                )
            }
        }
        (ProgramValue::Pointer(pointer), ProgramValue::Int32(bits))
        | (ProgramValue::Int32(bits), ProgramValue::Pointer(pointer))
            if MachineOperandView::Shared(bits.operand_root()).written_word32() == Some(0) =>
        {
            condition_as_program_int32_paths_valued(
                pointer_is_null_condition(pointer.into_pointer()),
                facts,
                obligations,
                assumptions,
                negated,
            )
        }
        (
            left @ (crate::kernel::integer32_c_value!(_)),
            right @ (crate::kernel::integer32_c_value!(_)),
        ) if scalar_width(&left, &right) == Some(ScalarWidth::UInt32) => {
            let facts = facts;
            let Some(left) = promote_program_path_value(left, MachineIntegerType::UInt32) else {
                return Vec::new();
            };
            let Some(right) = promote_program_path_value(right, MachineIntegerType::UInt32) else {
                return Vec::new();
            };
            condition_as_program_int32_paths_valued(
                StoredConditionTerm::uint32_equal(left, right),
                facts,
                obligations,
                assumptions,
                negated,
            )
        }
        (
            left @ (crate::kernel::int_promoted_c_value!(_)),
            right @ (crate::kernel::int_promoted_c_value!(_)),
        ) => {
            let facts = facts;
            let Some(left) = promote_program_path_value(left, MachineIntegerType::Int32) else {
                return Vec::new();
            };
            let Some(right) = promote_program_path_value(right, MachineIntegerType::Int32) else {
                return Vec::new();
            };
            condition_as_program_int32_paths_valued(
                StoredConditionTerm::int32_equal(left, right),
                facts,
                obligations,
                assumptions,
                negated,
            )
        }
        _ => vec![program_type_mismatch_expression_path(facts, obligations)],
    }
}

pub(in crate::kernel) fn evaluate_program_not_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    let mut paths = Vec::new();
    for path in evaluate_retained_condition_paths(state, expression, assumptions, budget)? {
        match path.outcome {
            // A Rust `Bool` value (decision D5): `not c`, with no split.
            ExpressionOutcome::Value(value)
                if super::ConditionValueScope::is_active()
                    && let Some(condition) = retained_program_nonzero_test(&value) =>
            {
                paths.push(ExpressionPath {
                    outcome: ExpressionOutcome::Value(int32(OldMachineTerm::bool_cast_stored(
                        MachineIntegerType::Int32,
                        condition.negated(),
                    ))),
                    facts: path.facts,
                    obligations: path.obligations,
                });
            }
            ExpressionOutcome::Value(value) => {
                paths.extend(
                    retained_program_truthiness_paths(
                        value,
                        path.facts,
                        path.obligations,
                        assumptions,
                    )
                    .into_iter()
                    .map(|truthiness| ExpressionPath {
                        outcome: ExpressionOutcome::Value(int32(if truthiness.is_true {
                            0
                        } else {
                            1
                        })),
                        facts: truthiness.facts,
                        obligations: truthiness.obligations,
                    }),
                );
            }
            ExpressionOutcome::UndefinedBehavior(undefined_behavior) => {
                paths.push(ExpressionPath {
                    outcome: ExpressionOutcome::UndefinedBehavior(undefined_behavior),
                    facts: path.facts,
                    obligations: path.obligations,
                })
            }
            ExpressionOutcome::RuntimeError(error) => paths.push(ExpressionPath {
                outcome: ExpressionOutcome::RuntimeError(error),
                facts: path.facts,
                obligations: path.obligations,
            }),
        }
    }

    budget.check_path_width(paths.len())?;
    Ok(paths)
}

/// A Rust connective's `Bool` value (decision D5): `left and right` or
/// `left or right` as the `Bool` conditional over its operands' conditions,
/// with no path split. Only operands that are a local or a value are read
/// so: evaluating one has no effect and no undefined behavior, so reading
/// `right` where C would not is the same. `None` for any other operand,
/// which keeps C's short-circuit evaluation.
fn connective_bool_value_paths(
    state: &ExecutionState,
    left: &ProgramExpression,
    right: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
    combine: impl Fn(KernelTerm, KernelTerm) -> KernelTerm,
) -> ExecutionResult<Option<Vec<ExpressionPath>>> {
    let simple = |operand: &ProgramExpression| {
        matches!(
            operand,
            ProgramExpression::Variable(_) | ProgramExpression::Value(_)
        )
    };
    if !simple(left) || !simple(right) {
        return Ok(None);
    }
    let left_paths = evaluate_expression_value_paths(state, left, assumptions, budget)?;
    let right_paths = evaluate_expression_value_paths(state, right, assumptions, budget)?;
    let ([left_path], [right_path]) = (left_paths.as_slice(), right_paths.as_slice()) else {
        return Ok(None);
    };
    let (ExpressionOutcome::Value(left_value), ExpressionOutcome::Value(right_value)) =
        (&left_path.outcome, &right_path.outcome)
    else {
        return Ok(None);
    };
    let (Some(left_condition), Some(right_condition)) = (
        retained_program_nonzero_test(left_value),
        retained_program_nonzero_test(right_value),
    ) else {
        return Ok(None);
    };
    let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations(
        &left_path.facts,
        &left_path.obligations,
        &right_path.facts,
        &right_path.obligations,
        assumptions,
    ) else {
        return Ok(None);
    };
    let mut import = KernelTermImport::for_exact_field_inputs();
    let combined = combine(
        import.stored_condition(&left_condition),
        import.stored_condition(&right_condition),
    );
    Ok(Some(vec![ExpressionPath {
        outcome: ExpressionOutcome::Value(int32(OldMachineTerm::bool_cast_stored(
            MachineIntegerType::Int32,
            crate::kernel::StoredConditionTerm::from_root(combined).expect("Boolean connective"),
        ))),
        facts,
        obligations,
    }]))
}

pub(in crate::kernel) fn evaluate_program_logical_and_paths(
    state: &ExecutionState,
    left: &ProgramExpression,
    right: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    if super::ConditionValueScope::is_active()
        && let Some(paths) =
            connective_bool_value_paths(state, left, right, assumptions, budget, |left, right| {
                KernelTerm::boolean_if([left, right, KernelTerm::boolean_literal(false)])
            })?
    {
        return Ok(paths);
    }
    let mut paths = Vec::new();
    for left_path in evaluate_retained_condition_paths(state, left, assumptions, budget)? {
        match left_path.outcome {
            ExpressionOutcome::Value(left_value) => {
                for left_truthiness in retained_program_truthiness_paths(
                    left_value,
                    left_path.facts,
                    left_path.obligations,
                    assumptions,
                ) {
                    if !left_truthiness.is_true {
                        paths.push(ExpressionPath {
                            outcome: ExpressionOutcome::Value(int32(0)),
                            facts: left_truthiness.facts,
                            obligations: left_truthiness.obligations,
                        });
                        continue;
                    }

                    let right_assumptions = assumptions_with_path_context(
                        assumptions,
                        &left_truthiness.facts,
                        &left_truthiness.obligations,
                    );
                    for mut right_path in evaluate_conditional_operand(|| {
                        evaluate_retained_condition_paths(state, right, &right_assumptions, budget)
                    })? {
                        guard_conditional_arithmetic(
                            &left_truthiness.facts,
                            &mut right_path.obligations,
                        );
                        let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations(
                            &left_truthiness.facts,
                            &left_truthiness.obligations,
                            &right_path.facts,
                            &right_path.obligations,
                            assumptions,
                        ) else {
                            continue;
                        };

                        match right_path.outcome {
                            ExpressionOutcome::Value(value) => {
                                paths.extend(retained_truthiness_as_program_int32_paths(
                                    value,
                                    facts,
                                    obligations,
                                    assumptions,
                                ))
                            }
                            ExpressionOutcome::UndefinedBehavior(undefined_behavior) => {
                                paths.push(ExpressionPath {
                                    outcome: ExpressionOutcome::UndefinedBehavior(
                                        undefined_behavior,
                                    ),
                                    facts,
                                    obligations,
                                })
                            }
                            ExpressionOutcome::RuntimeError(error) => paths.push(ExpressionPath {
                                outcome: ExpressionOutcome::RuntimeError(error),
                                facts,
                                obligations,
                            }),
                        }
                    }
                }
            }
            ExpressionOutcome::UndefinedBehavior(undefined_behavior) => {
                paths.push(ExpressionPath {
                    outcome: ExpressionOutcome::UndefinedBehavior(undefined_behavior),
                    facts: left_path.facts,
                    obligations: left_path.obligations,
                })
            }
            ExpressionOutcome::RuntimeError(error) => paths.push(ExpressionPath {
                outcome: ExpressionOutcome::RuntimeError(error),
                facts: left_path.facts,
                obligations: left_path.obligations,
            }),
        }
    }

    budget.check_path_width(paths.len())?;
    Ok(paths)
}

pub(in crate::kernel) fn evaluate_program_logical_or_paths(
    state: &ExecutionState,
    left: &ProgramExpression,
    right: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    if super::ConditionValueScope::is_active()
        && let Some(paths) =
            connective_bool_value_paths(state, left, right, assumptions, budget, |left, right| {
                KernelTerm::boolean_if([left, KernelTerm::boolean_literal(true), right])
            })?
    {
        return Ok(paths);
    }
    let mut paths = Vec::new();
    for left_path in evaluate_retained_condition_paths(state, left, assumptions, budget)? {
        match left_path.outcome {
            ExpressionOutcome::Value(left_value) => {
                for left_truthiness in retained_program_truthiness_paths(
                    left_value,
                    left_path.facts,
                    left_path.obligations,
                    assumptions,
                ) {
                    if left_truthiness.is_true {
                        paths.push(ExpressionPath {
                            outcome: ExpressionOutcome::Value(int32(1)),
                            facts: left_truthiness.facts,
                            obligations: left_truthiness.obligations,
                        });
                        continue;
                    }

                    let right_assumptions = assumptions_with_path_context(
                        assumptions,
                        &left_truthiness.facts,
                        &left_truthiness.obligations,
                    );
                    for mut right_path in evaluate_conditional_operand(|| {
                        evaluate_retained_condition_paths(state, right, &right_assumptions, budget)
                    })? {
                        guard_conditional_arithmetic(
                            &left_truthiness.facts,
                            &mut right_path.obligations,
                        );
                        let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations(
                            &left_truthiness.facts,
                            &left_truthiness.obligations,
                            &right_path.facts,
                            &right_path.obligations,
                            assumptions,
                        ) else {
                            continue;
                        };

                        match right_path.outcome {
                            ExpressionOutcome::Value(value) => {
                                paths.extend(retained_truthiness_as_program_int32_paths(
                                    value,
                                    facts,
                                    obligations,
                                    assumptions,
                                ))
                            }
                            ExpressionOutcome::UndefinedBehavior(undefined_behavior) => {
                                paths.push(ExpressionPath {
                                    outcome: ExpressionOutcome::UndefinedBehavior(
                                        undefined_behavior,
                                    ),
                                    facts,
                                    obligations,
                                })
                            }
                            ExpressionOutcome::RuntimeError(error) => paths.push(ExpressionPath {
                                outcome: ExpressionOutcome::RuntimeError(error),
                                facts,
                                obligations,
                            }),
                        }
                    }
                }
            }
            ExpressionOutcome::UndefinedBehavior(undefined_behavior) => {
                paths.push(ExpressionPath {
                    outcome: ExpressionOutcome::UndefinedBehavior(undefined_behavior),
                    facts: left_path.facts,
                    obligations: left_path.obligations,
                })
            }
            ExpressionOutcome::RuntimeError(error) => paths.push(ExpressionPath {
                outcome: ExpressionOutcome::RuntimeError(error),
                facts: left_path.facts,
                obligations: left_path.obligations,
            }),
        }
    }

    budget.check_path_width(paths.len())?;
    Ok(paths)
}

/// Refuses an equality comparison C11 6.5.9p6 leaves to the implementation's
/// object layout. Two pointers into distinct objects compare unequal, except
/// that one past the end of one object may equal the start of another: the
/// two are equal exactly when the objects are adjacent, which the kernel does
/// not model. The decision procedure answers a distinct-block
/// `AddressEqual` false from the blocks alone, so that configuration is
/// excluded here, before the condition is built: when the facts decide it
/// the comparison is refused, and when they leave it open a refused path
/// carrying the configuration is owed beside the comparison, whose own path
/// keeps the facts it had. A written proof keeps the placement condition
/// even when the facts decide it.
///
/// Only a pair whose blocks are proven distinct is examined; any other pair
/// is already an undecided condition. Null comparisons and same-block
/// comparisons are unaffected. A pointer at its object's start is never
/// taken for its one-past end, so two objects' starts stay decided; the
/// kernel's objects are nonempty.
fn apply_pointer_adjacency_guard(
    state: &ExecutionState,
    left: &Address,
    right: &Address,
    facts: ExecutionFacts,
    mut obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    apply: impl FnOnce(ExecutionFacts, Vec<ProofObligation>) -> Vec<ExpressionPath>,
) -> Vec<ExpressionPath> {
    if !left.addresses_proven_distinct(right) || left.is_in_null_block() || right.is_in_null_block()
    {
        return apply(facts, obligations);
    }
    let mut guards = Vec::new();
    let mut one_past_end = false;
    for (end, start) in [(left, right), (right, left)] {
        let Some(at_end) = pointer_at_block_end_condition(state, end) else {
            continue;
        };
        let Some(at_start) = pointer_at_object_start_condition(start) else {
            continue;
        };
        if retains_written_statement_domains(assumptions) {
            let requirement = match (
                PureFactContext::decide_intrinsic_operand(at_end.producer_view()),
                PureFactContext::decide_intrinsic_operand(at_start.producer_view()),
            ) {
                (Some(false), _) | (_, Some(false)) => continue,
                (_, Some(true)) => Proposition::condition_is(at_end, false),
                (Some(true), _) => Proposition::condition_is(at_start, false),
                (None, None) => Proposition::Or(
                    Box::new(Proposition::condition_is(at_end, false)),
                    Box::new(Proposition::condition_is(at_start, false)),
                ),
            };
            obligations.push(
                ProofObligation::verification_condition(requirement)
                    .with_context(
                        "pointer comparison requires a result independent of object placement",
                    )
                    .with_statement_entry_required(true),
            );
            continue;
        }
        match (
            decide_stored_with_facts(assumptions, &facts, &at_end),
            decide_stored_with_facts(assumptions, &facts, &at_start),
        ) {
            (Some(false), _) | (_, Some(false)) => continue,
            (Some(true), None) => guards.push(PointerFormationGuard {
                condition: at_start,
                value: false,
            }),
            _ => guards.push(PointerFormationGuard {
                condition: at_end,
                value: false,
            }),
        }
        one_past_end = true;
    }
    if !one_past_end {
        return apply(facts, obligations);
    }
    let refusal = UndefinedBehavior::OnePastEndComparison;
    let Some(mut paths) = owed_guard_paths(guards, &facts, &obligations, assumptions, &refusal)
    else {
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::UndefinedBehavior(refusal),
            facts,
            obligations,
        }];
    };
    paths.extend(apply(facts, obligations));
    paths
}

/// The pointer's displacement from its object's base: its offset for a block
/// based at offset zero, and the summands after the parameter's opaque base
/// for argument memory. `None` when the offset does not spell the base.
fn pointer_object_displacement(pointer: &Address) -> Option<AddressOffset> {
    pointer.offset_from_base(&pointer.object_base())
}

/// The condition under which `pointer` is one past the end of its block, or
/// `None` when it cannot be: a pointer at its object's start, or one at a
/// constant offset other than the block's constant size. A displacement the
/// terms do not resolve, and any nonzero displacement into a block whose
/// bounds the state does not record, may be the end.
fn pointer_at_block_end_condition(
    state: &ExecutionState,
    pointer: &Address,
) -> Option<StoredConditionTerm> {
    let Some(displacement) = pointer_object_displacement(pointer) else {
        return Some(StoredConditionTerm::constant(true));
    };
    if displacement.as_const() == Some(0) {
        return None;
    }
    // The end is compared as a 32-bit offset; a 64-bit bounds may be it.
    let Some(size) = state
        .memory()
        .block_allocation_size(&pointer.base)
        .and_then(AllocationSize::int32_byte_operand)
    else {
        return Some(StoredConditionTerm::constant(true));
    };
    match (displacement.as_const(), size.word32_constant()) {
        (Some(offset), Some(size)) => {
            (offset == i64::from(size)).then_some(StoredConditionTerm::constant(true))
        }
        _ => match byte_offset_from_pointer_offset(&displacement) {
            Some(offset) => Some(crate::kernel::assumptions::index_comparison(
                CompareRelation::Equal,
                MachineOperandView::Old(&offset),
                size,
            )),
            None => Some(StoredConditionTerm::constant(true)),
        },
    }
}

/// The condition under which `pointer` is the start of its object, or `None`
/// when a constant displacement says it is not.
fn pointer_at_object_start_condition(pointer: &Address) -> Option<StoredConditionTerm> {
    let Some(displacement) = pointer_object_displacement(pointer) else {
        return Some(StoredConditionTerm::constant(true));
    };
    match displacement.as_const() {
        Some(0) => Some(StoredConditionTerm::constant(true)),
        Some(_) => None,
        None => match byte_offset_from_pointer_offset(&displacement) {
            Some(offset) => Some(StoredConditionTerm::int32_equal(
                offset,
                OldMachineTerm::constant(0),
            )),
            None => Some(StoredConditionTerm::constant(true)),
        },
    }
}

pub(in crate::kernel) fn pointer_equality_condition(
    left: Address,
    right: Address,
) -> StoredConditionTerm {
    StoredConditionTerm::address_equal(&left, &right)
}

/// What a C `==` between two pointers establishes: their addresses are
/// equal. C compares addresses only, so `&pair.first + 1 == &pair.second`
/// holds although only the second may be read through. The comparison is
/// therefore an equality of the two `uint64` addresses, not the kernel's
/// pointer equality, and grants no permission from one pointer to the other
/// (`design/pointer-subobject-bounds.md`, Phase B). Equal pointers still
/// decide it true. A null operand is a null test, which C makes exact.
pub(in crate::kernel) fn program_pointer_comparison_condition(
    left: Address,
    right: Address,
) -> StoredConditionTerm {
    if left == Address::null() || right == Address::null() {
        return pointer_equality_condition(left, right);
    }
    StoredConditionTerm::numeric_pointer_address_equal(&left, &right)
}

pub(in crate::kernel) fn pointer_is_null_condition(pointer: Address) -> StoredConditionTerm {
    pointer_equality_condition(pointer, Address::null())
}

/// Whether the `bytes` bytes at `pointer` stay inside `bounds`; zero bytes
/// asks for a position, the one-past end included
/// (`design/pointer-subobject-bounds.md`). Each returned guard must hold.
/// `None` when the address has no byte offset from the bounds' start in
/// the address's own spelling; [`subobject_bounds_proven`] then decides it
/// through the fact context.
fn subobject_bounds_guards(
    pointer: &Address,
    bounds: &SubobjectBounds,
    bytes: u32,
) -> Option<Vec<PointerFormationGuard>> {
    let offset = shared_pointer_byte_offset_from_base(pointer, bounds.start())?;
    Some(vec![
        PointerFormationGuard {
            condition: crate::kernel::assumptions::index_comparison(
                CompareRelation::LessEqual,
                MachineOperandView::Old(&OldMachineTerm::constant(0)),
                offset.operand_view(),
            ),
            value: true,
        },
        PointerFormationGuard {
            condition: crate::kernel::assumptions::index_comparison(
                CompareRelation::LessEqual,
                crate::kernel::assumptions::index_binary(
                    MachineBinaryOp::Add,
                    offset.operand_view(),
                    MachineOperandView::Old(&OldMachineTerm::constant(bytes)),
                )
                .operand_view(),
                MachineOperandView::Old(bounds.width()),
            ),
            value: true,
        },
    ])
}

/// Whether the facts prove the `bytes` bytes at `pointer` inside `bounds`,
/// resolving the address against the bounds' start as a held range's
/// base is resolved.
fn subobject_bounds_proven(
    pointer: &Address,
    bounds: &SubobjectBounds,
    bytes: u32,
    facts: &ExecutionFacts,
    obligations: &[ProofObligation],
    assumptions: &PureFactContext,
) -> bool {
    if let Some(guards) = subobject_bounds_guards(pointer, bounds, bytes)
        && guards.iter().all(|guard| {
            decide_stored_with_facts(assumptions, facts, &guard.condition) == Some(guard.value)
        })
    {
        return true;
    }
    assumptions_with_path_context(assumptions, facts, obligations).pointer_access_in_range(
        pointer,
        bytes,
        bounds.start(),
        &OldMachineTerm::constant(0),
        bounds.width(),
        1,
    )
}

/// Refuses a read or write of `bytes` bytes at `pointer` outside the
/// subobject bounds of the pointer it was reached through. The caller reuses
/// its prepared access context for read-only domain lookup.
pub(in crate::kernel) fn subobject_access_refusal<'a>(
    pointer: &Address,
    source: impl Into<crate::kernel::assumptions::PointerDomainSource<'a>>,
    bytes: impl Into<crate::kernel::AccessExtent>,
    facts: &ExecutionFacts,
    obligations: &[ProofObligation],
    assumptions: &PureFactContext,
) -> Option<UndefinedBehavior> {
    let crate::kernel::assumptions::PointerDomain::Selected(bounds) =
        assumptions.pointer_domain(source)
    else {
        return None;
    };
    let bounds = &bounds;
    let extent = bytes.into();
    if symbolic_field_within_bounds(pointer, bounds.start(), bounds.width_operand(), extent) {
        return None;
    }
    // An access of a whole value of abstract size is in its bounds only by
    // the layout rule above.
    let crate::kernel::AccessExtent::Bytes(bytes) = extent else {
        return Some(subobject_access_refusal_of(pointer, bounds, 0));
    };
    if subobject_bounds_proven(pointer, bounds, bytes, facts, obligations, assumptions) {
        return None;
    }
    Some(subobject_access_refusal_of(pointer, bounds, bytes))
}

/// Whether an access reaching `extent` at `pointer` is a whole value of
/// abstract type its bounds are exactly, or is in one field of the
/// symbolic object `bounds` designate: at `start + offsetof(L, f)`, reaching
/// no further than `f`, in bounds of `sizeof(L)` bytes. Fields lie inside
/// their object by the layout's rule, decided by lookup.
fn symbolic_field_within_bounds(
    pointer: &Address,
    start: &Address,
    width: MachineOperandView<'_>,
    extent: crate::kernel::AccessExtent,
) -> bool {
    // A whole value of abstract type at the start of bounds of its size.
    if pointer == start
        && let crate::kernel::AccessExtent::Object(parameter) = extent
    {
        return parameter.matches_size_operand(width);
    }
    let Some((rest, layout, field)) =
        crate::kernel::SymbolicLayoutName::field_displacement(&pointer.offset)
    else {
        return false;
    };
    pointer.base == start.base
        && rest.map_or(start.offset.as_const() == Some(0), |rest| {
            *rest == start.offset
        })
        && crate::kernel::SymbolicLayoutName::of_operand(width) == Some((layout, None))
        && layout.within_field(field, extent)
}

/// The refusal of an access of `bytes` at `pointer` outside `bounds`.
fn subobject_access_refusal_of(
    pointer: &Address,
    bounds: &SubobjectBounds,
    bytes: u32,
) -> UndefinedBehavior {
    // Retain the selected access and its actual designated bounds. Construct
    // this diagnostic only after checking has refused the access.
    let required = Proposition::ResourceContains {
        parent: Box::new(Resource::Memory(MemoryRange::new_with_element_width(
            bounds.start().clone(),
            0u32.into(),
            bounds.width().clone(),
            1,
        ))),
        child: Box::new(Resource::Memory(MemoryRange::new_with_element_width(
            pointer.clone(),
            0u32.into(),
            bytes.into(),
            1,
        ))),
    };
    UndefinedBehavior::SubobjectAccess {
        required: Box::new(required),
    }
}

/// The strict-aliasing check of an access through `lvalue` at `pointer`
/// (`design/effective-types.md`). A block's declared class is authoritative;
/// otherwise the class the pointer carries from the declaration that formed
/// it is used. An access whose class, or whose object's class, is unknown is
/// not checked.
pub(in crate::kernel) fn effective_type_refusal(
    memory: &SymbolicMemory,
    pointer: &Address,
    lvalue: &LValue,
) -> Option<UndefinedBehavior> {
    effective_type_refusal_of(
        memory,
        pointer,
        lvalue.access_class(),
        lvalue.object_class(),
        AccessKind::Read,
    )
}

/// Whether an access reads or writes. A write to heap storage gives the cell
/// a new effective type (C11 6.5p6), so only a read is checked against the
/// type an earlier store gave it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::kernel) enum AccessKind {
    Read,
    Write,
}

/// [`effective_type_refusal`] given the lvalue's two classes.
pub(in crate::kernel) fn effective_type_refusal_of(
    memory: &SymbolicMemory,
    pointer: &Address,
    access: Option<crate::kernel::effective_type::CAccessClass>,
    object_class: Option<crate::kernel::effective_type::CAccessClass>,
    kind: AccessKind,
) -> Option<UndefinedBehavior> {
    let access = access?;
    let object = memory
        .declared_class(pointer)
        .or_else(|| {
            (kind == AccessKind::Read)
                .then(|| memory.heap_effective_class(pointer))
                .flatten()
        })
        .or(object_class)?;
    (!access.may_access(&object))
        .then_some(UndefinedBehavior::IncompatibleAccess { access, object })
}

/// The formation guards a pointer arithmetic result owes to its operand's
/// subobject bounds. A result whose position cannot be related to the
/// bounds is refused outright.
fn subobject_formation_guards(
    value: &Pointer,
    result: &Address,
    facts: &ExecutionFacts,
    obligations: &[ProofObligation],
    assumptions: &PureFactContext,
    resources: &ResourceContext,
) -> Result<Vec<PointerFormationGuard>, ()> {
    let domain = assumptions.pointer_domain(value);
    let path_context = (domain == crate::kernel::assumptions::PointerDomain::Unknown)
        .then(|| assumptions_with_path_context(assumptions, facts, obligations));
    let context = path_context.as_ref().unwrap_or(assumptions);
    let domain = if path_context.is_some() {
        context.pointer_domain(value)
    } else {
        domain
    };
    let crate::kernel::assumptions::PointerDomain::Selected(bounds) = domain else {
        if domain == crate::kernel::assumptions::PointerDomain::Root
            || value.bounds_owner().is_none()
            || result == value.address()
            || assumptions.should_assume_entry_clause_spans()
            // Spec offsets name mathematical addresses, as SpecExpression::PointerOffset
            // does. Executed C arithmetic must establish its bounds here.
            || crate::kernel::eval::SpecificationAccessScope::is_active()
        {
            return Ok(Vec::new());
        }
        if context.pointers_known_equal(result, value.address())
            || context.opaque_pointer_covers(value, result, 0)
        {
            return Ok(Vec::new());
        }
        return resources
            .permits_designated_pointer_position(
                result,
                value.address(),
                value.access_provenance(),
                context,
            )
            .then(Vec::new)
            .ok_or(());
    };
    // Address equality establishes position without changing the bounds.
    if subobject_bounds_proven(result, &bounds, 0, facts, obligations, assumptions) {
        return Ok(Vec::new());
    }
    match subobject_bounds_guards(result, &bounds, 0) {
        Some(guards) => Ok(guards),
        None => Err(()),
    }
}

/// `ProgramExpression::Subobject`: the pointer narrowed to the `width` bytes at
/// its address. A pointer that already designates a subobject may select
/// only a part of it.
pub(in crate::kernel) fn subobject_paths(
    pointer: Pointer,
    width: u32,
    mut facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    resources: &ResourceContext,
) -> Vec<ExpressionPath> {
    if pointer.is_wide() {
        return vec![thin_pointer_required_path(
            "a member selection",
            facts,
            obligations,
        )];
    }
    // A pointer type alone does not establish the bounds of an enclosing
    // object. Entry clauses establish their selected member's full bounds;
    // subsequent selections consume that evidence or a matching held range.
    let domain = assumptions.pointer_domain(&pointer);
    let path_context = (domain == crate::kernel::assumptions::PointerDomain::Unknown)
        .then(|| assumptions_with_path_context(assumptions, &facts, &obligations));
    let context = path_context.as_ref().unwrap_or(assumptions);
    if context.pointer_domain(&pointer) == crate::kernel::assumptions::PointerDomain::Unknown
        && pointer.bounds_owner().is_some()
    {
        if assumptions.should_assume_entry_clause_spans() {
            if let Some(coverage) =
                pointer.opaque_coverage_fact(&MemoryRange::new_with_element_width(
                    pointer.address().clone(),
                    0u32.into(),
                    width.into(),
                    1,
                ))
            {
                facts.push(ExecutionPureFact::new(coverage));
            }
        } else if !crate::kernel::eval::SpecificationAccessScope::is_active() {
            // A specification's member selection names an address, as its
            // pointer offsets do (`subobject_formation_guards`); the read it
            // makes is checked against the memory held. Only the C program's
            // own selections must show the bytes lie in the designated object.
            if !context.opaque_pointer_covers(&pointer, pointer.address(), width)
                && !resources.permits_designated_storage_read(
                    pointer.address(),
                    Some(pointer.access_provenance()),
                    width,
                    context,
                )
            {
                return vec![ExpressionPath {
                    outcome: ExpressionOutcome::UndefinedBehavior(
                        UndefinedBehavior::SubobjectAccess {
                            required: Box::new(
                                pointer
                                    .opaque_coverage_fact(&MemoryRange::new_with_element_width(
                                        pointer.address().clone(),
                                        0u32.into(),
                                        width.into(),
                                        1,
                                    ))
                                    .expect("the refused pointer has a bounds owner"),
                            ),
                        },
                    ),
                    facts,
                    obligations,
                }];
            }
        }
    }
    if let Some(refusal) = subobject_access_refusal(
        pointer.address(),
        &pointer,
        width,
        &facts,
        &obligations,
        context,
    ) {
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::UndefinedBehavior(refusal),
            facts,
            obligations,
        }];
    }
    let start = pointer.address().clone();
    let narrowed = pointer.with_bounds(Some(SubobjectBounds::constant(start, width)));
    vec![ExpressionPath {
        outcome: ExpressionOutcome::Value(ProgramValue::Pointer(narrowed)),
        facts,
        obligations,
    }]
}

#[cfg(test)]
mod wide_range_reader_tests {
    use super::*;

    #[test]
    fn wide_allocation_formation_bounds_keep_the_size_producer_and_width() {
        use crate::kernel::{KernelTermExport, WrittenMachineRead};
        use MachineIntegerType as T;
        use MachineOperandView as V;

        let _session = crate::kernel::VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let point = ProgramPoint::starting_at(&memory).for_exact_read();
        let kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
        let address = Address::symbolic(Variable(985_110));
        let read = WrittenMachineRead::named(point, Box::new(address), kind);
        let size = AllocationSize::from_value(ExecutionValue::Native(ProgramValue::UInt64(
            RetainedUInt64::from_read(read.clone()).unwrap(),
        )))
        .unwrap();
        let exports = KernelTermExport::machine_export_count();
        let unsigned = wide_allocation_element_limit(&size, 1, T::UInt64);
        let signed = wide_allocation_element_limit(&size, 1, T::Int64);
        let selected = unsigned.held_written_machine_read().unwrap();
        assert_eq!(selected.borrowed_identity(), read.borrowed_identity());
        assert_eq!(selected.written_read_parts(), read.written_read_parts());
        assert!(V::Shared(&signed).same_predicate_operand(V::Shared(&unsigned)));
        assert_eq!(signed.ty(), &KernelType::Program(ProgramType::Int64));
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        let wide = AllocationSize::new(
            OldMachineTerm::uint64_constant(1_u64 << 35),
            AllocationSizeKind::UInt64,
        );
        let limit = wide_allocation_element_limit(&wide, 8, T::Int64);
        assert_eq!(V::Shared(&limit).int64_constant(), Some(1_i64 << 32));

        let narrow = AllocationSize::int32(OldMachineTerm::var(Variable(985_111)));
        let signed = narrow.wide_byte_operand(T::Int64);
        assert!(matches!(
            V::Shared(&signed).cast(),
            Some((MachineCastSpelling::Int64FromUInt32, T::UInt32, T::Int64, _))
        ));

        let count =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(985_112));
        let byte_count = KernelTerm::machine_binary_shared(
            T::Int32,
            MachineBinaryOp::Multiply,
            [count.clone(), KernelTerm::int32_literal(4)],
        );
        let size = AllocationSize::from_value(ExecutionValue::Shared(byte_count)).unwrap();
        let bytes = size.int32_byte_operand().unwrap();
        assert_eq!(element_count_from_byte_operand(bytes, 4), Some(count),);
        assert!(element_count_from_byte_operand(bytes, 8).is_none());
    }
    #[test]
    fn wide_allocation_product_counts_keep_the_written_signed_extension() {
        use crate::kernel::KernelTermExport;
        use MachineIntegerType as T;

        let _session = crate::kernel::VerificationSession::enter();
        for (carrier, expected) in [
            (T::Int32, MachineCastSpelling::Int64From32),
            (T::UInt32, MachineCastSpelling::Int64FromUInt32),
        ] {
            let count = KernelTerm::variable(
                KernelType::Program(carrier.program_type()),
                Variable(985_113),
            );
            let wide_count = count.checking_legacy_machine_conversion(carrier, T::UInt64);
            let bytes = KernelTerm::machine_binary_shared(
                T::UInt64,
                MachineBinaryOp::Multiply,
                [wide_count.clone(), KernelTerm::machine_word(T::UInt64, 4)],
            );
            let size = AllocationSize::from_value(ExecutionValue::Shared(bytes)).unwrap();
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(
                wide_allocation_element_limit(&size, 4, T::UInt64),
                wide_count
            );
            let signed = wide_allocation_element_limit(&size, 4, T::Int64);
            let Some((encoding, input_carrier, T::Int64, operand)) =
                MachineOperandView::Shared(&signed).cast()
            else {
                panic!("written signed extension");
            };
            assert_eq!((encoding, input_carrier), (expected, carrier));
            assert!(operand.same_predicate_operand(MachineOperandView::Shared(&count)));
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    // Object provenance uses native nonemptiness, never the range's low word.
    #[test]
    fn wide_nonempty_owned_range_supplies_object_provenance() {
        let base = Address::symbolic(Variable(985_100));
        let wide = MemoryRange::new_wide(
            base.clone(),
            OldMachineTerm::uint64_constant(0),
            OldMachineTerm::uint64_constant(1 << 33),
            4,
        );
        let state = ExecutionState::new().with_resource_context(
            ResourceContext::new().unchecked_with_fact(ResourceFact::own_memory(wide)),
        );
        assert!(pointer_has_object_provenance_evidence(
            &state,
            &base,
            &PureFactContext::new(),
            &ExecutionFacts::new()
        ));
    }
}

#[cfg(test)]
mod word_tag_tests {
    use super::*;

    fn word() -> (OldMachineTerm, ProgramValue) {
        let bits = OldMachineTerm::legacy_cast(
            MachineCastSpelling::UInt64From32,
            Box::new(OldMachineTerm::var(Variable(997_070))),
        );
        let value =
            ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(bits.clone()))
                .complete_word(Address::symbolic(Variable(997_071)));
        (bits, value)
    }

    #[test]
    fn word_tag_addition_does_not_depend_on_low_bit_facts() {
        let _session = crate::kernel::VerificationSession::enter();
        let (bits, value) = word();
        let clear = StoredConditionTerm::uint64_equal(
            OldMachineTerm::uint64_bitwise_and(bits.clone(), OldMachineTerm::uint64_constant(1)),
            OldMachineTerm::uint64_constant(0),
        );
        let context = PureFactContext::new().assume_condition_field(clear, true);
        for tag in [0, 1, 2] {
            let add = |assumptions: &PureFactContext| {
                let paths = apply_program_add(
                    &ExecutionState::new(),
                    value.clone(),
                    ProgramValue::UInt64(crate::kernel::RetainedUInt64::literal(tag)),
                    None,
                    None,
                    Vec::new().into(),
                    Vec::new(),
                    assumptions,
                );
                assert_eq!(paths.len(), 1);
                let ExpressionOutcome::Value(result) = &paths[0].outcome else {
                    panic!("word addition");
                };
                result.clone()
            };
            let with_fact = add(&context);
            // Lowering is fact-stable: the clear-bit fact never changes the term.
            assert_eq!(with_fact, add(&PureFactContext::new()));
            let ProgramValue::PointerInteger(record) = &with_fact else {
                // A zero addition loses the carrier.
                assert_eq!(tag, 0);
                continue;
            };
            // The carry check the cast must discharge is recorded, not decided.
            let mask = (tag + 1).next_power_of_two() - 1;
            assert_eq!(
                record.kind,
                PointerIntegerKind::Word {
                    changed_bits: tag,
                    unchecked: vec![WordTagCheck {
                        operand: KernelTerm::owned_written_machine_operand(
                            MachineIntegerType::UInt64,
                            bits.clone()
                        ),
                        mask,
                        kind: WordTagCheckKind::CarryFree,
                    }],
                }
            );
            assert_eq!(
                record.numeric.as_ref(),
                &ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(
                    OldMachineTerm::uint64_add(bits.clone(), OldMachineTerm::uint64_constant(tag),)
                ))
            );
        }
    }

    #[test]
    fn exact_pointer_addition_retains_tagged_carrier_for_variable_tags_and_drops_literal_zero() {
        let _session = crate::kernel::VerificationSession::enter();
        let target = Address::symbolic(Variable(997_075));
        let pointer = Pointer::new(target.clone(), ProgramType::UInt64Pointer);
        let exact = ProgramValue::PointerInteger(PointerIntegerValue {
            numeric: Box::new(ProgramValue::UInt64(
                crate::kernel::RetainedUInt64::from_test_word(OldMachineTerm::integer_address(
                    target,
                )),
            )),
            pointer: Box::new(pointer.clone()),
            kind: PointerIntegerKind::Exact,
        });
        let color_var = OldMachineTerm::var(Variable(997_076));
        let bounded = PureFactContext::new()
            .assume_condition_field(
                StoredConditionTerm::signed_less_equal(0u32.into(), color_var.clone()),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::signed_less_equal(color_var.clone(), 1u32.into()),
                true,
            );
        let add = |tag: ProgramValue, assumptions: &PureFactContext| {
            let paths = apply_program_add(
                &ExecutionState::new(),
                exact.clone(),
                tag,
                None,
                None,
                Vec::new().into(),
                Vec::new(),
                assumptions,
            );
            assert_eq!(paths.len(), 1);
            let ExpressionOutcome::Value(result) = &paths[0].outcome else {
                panic!("exact pointer addition");
            };
            result.clone()
        };

        // Literal zero addition drops the carrier.
        assert!(!matches!(
            add(ProgramValue::int32_literal(0), &bounded),
            ProgramValue::PointerInteger(_)
        ));

        // Variable tag addition retains the tagged carrier fact-stably.
        let variable =
            ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(color_var));
        let with_facts = add(variable.clone(), &bounded);
        assert_eq!(with_facts, add(variable, &PureFactContext::new()));
        let ProgramValue::PointerInteger(record) = &with_facts else {
            panic!("exact pointer + variable tag should retain tagged carrier");
        };
        assert_eq!(record.kind, PointerIntegerKind::Tagged);
        assert_eq!(record.pointer.as_ref(), &pointer);
    }

    #[test]
    fn tag_clearing_equations_require_bounds_and_no_carry() {
        let word = OldMachineTerm::var(Variable(997_090));
        let tag = OldMachineTerm::var(Variable(997_091));
        let lower = StoredConditionTerm::signed_less_equal(0u32.into(), tag.clone());
        let upper = StoredConditionTerm::signed_less_equal(tag.clone(), 1u32.into());
        let empty = PureFactContext::new();
        let nonnegative = empty.clone().assume_condition_field(lower, true);
        let bounded = nonnegative
            .clone()
            .assume_condition_field(upper.clone(), true);
        let upper_only = empty.clone().assume_condition_field(upper, true);
        let masked = |inner, mask| {
            OldMachineTerm::uint64_bitwise_and(inner, OldMachineTerm::uint64_constant(mask))
        };
        let tagged =
            OldMachineTerm::uint64_bitwise_or(word.clone(), OldMachineTerm::uint64_from_int32(tag));
        for (context, expected) in [
            (&empty, false),
            (&nonnegative, false),
            (&upper_only, false),
            (&bounded, true),
        ] {
            assert_eq!(
                bounded_uint64_tag_equation(&masked(tagged.clone(), !3), context).is_some(),
                expected
            );
        }
        assert!(bounded_uint64_tag_equation(&masked(tagged, !2), &bounded).is_none());
        let added = OldMachineTerm::uint64_add(word.clone(), OldMachineTerm::uint64_constant(1));
        assert!(bounded_uint64_tag_equation(&masked(added.clone(), !3), &empty).is_none());
        let clear = empty.assume_condition_field(
            StoredConditionTerm::uint64_equal(masked(word, 1), OldMachineTerm::uint64_constant(0)),
            true,
        );
        assert!(bounded_uint64_tag_equation(&masked(added, !3), &clear).is_some());
    }

    mod scaling_tests {
        include!("../../scaling_tests/kernel/eval/operators/word_tag_tests.rs");
    }
}

#[cfg(test)]
#[path = "unknown_pointer_formation_tests.rs"]
mod unknown_pointer_formation_tests;

#[cfg(test)]
mod held_range_scaling_tests {
    use super::*;

    fn owner_of(base: &Address) -> Proposition {
        Proposition::ResourceComposition(ResourceContext::new().unchecked_with_fact(
            ResourceFact::own_memory(MemoryRange::new_with_element_width(
                base.clone(),
                0u32.into(),
                2u32.into(),
                4,
            )),
        ))
    }

    /// A pointer formed inside a range a stated composition holds is placed
    /// by the compositions with memory in its block (`CompositionMemberIndex`).
    /// It once surveyed every composition the path had stated, one per call,
    /// fold and store.
    #[test]
    fn held_range_membership_ignores_unrelated_compositions() {
        let mut samples = Vec::new();
        for size in [8u64, 32, 128] {
            let _session = crate::kernel::VerificationSession::enter();
            let base = Address::symbolic(Variable(992_000));
            // The first composition is the index's unlisted root, read by
            // every question; keep the range out of it.
            let facts = (0..size)
                .fold(PureFactContext::new(), |facts, index| {
                    facts
                        .assume_proposition(owner_of(&Address::symbolic(Variable(992_100 + index))))
                })
                .assume_proposition(owner_of(&base));
            let pointer = base.offset_by_int32_elements(OldMachineTerm::constant(1));
            HELD_RANGE_COMPOSITIONS.with(|visits| visits.set(0));
            let (inside, work) = crate::instrumentation::measure_deterministic_work(|| {
                matches!(
                    held_range_membership(
                        &ExecutionState::new(),
                        &facts,
                        &ExecutionFacts::new(),
                        &base,
                        &pointer,
                        4,
                    ),
                    HeldRangeMembership::Inside
                )
            });
            assert!(inside, "the stated range holds element 1");
            samples.push((
                size,
                work,
                HELD_RANGE_COMPOSITIONS.with(std::cell::Cell::get),
            ));
        }
        let (_, work, visits) = samples[0];
        assert!(
            samples
                .iter()
                .all(|sample| (sample.1, sample.2) == (work, visits)),
            "held range membership grew with unrelated compositions \
             (size, work, compositions surveyed): {samples:?}"
        );
    }
}

#[cfg(test)]
#[path = "operators/retained_formation_tests.rs"]
mod retained_formation_tests;

#[cfg(test)]
mod pointer_domain_tests {
    use super::*;
    use crate::kernel::assumptions::PointerDomain;

    #[test]
    fn arithmetic_and_access_check_admitted_bounds_without_adopting_them() {
        let _session = crate::kernel::VerificationSession::enter();
        let value = Pointer::new(
            Address::symbolic(Variable(1013100)),
            ProgramType::Int32Pointer,
        );
        let selected = value.clone().with_bounds(Some(SubobjectBounds::new(
            value.address().clone(),
            4u32.into(),
        )));
        let facts = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::reduced_pointer_equal(&value.clone(), &selected.clone()),
            true,
        );
        let state = ExecutionState::new();
        let next = pointer_offset_by_bytes_paths(
            &state,
            value.clone(),
            4,
            ExecutionFacts::new(),
            Vec::new(),
            &facts,
        );
        assert_eq!(next.len(), 1);
        assert_eq!(
            next[0].outcome,
            ExpressionOutcome::Value(ProgramValue::Pointer(
                value
                    .clone()
                    .with_address(value.address().offset_by_bytes(4))
            ))
        );
        let beyond = pointer_offset_by_bytes_paths(
            &state,
            value.clone(),
            8,
            ExecutionFacts::new(),
            Vec::new(),
            &facts,
        );
        assert!(
            beyond
                .iter()
                .all(|p| !matches!(p.outcome, ExpressionOutcome::Value(_)))
        );
        assert!(beyond.iter().any(|p| matches!(
            p.outcome,
            ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::PointerArithmetic)
        )));
        for (offset, bytes, refused) in [(0, 4, false), (4, 0, false), (4, 4, true), (0, 8, true)] {
            assert_eq!(
                subobject_access_refusal(
                    &value.address().offset_by_bytes(offset),
                    &value,
                    bytes,
                    &ExecutionFacts::new(),
                    &[],
                    &facts
                )
                .is_some(),
                refused
            );
        }
        assert_eq!(value.bounds(), None);
        assert!(matches!(
            facts.pointer_domain(&value),
            PointerDomain::Selected(_)
        ));
        // Bounds learned on one branch do not authorize another branch.
        assert_eq!(
            PureFactContext::new().pointer_domain(&value),
            PointerDomain::Unknown
        );
    }
    mod scaling_tests {
        use super::*;
        include!("../../scaling_tests/kernel/eval/operators/pointer_domains.rs");
    }
}

#[cfg(test)]
mod pointer_index_root_tests {
    use super::*;

    /// A narrow or `int32` index displaces an address by its `int32` root to
    /// the address the written index word names, without exporting the word.
    #[test]
    fn int32_index_roots_name_the_written_index_address() {
        use MachineIntegerType as T;
        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::symbolic(Variable(997_300));
        for (index, source) in [T::Int8, T::UInt8, T::Int16, T::UInt16, T::Int32]
            .into_iter()
            .enumerate()
        {
            let value = source.symbolic_value(Variable(997_310 + index as u64));
            let Some(PointerIndex::Int32(root)) = pointer_index_term(value.clone()) else {
                panic!("{source:?} indexes at int32");
            };
            let word = promote_program_path_value(value, T::Int32).expect("written index");
            let mut facts = ExecutionFacts::default();
            let written = canonicalized_offset_index_term(word, &mut facts);
            for byte_width in [1, 4] {
                assert_eq!(
                    PointerIndex::Int32(root.clone()).offset_address(&base, byte_width),
                    base.offset_by_typed_elements(written.clone(), byte_width, false, false),
                    "{source:?} at {byte_width}"
                );
            }
        }
    }
}
