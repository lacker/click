//! Shared arithmetic producers, with definedness kept outside the term.
//! Complete same-format arithmetic trees retain their operands in obligations.
//! Deferred paths use the same constructor after evaluating both operands.
//! Ordinary arithmetic retains the existing integer promotions through 64 bits.
use super::*;
mod bitwise;
mod casts;
mod narrow;
pub(in crate::kernel) use narrow::not as execution_narrow_not;
mod shifts;
pub(in crate::kernel) use shifts::ShiftOperands;
mod wide;
use casts::cast;
pub(super) use casts::cast_in_evaluation;
pub(in crate::kernel) use casts::execution_machine_cast;
#[cfg(test)]
pub(super) use casts::{cast_narrowing, cast_signedness, cast_widening};

/// Native wide conversion rejects call roots even for a same-format cast.
/// Retained identity shortcuts must preserve that refusal without exporting
/// arguments merely to discover the unsupported root.
pub(super) fn call_cast_refused(value: &SpecValue, target: ProgramType) -> bool {
    matches!(value, SpecValue::Shared(root)
        if matches!(root.node(), KernelTermNode::Call { .. })
            && matches!(value.program_type(), ProgramType::Int128 | ProgramType::UInt128)
            && MachineIntegerType::from_program_type(target).is_some())
}

pub(super) struct PreparedExpression {
    pub(super) value: KernelTerm,
    pub(super) obligations: Vec<ProofObligation>,
}

/// Execution uses the same Rust producer and count debts as specification lowering.
pub(in crate::kernel) fn execution_rust_shift(
    op: MachineBinaryOp,
    left: &SpecValue,
    right: &SpecValue,
) -> Option<(KernelTerm, Vec<ProofObligation>)> {
    shifts::rust(op, left, right).map(|result| (result.value, result.obligations))
}

pub(in crate::kernel) fn execution_rust_shift_with_uint64_count(
    op: MachineBinaryOp,
    left: &SpecValue,
    count: KernelTerm,
) -> Option<(KernelTerm, Vec<ProofObligation>)> {
    shifts::rust_with_retained_uint64_count(op, left, count)
        .map(|result| (result.value, result.obligations))
}

pub(in crate::kernel) fn execution_narrow_binary(
    format: MachineIntegerType,
    op: MachineBinaryOp,
    left: &SpecValue,
    right: &SpecValue,
) -> Option<KernelTerm> {
    if op == MachineBinaryOp::ShiftLeft {
        return narrow::execution_shift_left(format, left, right);
    }
    narrow::apply(format, op, left, right).map(|result| result.value)
}

pub(super) fn operator(expression: &SpecExpression) -> Option<MachineBinaryOp> {
    Some(match expression {
        SpecExpression::Add(..) => MachineBinaryOp::Add,
        SpecExpression::Negate(..) | SpecExpression::Subtract(..) => MachineBinaryOp::Subtract,
        SpecExpression::Multiply(..) => MachineBinaryOp::Multiply,
        SpecExpression::Divide(..) => MachineBinaryOp::Divide,
        SpecExpression::Remainder(..) => MachineBinaryOp::Remainder,
        SpecExpression::BitwiseAnd(..) => MachineBinaryOp::BitwiseAnd,
        SpecExpression::BitwiseOr(..) => MachineBinaryOp::BitwiseOr,
        SpecExpression::BitwiseXor(..) => MachineBinaryOp::BitwiseXor,
        SpecExpression::ShiftLeft(..) => MachineBinaryOp::ShiftLeft,
        SpecExpression::ShiftRight(..) => MachineBinaryOp::ShiftRight,
        _ => return None,
    })
}

/// Select the producer from the written operator, retaining annotations that
/// distinguish narrow modular arithmetic from ordinary integer promotions.
pub(super) fn apply_expression_values(
    expression: &SpecExpression,
    left: &SpecValue,
    right: &SpecValue,
    budget: &SpecEvaluation<'_>,
) -> Option<PreparedExpression> {
    if budget.machine_result_production_disabled {
        return None;
    }
    if matches!(
        expression,
        SpecExpression::RustShiftLeft(..) | SpecExpression::RustShiftRight(..)
    ) {
        let op = if matches!(expression, SpecExpression::RustShiftLeft(..)) {
            MachineBinaryOp::ShiftLeft
        } else {
            MachineBinaryOp::ShiftRight
        };
        return shifts::rust(op, left, right);
    }
    if let SpecExpression::NarrowArithmetic(operation, format) = expression {
        return narrow::apply(*format, operator(operation)?, left, right)
            .or_else(|| apply_values(operator(operation), left, right, budget));
    }
    apply_values(operator(expression), left, right, budget)
}

/// Retain evaluated operands through the existing usual arithmetic conversions.
/// Shifts retain their independent count promotion and definedness rules.
pub(super) fn apply_values(
    operator: Option<MachineBinaryOp>,
    left: &SpecValue,
    right: &SpecValue,
    budget: &SpecEvaluation<'_>,
) -> Option<PreparedExpression> {
    if budget.machine_result_production_disabled {
        return None;
    }
    let operator = operator?;
    if matches!(
        operator,
        MachineBinaryOp::BitwiseAnd | MachineBinaryOp::BitwiseOr | MachineBinaryOp::BitwiseXor
    ) {
        return bitwise::apply(operator, left, right);
    }
    let (a, left) = left.machine()?;
    let (b, right) = right.machine()?;
    if matches!(
        operator,
        MachineBinaryOp::ShiftLeft | MachineBinaryOp::ShiftRight
    ) {
        return shifts::apply(operator, (a, left), (b, right));
    }
    if a.format().bits() == 128 || b.format().bits() == 128 {
        return wide::apply(operator, a, left, b, right, budget);
    }
    let (format, [left, right]) = promoted_machine_operands((a, left), (b, right))?;
    Some(apply(format, operator, left, right, budget))
}

/// C's usual arithmetic conversions over written machine operands. Each source
/// is read in its own format before both operands acquire the result type.
pub(in crate::kernel) fn promoted_machine_operands(
    (a, left): (MachineIntegerType, MachineOperandView<'_>),
    (b, right): (MachineIntegerType, MachineOperandView<'_>),
) -> Option<(MachineIntegerType, [KernelTerm; 2])> {
    let format = crate::kernel::machine_integer::conversion::usual_arithmetic_format(a, b)?;
    let promote = |source, word| {
        let root = retained_operand(source, word);
        if source == format {
            Some(root)
        } else {
            cast(&SpecValue::Shared(root), format.program_type())
        }
    };
    Some((format, [promote(a, left)?, promote(b, right)?]))
}

/// The execution producer uses the same retained tag-equation reader.
pub(in crate::kernel) fn bitwise_tag_equation(
    value: &KernelTerm,
    assumptions: &PureFactContext,
) -> Option<StoredConditionTerm> {
    bitwise::tag_equation(value, assumptions)
}

pub(super) fn result_facts(
    expression: &SpecExpression,
    value: &KernelTerm,
    mut facts: ExecutionFacts,
    assumptions: &PureFactContext,
) -> ExecutionFacts {
    let expression = if let SpecExpression::NarrowArithmetic(inner, _) = expression {
        inner
    } else {
        expression
    };
    if matches!(expression, SpecExpression::BitwiseAnd(..))
        && let Some(equation) = bitwise::tag_equation(value, assumptions)
    {
        facts.push(ExecutionPureFact::new(Proposition::condition_is(
            equation, true,
        )));
    }
    facts
}

pub(in crate::kernel) fn bitwise_not(
    value: &SpecValue,
    narrow: Option<MachineIntegerType>,
) -> Option<KernelTerm> {
    narrow
        .and_then(|format| narrow::not(format, value))
        .or_else(|| bitwise::not(value))
}

fn retained_operand(format: MachineIntegerType, value: MachineOperandView<'_>) -> KernelTerm {
    match value {
        MachineOperandView::Shared(value) => value.with_machine_observation_type(format),
        MachineOperandView::Old(value) => {
            // Native 32-bit operators read the low word and use the result
            // format's literal spelling. Normalize at this input boundary,
            // never by exporting a previously produced shared prefix.
            let value = if format.format().bits() == 32 {
                OldMachineTerm::operand32(format, value.clone())
            } else {
                value.clone()
            };
            KernelTerm::retained_native_machine_operand(format, &value)
        }
    }
}

pub(super) fn prepare(
    expression: &SpecExpression,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Option<PreparedExpression>> {
    enum Step<'a> {
        Enter(&'a SpecExpression),
        Binary(MachineBinaryOp),
    }
    enum Prepared<'a> {
        Value(MachineIntegerType, MachineOperandView<'a>),
        Binary(MachineIntegerType, MachineBinaryOp),
    }
    // Select the fragment once before importing any legacy payload. A rejected
    // mixed/deferred tree therefore cannot repeatedly import its large leaves.
    let mut pending = vec![Step::Enter(expression)];
    let mut formats = Vec::new();
    let mut prepared = Vec::new();
    while let Some(step) = pending.pop() {
        match step {
            Step::Enter(expression) => {
                crate::instrumentation::record_deterministic_work(1);
                if crate::kernel::assumptions::reasoning_interrupted() {
                    return Err(ExecutionLimit::Deadline);
                }
                match expression {
                    SpecExpression::Value(value) => {
                        let Some((format, operand)) = value.value().machine() else {
                            return Ok(None);
                        };
                        if !matches!(
                            format,
                            MachineIntegerType::Int32
                                | MachineIntegerType::Int64
                                | MachineIntegerType::UInt32
                                | MachineIntegerType::UInt64
                        ) {
                            return Ok(None);
                        }
                        formats.push(format);
                        prepared.push(Prepared::Value(format, operand));
                    }
                    SpecExpression::Add(a, b)
                    | SpecExpression::Subtract(a, b)
                    | SpecExpression::Multiply(a, b)
                    | SpecExpression::Divide(a, b)
                    | SpecExpression::Remainder(a, b)
                    | SpecExpression::ShiftLeft(a, b)
                    | SpecExpression::ShiftRight(a, b) => {
                        let op = match expression {
                            SpecExpression::Add(..) => MachineBinaryOp::Add,
                            SpecExpression::Subtract(..) => MachineBinaryOp::Subtract,
                            SpecExpression::Multiply(..) => MachineBinaryOp::Multiply,
                            SpecExpression::Divide(..) => MachineBinaryOp::Divide,
                            SpecExpression::Remainder(..) => MachineBinaryOp::Remainder,
                            SpecExpression::ShiftLeft(..) => MachineBinaryOp::ShiftLeft,
                            _ => MachineBinaryOp::ShiftRight,
                        };
                        pending.push(Step::Binary(op));
                        pending.push(Step::Enter(b));
                        pending.push(Step::Enter(a));
                    }
                    _ => return Ok(None),
                }
            }
            Step::Binary(op) => {
                let right = formats.pop().unwrap();
                let left = formats.pop().unwrap();
                if left != right {
                    return Ok(None);
                }
                formats.push(left);
                prepared.push(Prepared::Binary(left, op));
            }
        }
    }
    let mut values = Vec::new();
    let mut obligations = Vec::new();
    for step in prepared {
        budget.consume_expression_step()?;
        match step {
            Prepared::Value(format, value) => {
                values.push(retained_operand(format, value));
            }
            Prepared::Binary(format, op) => {
                let right = values.pop().unwrap();
                let left = values.pop().unwrap();
                let result = apply(format, op, left, right, budget);
                obligations.extend(result.obligations);
                values.push(result.value);
            }
        }
    }
    Ok(values
        .pop()
        .map(|value| PreparedExpression { value, obligations }))
}

/// Construct one result and its domain from already evaluated operands. Both
/// eager preparation and deferred path evaluation use this operation.
pub(super) fn apply(
    format: MachineIntegerType,
    op: MachineBinaryOp,
    left: KernelTerm,
    right: KernelTerm,
    budget: &SpecEvaluation<'_>,
) -> PreparedExpression {
    let mut obligations = Vec::new();
    let left_view = MachineOperandView::Shared(&left);
    let right_view = MachineOperandView::Shared(&right);
    let mut domain = Vec::new();
    let shift = op.is_shift();
    if shift {
        let compare = |value, relation, n: u64| {
            let bound = KernelTerm::machine_word(format, n.into());
            crate::kernel::machine_integer::comparison::condition_for_operand_views(
                format,
                relation,
                [value, MachineOperandView::Shared(&bound)],
            )
        };
        let mut require_false = |condition: StoredConditionTerm| {
            if PureFactContext::decide_intrinsic_operand(condition.producer_view()) != Some(false) {
                domain.push(Proposition::condition_is(condition, false));
            }
        };
        if format.format().is_signed() {
            require_false(compare(right_view, CompareRelation::LessThan, 0));
        }
        require_false(compare(
            right_view,
            CompareRelation::GreaterEqual,
            u64::from(format.format().bits()),
        ));
        if op == MachineBinaryOp::ShiftLeft && format.format().is_signed() {
            require_false(compare(left_view, CompareRelation::LessThan, 0));
            domain.push(Proposition::condition_is(
                StoredConditionTerm::signed_shift_result_fits_views(
                    format, left_view, right_view, false,
                ),
                true,
            ));
        }
    } else if matches!(op, MachineBinaryOp::Divide | MachineBinaryOp::Remainder) {
        if SpecDivision::of(budget) == SpecDivision::CDefined {
            let zero =
                crate::kernel::machine_integer::range::constant_word(format, &0.into()).unwrap();
            domain.push(Proposition::condition_is(
                crate::kernel::machine_integer::comparison::condition_for_operand_views(
                    format,
                    CompareRelation::Equal,
                    [right_view, MachineOperandView::Old(&zero)],
                ),
                false,
            ));
        }
        if format.format().is_signed() {
            domain.push(Proposition::signed_division_exclusion_views(
                format, left_view, right_view,
            ));
        }
    } else if format.format().is_signed() {
        domain.push(Proposition::signed_arithmetic_domain_views(
            format, op, left_view, right_view,
        ));
    }
    if let Some(domain) = Proposition::arithmetic_domain(domain) {
        obligations.push(
            ProofObligation::evaluation_domain(domain).with_context(if shift {
                "shift expression is defined"
            } else {
                "arithmetic expression is defined"
            }),
        );
    }
    PreparedExpression {
        value: logical_binary(format, op, left, right),
        obligations,
    }
}

fn logical_binary(
    format: MachineIntegerType,
    op: MachineBinaryOp,
    left: KernelTerm,
    right: KernelTerm,
) -> KernelTerm {
    let count_format = MachineOperandView::Shared(&right).binary_right_format(op, format);
    let right_format = if op.is_shift() && count_format.format().bits() == format.format().bits() {
        // The checked word operator normalizes 32-bit literals and supplies
        // the carrier for untyped words. A cast or compound count keeps the
        // format of its own written operation.
        match right.node() {
            KernelTermNode::MachineBinary { format, .. }
            | KernelTermNode::MachineUnary { format, .. } => *format,
            KernelTermNode::MachineCast { destination, .. }
            | KernelTermNode::BoolCast { destination, .. }
            | KernelTermNode::IntegerToMachine { destination, .. } => *destination,
            KernelTermNode::MemoryLoad { kind, .. } => {
                kind.written_integer_format().unwrap_or(count_format)
            }
            KernelTermNode::MachineLiteral(literal) if format.format().bits() != 32 => {
                literal.written_bits().0
            }
            _ => format,
        }
    } else {
        count_format
    };
    logical_binary_with_right_format(format, op, left, right, right_format)
}

fn logical_binary_with_right_format(
    format: MachineIntegerType,
    op: MachineBinaryOp,
    left: KernelTerm,
    right: KernelTerm,
    right_format: MachineIntegerType,
) -> KernelTerm {
    if let (KernelTermNode::MachineLiteral(a), KernelTermNode::MachineLiteral(b)) =
        (left.node(), right.node())
    {
        let word_count = op.is_shift() && matches!(b.written_bits().0.format().bits(), 32 | 64);
        if a.constant_at(format).is_some() && (b.constant_at(format).is_some() || word_count) {
            if let Some(bits) = a.logical_result(format, op, b) {
                return KernelTerm::machine_word(format, bits);
            }
        } else if [a, b]
            .iter()
            .all(|literal| matches!(literal.written_bits().0.format().bits(), 32 | 64))
        {
            if format.format().bits() == 64 {
                return KernelTerm::checked_wide_literal_binary(
                    format,
                    op,
                    (&left, a),
                    (&right, b),
                );
            }
            if format.format().bits() == 32 {
                return KernelTerm::checked_word32_literal_binary(
                    format,
                    op,
                    (&left, a),
                    (&right, b),
                );
            }
        }
    }
    let operand = |carrier: MachineIntegerType, root: KernelTerm| {
        if carrier.format().bits() == 32
            && let KernelTermNode::MachineLiteral(literal) = root.node()
            && let Some(bits) = literal.word32()
        {
            return KernelTerm::machine_word(carrier, bits.into());
        }
        root.with_machine_observation_type(carrier)
    };
    KernelTerm::machine_binary_shared(
        format,
        op,
        [operand(format, left), operand(right_format, right)],
    )
}

#[cfg(test)]
fn wrap(format: MachineIntegerType, value: OldMachineTerm) -> ProgramValue {
    match format {
        MachineIntegerType::Int32 => ProgramValue::Int32(value),
        MachineIntegerType::Int64 => ProgramValue::Int64(value),
        MachineIntegerType::UInt32 => ProgramValue::UInt32(value),
        MachineIntegerType::UInt64 => ProgramValue::UInt64(value),
        _ => unreachable!("prepared arithmetic format"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    mod call_tests {
        include!("shared_machine/call_tests.rs");
    }
    mod wide_tests {
        include!("shared_machine/wide_tests.rs");
    }
    mod bitwise_tests {
        include!("shared_machine/bitwise_tests.rs");
    }
    mod shift_tests {
        include!("shared_machine/shift_tests.rs");
    }
    mod narrow_tests {
        include!("shared_machine/narrow_tests.rs");
    }
    mod mixed_width_tests {
        include!("shared_machine/mixed_width_tests.rs");
    }

    fn boxed_domain(value: &Proposition) -> Proposition {
        match value {
            Proposition::And(a, b) => Proposition::And(Box::new(boxed_domain(a)), Box::new(boxed_domain(b))),
            Proposition::ConditionIs(condition, truth) => {
                crate::kernel::machine_integer::comparison::structural_native_comparison_of_integer_observation(condition.producer_view(), *truth)
                    .map(|(condition, truth)| Proposition::condition_is(condition, truth))
                    .unwrap_or_else(|| value.clone())
            }
            _ => value.clone(),
        }
    }

    fn native_results(paths: Vec<SpecExpressionPath>) -> Vec<SpecExpressionPath> {
        paths
            .into_iter()
            .map(|mut path| {
                path.value = path.value.into_native().into();
                path
            })
            .collect()
    }

    fn evaluate(expression: &SpecExpression, legacy: bool) -> Vec<SpecExpressionPath> {
        evaluate_with_assumptions(expression, legacy, &PureFactContext::new())
    }

    fn evaluate_with_assumptions(
        expression: &SpecExpression,
        legacy: bool,
        assumptions: &PureFactContext,
    ) -> Vec<SpecExpressionPath> {
        let mut execution = ExecutionBudget::new();
        let mut budget = SpecEvaluation::logical(&mut execution);
        budget.machine_preparation_disabled = legacy;
        budget.machine_result_production_disabled = legacy;
        native_results(
            evaluate_spec_expression_paths_with_algebraic_bindings_in(
                SpecScope::unbound(&ExecutionState::new(), None),
                expression,
                assumptions,
                &mut budget,
            )
            .unwrap(),
        )
    }

    #[test]
    fn nested_division_retains_total_and_program_defined_domains() {
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let constant = |n: i64| {
                crate::kernel::machine_integer::range::constant_word(format, &n.into())
                    .unwrap_or_else(|| {
                        if format.format().bits() == 32 {
                            OldMachineTerm::constant(n as u32)
                        } else {
                            OldMachineTerm::uint64_constant(n as u64)
                        }
                    })
            };
            let min = if format.format().bits() == 32 {
                i32::MIN as i64
            } else {
                i64::MIN
            };
            for (a, b) in [
                (OldMachineTerm::var(Variable(991901)), constant(2)),
                (constant(min), constant(-1)),
                (constant(3), constant(0)),
            ] {
                for remainder in [false, true] {
                    let a = Box::new(SpecExpression::value(wrap(format, a.clone())));
                    let b = Box::new(SpecExpression::value(wrap(format, b.clone())));
                    let inner = if remainder {
                        SpecExpression::Remainder(a, b)
                    } else {
                        SpecExpression::Divide(a, b)
                    };
                    let expression = SpecExpression::Multiply(
                        Box::new(inner),
                        Box::new(SpecExpression::value(wrap(format, constant(0)))),
                    );
                    for defined in [false, true] {
                        let run = |disabled| {
                            let mut execution = ExecutionBudget::new();
                            let mut budget = SpecEvaluation::logical(&mut execution);
                            budget.program_definedness = defined;
                            budget.machine_preparation_disabled = disabled;
                            budget.machine_result_production_disabled = disabled;
                            native_results(
                                evaluate_spec_expression_paths_with_algebraic_bindings_in(
                                    SpecScope::unbound(&ExecutionState::new(), None),
                                    &expression,
                                    &PureFactContext::new(),
                                    &mut budget,
                                )
                                .unwrap(),
                            )
                        };
                        assert_eq!(
                            run(false),
                            run(true),
                            "{format:?}, remainder={remainder}, defined={defined}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn shared_shifts_preserve_count_and_result_obligations() {
        // Storage differs deliberately: the shared result-bound comparison
        // keeps its operands, while the old producer emits a boxed Compare.
        // Export only in this parity oracle and compare the exact native trees.
        let native_paths = |mut paths: Vec<SpecExpressionPath>| {
            for path in &mut paths {
                for obligation in &mut path.obligations {
                    obligation.proposition = boxed_domain(obligation.proposition());
                }
            }
            paths
        };

        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let constant = |n: u64| {
                crate::kernel::machine_integer::range::constant_word(format, &n.into()).unwrap()
            };
            for shift_right in [false, true] {
                for (left, count) in [
                    (constant(1), constant(0)),
                    (constant(1), constant(1)),
                    (constant(1), constant(u64::from(format.format().bits()))),
                    (OldMachineTerm::var(Variable(991902)), constant(1)),
                    (constant(1), OldMachineTerm::var(Variable(991903))),
                    (
                        OldMachineTerm::var(Variable(991902)),
                        OldMachineTerm::var(Variable(991903)),
                    ),
                ] {
                    let left = Box::new(SpecExpression::value(wrap(format, left)));
                    let right = Box::new(SpecExpression::value(wrap(format, count)));
                    let expression = if shift_right {
                        SpecExpression::ShiftRight(left, right)
                    } else {
                        SpecExpression::ShiftLeft(left, right)
                    };
                    assert_eq!(
                        native_paths(evaluate(&expression, false)),
                        native_paths(evaluate(&expression, true)),
                        "{format:?}, {expression:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn signed_available_operands_preserve_values_and_separate_domains() {
        for format in [MachineIntegerType::Int32, MachineIntegerType::Int64] {
            let wrap = |bits| {
                if format == MachineIntegerType::Int32 {
                    ProgramValue::Int32(bits)
                } else {
                    ProgramValue::Int64(bits)
                }
            };
            let constant = |n: i64| {
                if format == MachineIntegerType::Int32 {
                    OldMachineTerm::constant(n as u32)
                } else {
                    OldMachineTerm::int64_constant(n)
                }
            };
            let maximum = if format == MachineIntegerType::Int32 {
                i32::MAX as i64
            } else {
                i64::MAX
            };
            let minimum = -maximum - 1;
            let variable = OldMachineTerm::var(Variable(990004));
            for (left, right) in [
                (variable.clone(), variable.clone()),
                (variable.clone(), constant(0)),
                (constant(2), constant(3)),
                (constant(maximum), constant(1)),
                (constant(minimum), constant(-1)),
                (constant(maximum), constant(maximum)),
            ] {
                for operator in [
                    MachineBinaryOp::Add,
                    MachineBinaryOp::Subtract,
                    MachineBinaryOp::Multiply,
                ] {
                    let a = Box::new(SpecExpression::value(wrap(left.clone())));
                    let b = Box::new(SpecExpression::value(wrap(right.clone())));
                    let expression = match operator {
                        MachineBinaryOp::Add => SpecExpression::Add(a, b),
                        MachineBinaryOp::Subtract => SpecExpression::Subtract(a, b),
                        _ => SpecExpression::Multiply(a, b),
                    };
                    let mut execution = ExecutionBudget::new();
                    let prepared =
                        prepare(&expression, &mut SpecEvaluation::logical(&mut execution))
                            .unwrap()
                            .unwrap();
                    if left == variable {
                        assert!(matches!(
                            prepared.value.node(),
                            KernelTermNode::MachineBinary { .. }
                        ));
                    }
                    let paths = evaluate(&expression, false);
                    assert_eq!(paths, evaluate(&expression, true));
                    // Neither overflowing literals nor symbolic operands can
                    // lose their domain just because the value is now shared.
                    if operator == MachineBinaryOp::Add
                        && ((left == variable && right == variable) || left == constant(maximum))
                    {
                        assert_eq!(paths[0].obligations.len(), 1);
                    }
                }
            }
        }
    }

    #[test]
    fn nested_signed_operations_preserve_obligations_in_evaluation_order() {
        for format in [MachineIntegerType::Int32, MachineIntegerType::Int64] {
            let leaf = |n| {
                Box::new(SpecExpression::value(wrap(
                    format,
                    OldMachineTerm::var(Variable(n)),
                )))
            };
            for expression in [
                SpecExpression::Multiply(
                    Box::new(SpecExpression::Add(leaf(990010), leaf(990011))),
                    Box::new(SpecExpression::Subtract(leaf(990012), leaf(990013))),
                ),
                SpecExpression::Subtract(
                    leaf(990010),
                    Box::new(SpecExpression::Multiply(leaf(990011), leaf(990012))),
                ),
            ] {
                assert_eq!(evaluate(&expression, false), evaluate(&expression, true));
            }
            let maximum = if format == MachineIntegerType::Int32 {
                OldMachineTerm::constant(i32::MAX as u32)
            } else {
                OldMachineTerm::int64_constant(i64::MAX)
            };
            let one = if format == MachineIntegerType::Int32 {
                OldMachineTerm::constant(1)
            } else {
                OldMachineTerm::int64_constant(1)
            };
            let zero = if format == MachineIntegerType::Int32 {
                OldMachineTerm::constant(0)
            } else {
                OldMachineTerm::int64_constant(0)
            };
            let expression = SpecExpression::Multiply(
                Box::new(SpecExpression::Add(
                    Box::new(SpecExpression::value(wrap(format, maximum))),
                    Box::new(SpecExpression::value(wrap(format, one))),
                )),
                Box::new(SpecExpression::value(wrap(format, zero))),
            );
            let paths = evaluate(&expression, false);
            assert_eq!(paths, evaluate(&expression, true));
            assert!(
                !paths[0].obligations.is_empty(),
                "zero result must retain inner overflow debt"
            );
        }
    }

    #[test]
    fn nested_signed_arithmetic_retains_opaque_machine_leaves() {
        // The old evaluator observes a whole native composite; the shared
        // producer observes a DAG containing retained opaque leaves. Compare
        // their exact arithmetic payloads, not those different bridge IDs.
        fn same_integer(left: &IntegerTerm, right: &IntegerTerm) {
            match (left, right) {
                (IntegerTerm::Machine(a), IntegerTerm::Machine(b)) => {
                    assert_eq!(a.ty(), b.ty());
                    assert_eq!(a.structural_value(), b.structural_value());
                }
                (IntegerTerm::Add(a, b), IntegerTerm::Add(c, d))
                | (IntegerTerm::Multiply(a, b), IntegerTerm::Multiply(c, d)) => {
                    same_integer(a, c);
                    same_integer(b, d);
                }
                _ => assert_eq!(left, right),
            }
        }
        fn same_domain(left: &Proposition, right: &Proposition) {
            match (left, right) {
                (Proposition::And(a, b), Proposition::And(c, d)) => {
                    same_domain(a, c);
                    same_domain(b, d);
                }
                (Proposition::ConditionIs(a, av), Proposition::ConditionIs(b, bv)) => {
                    assert_eq!(av, bv);
                    use crate::kernel::IntegerComparisonOperator as Op;
                    if let (
                        Some((op @ (Op::LessEqual | Op::GreaterEqual), [a, b], _)),
                        Some((other, [c, d], _)),
                    ) = (
                        left.written_integer_comparison(),
                        right.written_integer_comparison(),
                    ) && op == other
                    {
                        same_integer(&a, &c);
                        same_integer(&b, &d);
                    } else {
                        assert_eq!(a, b);
                    }
                }
                _ => assert_eq!(left, right),
            }
        }
        for format in [MachineIntegerType::Int32, MachineIntegerType::Int64] {
            let opaque = OldMachineTerm::bool_cast_stored(
                format,
                StoredConditionTerm::signed_less_than(
                    OldMachineTerm::var(Variable(990020)),
                    OldMachineTerm::constant(0),
                ),
            );
            let leaf = || Box::new(SpecExpression::value(wrap(format, opaque.clone())));
            let expression =
                SpecExpression::Multiply(Box::new(SpecExpression::Add(leaf(), leaf())), leaf());
            let exports = KernelTermExport::machine_export_count();
            let mut execution = ExecutionBudget::new();
            let prepared = prepare(&expression, &mut SpecEvaluation::logical(&mut execution))
                .unwrap()
                .unwrap();
            assert_eq!(prepared.obligations.len(), 2);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            let shared = evaluate(&expression, false);
            let legacy = evaluate(&expression, true);
            assert_eq!(shared.len(), legacy.len());
            assert_eq!(shared[0].value, legacy[0].value);
            assert_eq!(shared[0].facts, legacy[0].facts);
            assert_eq!(shared[0].obligations.len(), legacy[0].obligations.len());
            for (a, b) in shared[0].obligations.iter().zip(&legacy[0].obligations) {
                same_domain(a.proposition(), b.proposition());
                assert_eq!(a.evaluation_domain, b.evaluation_domain);
                assert_eq!(a.assumable, b.assumable);
            }
        }
    }

    #[test]
    fn shared_signed_domains_retain_held_resource_metadata() {
        let operand = || {
            Box::new(SpecExpression::value(ProgramValue::Int32(
                OldMachineTerm::var(Variable(990005)),
            )))
        };
        let expression = SpecExpression::Add(operand(), operand());
        for held in [false, true] {
            let assumptions = if held {
                PureFactContext::new().assume_held_resource_domains()
            } else {
                PureFactContext::new()
            };
            let shared = evaluate_with_assumptions(&expression, false, &assumptions);
            let legacy = evaluate_with_assumptions(&expression, true, &assumptions);
            assert_eq!(shared, legacy);
            assert_eq!(shared[0].obligations.len(), 1);
            // ProofObligation equality deliberately ignores this metadata.
            for path in [&shared[0], &legacy[0]] {
                assert!(path.obligations[0].evaluation_domain);
                assert_eq!(path.obligations[0].assumable, held);
            }
        }
    }

    #[test]
    fn unsigned_producers_preserve_exact_words_and_wrapping_results() {
        for format in [MachineIntegerType::UInt32, MachineIntegerType::UInt64] {
            let wrap = |bits| {
                if format == MachineIntegerType::UInt32 {
                    ProgramValue::UInt32(bits)
                } else {
                    ProgramValue::UInt64(bits)
                }
            };
            let one = if format == MachineIntegerType::UInt32 {
                OldMachineTerm::constant(1)
            } else {
                OldMachineTerm::uint64_constant(1)
            };
            let maximum = if format == MachineIntegerType::UInt32 {
                OldMachineTerm::constant(u32::MAX)
            } else {
                OldMachineTerm::uint64_constant(u64::MAX)
            };
            for left in [OldMachineTerm::var(Variable(990001)), maximum] {
                for operator in [
                    MachineBinaryOp::Add,
                    MachineBinaryOp::Subtract,
                    MachineBinaryOp::Multiply,
                ] {
                    let a = Box::new(SpecExpression::value(wrap(left.clone())));
                    let b = Box::new(SpecExpression::value(wrap(one.clone())));
                    let expression = match operator {
                        MachineBinaryOp::Add => SpecExpression::Add(a, b),
                        MachineBinaryOp::Subtract => SpecExpression::Subtract(a, b),
                        _ => SpecExpression::Multiply(a, b),
                    };
                    assert_eq!(evaluate(&expression, false), evaluate(&expression, true));
                    assert!(evaluate(&expression, false)[0].obligations.is_empty());
                }
            }
        }
    }

    #[test]
    fn result_observations_preserve_opaque_native_identity() {
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
            let leaf = OldMachineTerm::opaque_conversion(
                "result_identity",
                OldMachineTerm::var(Variable(992220)),
            );
            let expression = SpecExpression::Subtract(
                Box::new(SpecExpression::value(wrap(format, leaf))),
                Box::new(SpecExpression::value(wrap(
                    format,
                    crate::kernel::machine_integer::range::constant_word(format, &1.into())
                        .unwrap(),
                ))),
            );
            let mut execution = ExecutionBudget::new();
            let prepared = prepare(&expression, &mut SpecEvaluation::logical(&mut execution))
                .unwrap()
                .unwrap();
            assert!(prepared.value.has_opaque_observation_boundary());
            let result = SpecValue::Shared(prepared.value);
            let legacy = evaluate(&expression, true).remove(0).value;
            assert_eq!(result.observe(), legacy.observe());
        }
    }

    #[test]
    fn opaque_observation_identity_survives_source_drop_and_distinguishes_payloads() {
        let _session = crate::kernel::VerificationSession::enter();
        let make = |id| {
            let format = MachineIntegerType::UInt64;
            let leaf = OldMachineTerm::opaque_conversion(
                "observation_owner",
                OldMachineTerm::var(Variable(id)),
            );
            SpecValue::Shared(KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Subtract,
                [
                    KernelTerm::retained_native_machine_operand(format, &leaf),
                    KernelTerm::retained_native_machine_operand(
                        format,
                        &OldMachineTerm::uint64_constant(1),
                    ),
                ],
            ))
        };
        let exports = KernelTermExport::machine_export_count();
        let observation = make(992250).observe().unwrap();
        assert_eq!(Some(observation.clone()), make(992250).observe());
        assert_ne!(Some(observation), make(992251).observe());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn deferred_requirements_preserve_results_domains_and_order() {
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let operand = |id| {
                Box::new(SpecExpression::Requires {
                    requirement: Box::new(SpecProposition::Comparison {
                        left: SpecExpression::value(wrap(
                            format,
                            OldMachineTerm::var(Variable(id)),
                        )),
                        operator: ComparisonOperator::NotEqual,
                        right: SpecExpression::value(wrap(
                            format,
                            crate::kernel::machine_integer::range::constant_word(format, &0.into())
                                .unwrap(),
                        )),
                    }),
                    value: Box::new(SpecExpression::value(wrap(
                        format,
                        OldMachineTerm::var(Variable(id)),
                    ))),
                })
            };
            for op in [
                MachineBinaryOp::Add,
                MachineBinaryOp::Subtract,
                MachineBinaryOp::Multiply,
                MachineBinaryOp::Divide,
                MachineBinaryOp::Remainder,
                MachineBinaryOp::ShiftLeft,
                MachineBinaryOp::ShiftRight,
            ] {
                let a = operand(992210);
                let b = operand(992211);
                let expression = match op {
                    MachineBinaryOp::Add => SpecExpression::Add(a, b),
                    MachineBinaryOp::Subtract => SpecExpression::Subtract(a, b),
                    MachineBinaryOp::Multiply => SpecExpression::Multiply(a, b),
                    MachineBinaryOp::Divide => SpecExpression::Divide(a, b),
                    MachineBinaryOp::Remainder => SpecExpression::Remainder(a, b),
                    MachineBinaryOp::ShiftLeft => SpecExpression::ShiftLeft(a, b),
                    MachineBinaryOp::ShiftRight => SpecExpression::ShiftRight(a, b),
                    _ => unreachable!(),
                };
                for held in [false, true] {
                    let assumptions = if held {
                        PureFactContext::new().assume_held_resource_domains()
                    } else {
                        PureFactContext::new()
                    };
                    let mut execution = ExecutionBudget::new();
                    let exports = KernelTermExport::machine_export_count();
                    let paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
                        SpecScope::unbound(&ExecutionState::new(), None),
                        &expression,
                        &assumptions,
                        &mut SpecEvaluation::logical(&mut execution),
                    )
                    .unwrap();
                    assert_eq!(paths.len(), 1);
                    assert!(matches!(paths[0].value, SpecValue::Shared(_)));
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                    let legacy = evaluate_with_assumptions(&expression, true, &assumptions);
                    let mut paths = native_results(paths);
                    let mut legacy = legacy;
                    for path in paths.iter_mut().chain(&mut legacy) {
                        for obligation in &mut path.obligations {
                            obligation.proposition = boxed_domain(obligation.proposition());
                        }
                    }
                    assert_eq!(paths, legacy, "{format:?} {op:?}, held={held}");
                    assert!(paths[0].obligations.len() >= 2);
                    for (a, b) in paths[0].obligations.iter().zip(&legacy[0].obligations) {
                        assert_eq!(a.evaluation_domain, b.evaluation_domain);
                        assert_eq!(a.assumable, b.assumable);
                    }
                }
            }
        }
    }

    #[test]
    fn partial_and_deferred_arithmetic_keeps_its_obligations() {
        let signed = || {
            Box::new(SpecExpression::value(ProgramValue::Int32(
                OldMachineTerm::var(Variable(990002)),
            )))
        };
        let unsigned = || {
            Box::new(SpecExpression::value(ProgramValue::UInt64(
                OldMachineTerm::var(Variable(990003)),
            )))
        };
        for expression in [
            SpecExpression::Add(signed(), signed()),
            SpecExpression::Add(Box::new(SpecExpression::Add(signed(), signed())), signed()),
            SpecExpression::Divide(unsigned(), unsigned()),
            SpecExpression::ShiftLeft(unsigned(), unsigned()),
            SpecExpression::Multiply(unsigned(), signed()),
        ] {
            assert_eq!(evaluate(&expression, false), evaluate(&expression, true));
        }
        let signed_sum = SpecExpression::Add(signed(), signed());
        assert!(!evaluate(&signed_sum, false)[0].obligations.is_empty());
        let zero = || {
            Box::new(SpecExpression::value(ProgramValue::UInt64(
                OldMachineTerm::uint64_constant(0),
            )))
        };
        // A zero factor does not erase an inner shift's count domain. (A
        // quotient by zero would owe nothing: specification `/` is total.)
        let nested = SpecExpression::Multiply(
            zero(),
            Box::new(SpecExpression::ShiftLeft(unsigned(), unsigned())),
        );
        let paths = evaluate(&nested, false);
        assert_eq!(paths, evaluate(&nested, true));
        assert!(!paths[0].obligations.is_empty());
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/spec/shared_machine.rs");
}
