//! Execution arithmetic retains produced operands across expression paths.
//! Native operators remain explicit boundaries for unmigrated operations and
//! value families; they retain their original metadata and definedness.
use super::*;
use crate::kernel::execution_value::ExecutionValue;
type ExecutionValuePath = ExpressionPath<ExecutionValue>;
use crate::kernel::MachineBinaryOp as Op;

#[derive(Clone, Copy)]
enum Binary {
    Machine(Op),
    RustShift(Op),
    CShift(Op),
    Narrow(MachineIntegerType, Op),
    Comparison(ComparisonOperator),
    Equality(ComparisonOperator),
    SliceFromRawParts,
}

#[derive(Clone, Copy)]
enum OperandReading {
    Selected,
    Written,
    Numeric,
}

#[derive(Clone, Copy)]
struct ScalarPreparation {
    reading: OperandReading,
    operands_validated: bool,
}

thread_local! {
    static SCALAR_PREPARATION: std::cell::Cell<ScalarPreparation> =
        const { std::cell::Cell::new(ScalarPreparation {
            reading: OperandReading::Selected,
            operands_validated: false,
        }) };
}

struct ScalarPreparationScope(ScalarPreparation);

impl ScalarPreparationScope {
    fn enter(preparation: ScalarPreparation) -> Self {
        Self(SCALAR_PREPARATION.replace(preparation))
    }
}

impl Drop for ScalarPreparationScope {
    fn drop(&mut self) {
        SCALAR_PREPARATION.set(self.0);
    }
}

fn evaluate_arithmetic_operand(
    state: &ExecutionState,
    expression: &ProgramExpression,
    operation: Binary,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExecutionValuePath>> {
    if !retains_written_statement_domains(assumptions) {
        return evaluate_expression_value_paths(state, expression, assumptions, budget);
    }
    let reading = match operation {
        // Division and remainder already consume the numeric projection of
        // a complete pointer-sized word.
        Binary::Machine(Op::Divide | Op::Remainder) => OperandReading::Numeric,
        Binary::Machine(_) | Binary::CShift(_) | Binary::RustShift(_) => OperandReading::Written,
        _ => return evaluate_expression_value_paths(state, expression, assumptions, budget),
    };
    let _scope = ScalarPreparationScope::enter(ScalarPreparation {
        reading,
        ..SCALAR_PREPARATION.get()
    });
    evaluate_expression_value_paths(state, expression, assumptions, budget)
}

pub(in crate::kernel) fn evaluate_expression_value_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExecutionValuePath>> {
    match expression {
        ProgramExpression::FloatNegate(operand) => {
            budget.consume_expression_step()?;
            return float_negate_paths(state, operand, assumptions, budget);
        }
        ProgramExpression::SliceLength(slice) => {
            budget.consume_expression_step()?;
            let mut paths = evaluate_expression_value_paths(state, slice, assumptions, budget)?;
            for path in &mut paths {
                if let ExpressionOutcome::Value(value) = &path.outcome {
                    path.outcome = match value.slice_length() {
                        Some(count) => ExpressionOutcome::Value(count),
                        None => ExpressionOutcome::RuntimeError(RuntimeError::SliceTypeMismatch {
                            operation: "`.len()`",
                        }),
                    };
                }
            }
            budget.check_path_width(paths.len())?;
            return Ok(paths);
        }
        ProgramExpression::Value(value) if let Some(root) = value.producer_root() => {
            budget.consume_expression_step()?;
            budget.check_path_width(1)?;
            let value = ExecutionValue::Shared(root);
            let mut facts = ExecutionFacts::new();
            let outcome = if let Some((format, word)) = value.written_machine()
                && format.format().bits() == 128
                && !format.accepts_wide_operand(word.written_input_view())
            {
                ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch)
            } else {
                super::expression::add_retained_local_range_facts(&mut facts, assumptions, &value);
                ExpressionOutcome::Value(value)
            };
            return Ok(vec![ExecutionValuePath {
                outcome,
                facts,
                obligations: vec![],
            }]);
        }
        ProgramExpression::TypedLoad {
            pointer,
            value_type,
            ..
        } if let Some(element_type) = value_type.array_element_type() => {
            budget.consume_expression_step()?;
            return inline_array_address_paths(state, pointer, element_type, assumptions, budget);
        }
        ProgramExpression::TypedLoad {
            value_type:
                ProgramType::Bool
                | ProgramType::Int8
                | ProgramType::UInt8
                | ProgramType::Int16
                | ProgramType::UInt16
                | ProgramType::Int32
                | ProgramType::UInt32
                | ProgramType::Int64
                | ProgramType::UInt64
                | ProgramType::Float32
                | ProgramType::Float64,
            ..
        } => {
            budget.consume_expression_step()?;
            return super::expression::read_retained_lvalue_expression_paths(
                state,
                expression,
                assumptions,
                budget,
            );
        }
        ProgramExpression::Load(_) | ProgramExpression::Index(_, _) => {
            budget.consume_expression_step()?;
            let mut paths = super::expression::read_retained_lvalue_expression_paths(
                state,
                expression,
                assumptions,
                budget,
            )?;
            for path in &mut paths {
                let ExpressionOutcome::Value(value) = &path.outcome else {
                    continue;
                };
                let valid_carrier = match value {
                    ExecutionValue::Native(value) => {
                        super::expression::valid_expression_carrier(value)
                    }
                    ExecutionValue::Shared(_)
                        if matches!(
                            value.program_type(),
                            ProgramType::Int128 | ProgramType::UInt128
                        ) =>
                    {
                        value.written_machine().is_none_or(|(format, word)| {
                            format.accepts_wide_operand(word.written_input_view())
                        })
                    }
                    ExecutionValue::Shared(_) => true,
                };
                if !valid_carrier {
                    path.outcome = ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch);
                } else if let ExecutionValue::Native(value) = value {
                    crate::kernel::debug_assert_widths(
                        "an evaluated expression",
                        || crate::kernel::value_mismatch(value),
                        value,
                    );
                }
            }
            budget.check_path_width(paths.len())?;
            return Ok(paths);
        }
        ProgramExpression::EnumConstruct {
            enum_type,
            variant,
            fields,
        } => {
            budget.consume_expression_step()?;
            return super::expression::evaluate_program_enum_construct_paths(
                state,
                *enum_type,
                variant,
                fields,
                assumptions,
                budget,
            );
        }
        ProgramExpression::EnumField {
            value,
            variant,
            index,
        } => {
            budget.consume_expression_step()?;
            return super::expression::evaluate_program_enum_field_paths(
                state,
                value,
                variant,
                *index,
                assumptions,
                budget,
            );
        }
        _ => {}
    }
    if let ProgramExpression::Cast {
        expression: operation,
        target_type,
        integer_mode: IntegerCastMode::NarrowArithmetic,
        ..
    } = expression
        && let ProgramExpression::BitwiseNot(operand) = operation.as_ref()
    {
        budget.consume_expression_step()?;
        let format = MachineIntegerType::from_program_type(*target_type);
        let mut paths = evaluate_expression_value_paths(state, operand, assumptions, budget)?;
        for path in &mut paths {
            if let ExpressionOutcome::Value(value) = &path.outcome {
                path.outcome = match format
                    .and_then(|format| crate::kernel::spec::execution_narrow_not(format, value))
                {
                    Some(root) => ExpressionOutcome::Value(root.into()),
                    None => ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
                };
            }
        }
        budget.check_path_width(paths.len())?;
        return Ok(paths);
    }
    if let ProgramExpression::BitwiseNot(operand) = expression {
        budget.consume_expression_step()?;
        let mut paths = Vec::new();
        for mut path in evaluate_expression_value_paths(state, operand, assumptions, budget)? {
            if let ExpressionOutcome::Value(value) = &path.outcome {
                // C complements the promoted truth of a Bool match.
                let promoted = value
                    .shared()
                    .and_then(KernelTerm::boolean_match_truth)
                    .map(|truth| {
                        ExecutionValue::Shared(KernelTerm::boolean_cast(
                            MachineIntegerType::Int32,
                            truth,
                        ))
                    });
                if let Some(root) =
                    crate::kernel::spec::bitwise_not(promoted.as_ref().unwrap_or(value), None)
                {
                    path.outcome = ExpressionOutcome::Value(root.into());
                } else {
                    let native = value.clone().into_native();
                    paths.extend(
                        apply_program_bitwise_not(native, path.facts, path.obligations)
                            .into_iter()
                            .map(ExecutionValuePath::from),
                    );
                    continue;
                }
            }
            paths.push(path);
        }
        budget.check_path_width(paths.len())?;
        return Ok(paths);
    }
    if let ProgramExpression::StringLiteral(identity) = expression {
        budget.consume_expression_step()?;
        budget.check_path_width(1)?;
        return Ok(vec![ExpressionPath {
            outcome: state
                .literal_values
                .get(identity)
                .map(|value| ExpressionOutcome::Value(value.clone().into_value()))
                .unwrap_or_else(|| {
                    ExpressionOutcome::RuntimeError(RuntimeError::UnboundVariable(
                        identity.to_string(),
                    ))
                }),
            facts: ExecutionFacts::new(),
            obligations: vec![],
        }]);
    }
    if let ProgramExpression::StepResult { step, .. } = expression
        && let Some(value) = state
            .step_results
            .as_ref()
            .and_then(|results| results.get(step))
        && value.shared().is_some()
    {
        budget.consume_expression_step()?;
        budget.check_path_width(1)?;
        return Ok(vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(value.clone().into_value()),
            facts: ExecutionFacts::new(),
            obligations: vec![],
        }]);
    }
    if let ProgramExpression::Variable(name) = expression
        && !state.locals.is_array_object(name)
        && !state.locals.is_aggregate_object(name)
        && !name
            .static_id()
            .and_then(|id| id.metadata())
            .is_some_and(|metadata| metadata.aggregate || metadata.array_shape.is_some())
        && !matches!(
            state.locals.object_type(name),
            Some(ProgramType::Int128 | ProgramType::UInt128)
        )
    {
        budget.consume_expression_step()?;
        return super::expression::read_retained_lvalue_expression_paths(
            state,
            expression,
            assumptions,
            budget,
        );
    }
    if let ProgramExpression::And(left, right) | ProgramExpression::Or(left, right) = expression
        && retains_written_statement_domains(assumptions)
    {
        let short_circuit = matches!(expression, ProgramExpression::Or(..));
        let literal = ProgramExpression::value(int32(u32::from(short_circuit)));
        let arms = if short_circuit {
            [&literal, right.as_ref()]
        } else {
            [right.as_ref(), &literal]
        };
        if let Some(paths) =
            prepare_scalar_conditional_paths(state, left, arms, true, assumptions, budget)?
        {
            budget.consume_expression_step()?;
            return Ok(paths);
        }
    }
    if let ProgramExpression::Ternary {
        condition,
        then_branch,
        else_branch,
    } = expression
    {
        budget.consume_expression_step()?;
        return conditional_paths(
            state,
            condition,
            then_branch,
            else_branch,
            assumptions,
            budget,
        );
    }
    if let ProgramExpression::PointerOffsetBytes { pointer, bytes } = expression {
        budget.consume_expression_step()?;
        let mut paths = Vec::new();
        for mut path in evaluate_expression_value_paths(state, pointer, assumptions, budget)? {
            let ExpressionOutcome::Value(value) = &path.outcome else {
                paths.push(path);
                continue;
            };
            let Some(pointer) = value.pointer() else {
                path.outcome = ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch);
                paths.push(path);
                continue;
            };
            let pointer = pointer.clone();
            let operands = [
                value.common_operand(),
                KernelTerm::retained_native_machine_operand(
                    MachineIntegerType::UInt64,
                    &bytes.term(),
                ),
            ];
            paths.extend(
                super::operators::pointer_offset_by_bytes_paths(
                    state,
                    pointer,
                    *bytes,
                    path.facts,
                    path.obligations,
                    assumptions,
                )
                .into_iter()
                .map(|path| retain_pointer_arithmetic_path(path, Op::Add, 1, &operands)),
            );
        }
        budget.check_path_width(paths.len())?;
        return Ok(paths);
    }
    if let ProgramExpression::Cast {
        expression: operand,
        target_type,
        integer_mode,
        pointee_struct_size,
        explicit_qualification,
        ..
    } = expression
        && MachineIntegerType::from_program_type(*target_type)
            .is_some_and(|format| format.format().bits() <= 64)
        && matches!(
            integer_mode,
            IntegerCastMode::Modulo
                | IntegerCastMode::Standard
                | IntegerCastMode::CConversion
                | IntegerCastMode::ResultConversion
                | IntegerCastMode::UInt64BitsToInt64
        )
    {
        budget.consume_expression_step()?;
        let paths = super::expression::evaluate_cast_value_paths(
            state,
            operand,
            *target_type,
            *integer_mode,
            *pointee_struct_size,
            *explicit_qualification,
            assumptions,
            budget,
        )?;
        return Ok(paths
            .into_iter()
            .map(|path| {
                path.map_value(|value| match value {
                    ExecutionValue::Native(native) => ExecutionValue::retain_formed_pointer(native),
                    shared => shared,
                })
            })
            .collect());
    }
    let narrow = if let ProgramExpression::Cast {
        expression,
        target_type,
        integer_mode: IntegerCastMode::NarrowArithmetic,
        ..
    } = expression
    {
        MachineIntegerType::from_program_type(*target_type)
            .filter(|format| super::operators::is_narrow_format(*format))
            .and_then(|format| {
                let (op, left, right) = match expression.as_ref() {
                    ProgramExpression::Add(a, b) => (Op::Add, a, b),
                    ProgramExpression::Subtract(a, b) => (Op::Subtract, a, b),
                    ProgramExpression::Multiply(a, b) => (Op::Multiply, a, b),
                    ProgramExpression::BitwiseAnd(a, b) => (Op::BitwiseAnd, a, b),
                    ProgramExpression::BitwiseOr(a, b) => (Op::BitwiseOr, a, b),
                    ProgramExpression::BitwiseXor(a, b) => (Op::BitwiseXor, a, b),
                    ProgramExpression::ShiftLeft(a, b) => (Op::ShiftLeft, a, b),
                    _ => return None,
                };
                Some((Binary::Narrow(format, op), left, right))
            })
    } else {
        None
    };
    let zero = matches!(expression, ProgramExpression::Negate(_))
        .then(|| Box::new(ProgramExpression::value(int32(0))));
    let (operation, left, right) = if let Some(narrow) = narrow {
        narrow
    } else {
        match expression {
            ProgramExpression::SliceFromRawParts { data, count } => {
                (Binary::SliceFromRawParts, data, count)
            }
            ProgramExpression::ShiftLeft(left, right) => {
                (Binary::CShift(Op::ShiftLeft), left, right)
            }
            ProgramExpression::ShiftRight(left, right) => {
                (Binary::CShift(Op::ShiftRight), left, right)
            }
            ProgramExpression::RustShiftLeft(left, right) => {
                (Binary::RustShift(Op::ShiftLeft), left, right)
            }
            ProgramExpression::RustShiftRight(left, right) => {
                (Binary::RustShift(Op::ShiftRight), left, right)
            }
            ProgramExpression::Add(left, right) => (Binary::Machine(Op::Add), left, right),
            ProgramExpression::Negate(right) => {
                (Binary::Machine(Op::Subtract), zero.as_ref().unwrap(), right)
            }
            ProgramExpression::Subtract(left, right) => {
                (Binary::Machine(Op::Subtract), left, right)
            }
            ProgramExpression::Multiply(left, right) => {
                (Binary::Machine(Op::Multiply), left, right)
            }
            ProgramExpression::Divide(left, right) => (Binary::Machine(Op::Divide), left, right),
            ProgramExpression::Remainder(left, right) => {
                (Binary::Machine(Op::Remainder), left, right)
            }
            ProgramExpression::BitwiseAnd(left, right) => {
                (Binary::Machine(Op::BitwiseAnd), left, right)
            }
            ProgramExpression::BitwiseOr(left, right) => {
                (Binary::Machine(Op::BitwiseOr), left, right)
            }
            ProgramExpression::BitwiseXor(left, right) => {
                (Binary::Machine(Op::BitwiseXor), left, right)
            }
            ProgramExpression::LessThan(left, right) => (
                Binary::Comparison(ComparisonOperator::LessThan),
                left,
                right,
            ),
            ProgramExpression::LessEqual(left, right) => (
                Binary::Comparison(ComparisonOperator::LessEqual),
                left,
                right,
            ),
            ProgramExpression::GreaterThan(left, right) => (
                Binary::Comparison(ComparisonOperator::GreaterThan),
                left,
                right,
            ),
            ProgramExpression::GreaterEqual(left, right) => (
                Binary::Comparison(ComparisonOperator::GreaterEqual),
                left,
                right,
            ),
            ProgramExpression::Equal(left, right) => {
                (Binary::Equality(ComparisonOperator::Equal), left, right)
            }
            ProgramExpression::NotEqual(left, right) => {
                (Binary::Equality(ComparisonOperator::NotEqual), left, right)
            }
            _ => {
                return Ok(super::expression::evaluate_native_expression_paths(
                    state,
                    expression,
                    assumptions,
                    budget,
                )?
                .into_iter()
                .map(|path| {
                    if expression.pointer_literal().is_some()
                        || matches!(
                            expression,
                            ProgramExpression::Variable(_)
                                | ProgramExpression::FunctionAddress(_)
                                | ProgramExpression::AddressOf(_)
                                | ProgramExpression::CheckedObjectAddress(_)
                                | ProgramExpression::Subobject { .. }
                                | ProgramExpression::Cast { .. }
                        )
                    {
                        path.map_value(ExecutionValue::retain_formed_pointer)
                    } else {
                        path.into()
                    }
                })
                .collect());
            }
        }
    };
    evaluate_binary_paths(
        state,
        expression,
        operation,
        [left, right],
        PointerResultUse::Value,
        assumptions,
        budget,
    )
}

/// Inline array fields decay to a pointer to their first element in an
/// expression context. Retag the address without rebuilding its producer.
pub(super) fn inline_array_address_paths(
    state: &ExecutionState,
    pointer: &ProgramExpression,
    element_type: ProgramType,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExecutionValuePath>> {
    let pointer_type = ProgramType::pointer_to(element_type)
        .expect("supported array field has an element pointer type");
    let mut paths = evaluate_expression_value_paths(state, pointer, assumptions, budget)?;
    for path in &mut paths {
        if let ExpressionOutcome::Value(value) = &mut path.outcome
            && value.program_type().is_pointer()
        {
            *value = if let Some(KernelTermNode::PointerRead {
                value: pointer,
                point,
                address,
            }) = value.shared().map(KernelTerm::node)
            {
                KernelTerm::shared_pointer_read(
                    pointer.with_binding_type(pointer_type),
                    point.clone(),
                    address.clone(),
                )
                .into()
            } else {
                value.clone().with_pointer_binding(pointer_type)
            };
        }
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

#[derive(Clone, Copy)]
pub(super) enum PointerResultUse {
    Value,
    Access,
    IndexedRead,
    IndexedWrite,
}

/// The outer addition supplies the address of a dereference. A written
/// access condition uses the strict upper bound of the addressed element.
pub(super) fn evaluate_access_address_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    result_use: PointerResultUse,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExecutionValuePath>> {
    if retains_written_statement_domains(assumptions)
        && let ProgramExpression::Add(left, right) = expression
    {
        return evaluate_binary_paths(
            state,
            expression,
            Binary::Machine(Op::Add),
            [left, right],
            result_use,
            assumptions,
            budget,
        );
    }
    evaluate_expression_value_paths(state, expression, assumptions, budget)
}

pub(super) fn evaluate_index_address_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    operands: [&ProgramExpression; 2],
    result_use: PointerResultUse,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    Ok(evaluate_binary_paths(
        state,
        expression,
        Binary::Machine(Op::Add),
        operands,
        result_use,
        assumptions,
        budget,
    )?
    .into_iter()
    .map(ExecutionValuePath::into_native)
    .collect())
}

fn evaluate_binary_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    operation: Binary,
    [left, right]: [&ProgramExpression; 2],
    pointer_result_use: PointerResultUse,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExecutionValuePath>> {
    budget.consume_expression_step()?;
    let (left_step_width, right_step_width) = if matches!(
        operation,
        Binary::Machine(Op::Add | Op::Subtract) | Binary::Comparison(_)
    ) {
        (
            program_expression_pointer_step_width(state, left),
            program_expression_pointer_step_width(state, right),
        )
    } else {
        (None, None)
    };
    let mut paths = Vec::new();
    for mut left_path in evaluate_arithmetic_operand(state, left, operation, assumptions, budget)? {
        refuse_freed_pointer(state, &mut left_path, assumptions);
        let ExpressionOutcome::Value(left_value) = left_path.outcome else {
            paths.push(left_path);
            continue;
        };
        let right_assumptions =
            assumptions_with_path_context(assumptions, &left_path.facts, &left_path.obligations);
        for mut right_path in
            evaluate_arithmetic_operand(state, right, operation, &right_assumptions, budget)?
        {
            // Match the native binary evaluator: pointer validity uses the
            // incoming context, while the right expression sees left debts.
            refuse_freed_pointer(state, &mut right_path, assumptions);
            let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations(
                &left_path.facts,
                &left_path.obligations,
                &right_path.facts,
                &right_path.obligations,
                assumptions,
            ) else {
                continue;
            };
            let ExpressionOutcome::Value(right_value) = right_path.outcome else {
                paths.push(ExecutionValuePath {
                    facts,
                    obligations,
                    ..right_path
                });
                continue;
            };
            if let Binary::SliceFromRawParts = operation {
                paths.push(ExecutionValuePath {
                    outcome: slice_from_raw_parts(&left_value, right_value),
                    facts,
                    obligations,
                });
                continue;
            }
            if let Binary::CShift(op) = operation {
                let left_value =
                    promoted_bool_operand(&left_value).unwrap_or_else(|| left_value.clone());
                let right_value = promoted_bool_operand(&right_value).unwrap_or(right_value);
                let operands = left_value.machine().zip(right_value.machine()).and_then(
                    |((left_format, left), (right_format, right))| {
                        crate::kernel::spec::ShiftOperands::new(
                            left_format,
                            left,
                            right_format,
                            right,
                        )
                    },
                );
                if let Some(operands) = operands {
                    paths.extend(
                        c_shift_paths(op, operands, facts, obligations, assumptions)
                            .into_iter()
                            .map(|path| path.map_value(ExecutionValue::from)),
                    );
                } else {
                    let apply = if op == Op::ShiftLeft {
                        apply_program_shift_left
                    } else {
                        apply_program_shift_right
                    };
                    paths.extend(
                        apply(
                            left_value.clone().into_native(),
                            right_value.into_native(),
                            facts,
                            obligations,
                            assumptions,
                        )
                        .into_iter()
                        .map(ExecutionValuePath::from),
                    );
                }
                continue;
            }
            if let Binary::RustShift(op) = operation {
                if let Some((root, required)) =
                    crate::kernel::spec::execution_rust_shift(op, &left_value, &right_value)
                {
                    let mut obligations = obligations;
                    if retains_written_statement_domains(assumptions) {
                        obligations.extend(
                            required
                                .into_iter()
                                .map(|obligation| obligation.with_statement_entry_required(true)),
                        );
                    } else {
                        let context = assumptions_with_path_context(assumptions, &facts, &[]);
                        obligations.extend(required.into_iter().filter(|obligation| {
                            !crate::kernel::reasoning::path_facts::required_obligation_is_exactly_discharged(
                                &context, obligation.proposition(),
                            )
                        }));
                    }
                    paths.push(ExecutionValuePath {
                        outcome: ExpressionOutcome::Value(root.into()),
                        facts,
                        obligations,
                    });
                } else {
                    let apply = if op == Op::ShiftLeft {
                        apply_rust_shift_left
                    } else {
                        apply_rust_shift_right
                    };
                    paths.extend(
                        apply(
                            left_value.clone().into_native(),
                            right_value.into_native(),
                            facts,
                            obligations,
                            assumptions,
                        )
                        .into_iter()
                        .map(ExecutionValuePath::from),
                    );
                }
                continue;
            }
            if let Binary::Narrow(format, op) = operation {
                let outcome = crate::kernel::spec::execution_narrow_binary(
                    format,
                    op,
                    &left_value,
                    &right_value,
                )
                .map(|value| ExpressionOutcome::Value(value.into()))
                .unwrap_or(ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch));
                paths.push(ExecutionValuePath {
                    outcome,
                    facts,
                    obligations,
                });
                continue;
            }
            if let Binary::Comparison(operator) | Binary::Equality(operator) = operation {
                if let Some((_, operands)) = retained_wide_operands(&left_value, &right_value) {
                    paths.extend(
                        super::operators::apply_wide_integer_comparison(
                            operator,
                            operands,
                            facts,
                            obligations,
                            assumptions,
                        )
                        .into_iter()
                        .map(ExecutionValuePath::from),
                    );
                    continue;
                }
                let equality = matches!(operation, Binary::Equality(_));
                let condition = if equality {
                    retained_match_equality(&left_value, &right_value)
                } else {
                    retained_comparison(operator, &left_value, &right_value)
                };
                let facts = match condition {
                    Some(_) => facts,
                    None => match retained_float_comparison(
                        operator,
                        &left_value,
                        &right_value,
                        facts,
                        &obligations,
                        assumptions,
                    ) {
                        Ok(float_paths) => {
                            paths.extend(float_paths);
                            continue;
                        }
                        Err(facts) => match retained_promoted_integer_comparison(
                            operator,
                            &left_value,
                            &right_value,
                            facts,
                            &obligations,
                            assumptions,
                        ) {
                            Ok(integer_paths) => {
                                paths.extend(integer_paths);
                                continue;
                            }
                            Err(facts) => facts,
                        },
                    },
                };
                let native_paths = if let Some(condition) = condition {
                    condition_as_program_int32_paths_valued(
                        condition,
                        facts,
                        obligations,
                        assumptions,
                        operator == ComparisonOperator::NotEqual,
                    )
                } else if equality {
                    super::operators::apply_program_equality(
                        state,
                        operator,
                        left_value.clone().into_native(),
                        right_value.into_native(),
                        facts,
                        obligations,
                        assumptions,
                    )
                } else {
                    super::operators::apply_program_comparison(
                        state,
                        operator,
                        left_value.clone().into_native(),
                        right_value.into_native(),
                        left_step_width,
                        right_step_width,
                        facts,
                        obligations,
                        assumptions,
                    )
                };
                paths.extend(native_paths.into_iter().map(ExecutionValuePath::from));
                continue;
            }
            let Binary::Machine(op) = operation else {
                unreachable!()
            };
            apply_retained_machine_operator(
                state,
                expression,
                op,
                left_step_width,
                right_step_width,
                pointer_result_use,
                &left_value,
                right_value,
                facts,
                obligations,
                assumptions,
                &mut paths,
            );
        }
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

// The operands have already been evaluated. Keep their operator's temporary
// values off the recursive expression stack.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn apply_retained_machine_operator(
    state: &ExecutionState,
    expression: &ProgramExpression,
    op: Op,
    left_step_width: Option<u32>,
    right_step_width: Option<u32>,
    pointer_result_use: PointerResultUse,
    left_value: &ExecutionValue,
    right_value: ExecutionValue,
    mut facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    paths: &mut Vec<ExecutionValuePath>,
) {
    if matches!(expression, ProgramExpression::Negate(_))
        && let Some(operand) = right_value.float()
    {
        paths.push(ExecutionValuePath {
            outcome: ExpressionOutcome::Value(operand.evaluated_negate().into()),
            facts,
            obligations,
        });
        return;
    }
    if op == Op::Multiply
        && (left_value.program_type() == ProgramType::Int128
            || right_value.program_type() == ProgramType::Int128)
        && (matches!(left_value, ExecutionValue::Shared(_))
            || matches!(&right_value, ExecutionValue::Shared(_)))
        && let Some(operands) = wide_execution_operand(left_value)
            .zip(wide_execution_operand(&right_value))
            .and_then(|(left, right)| {
                super::operators::retained_wide_multiply_operands(left, right)
            })
    {
        paths.extend(super::operators::apply_retained_wide_multiply(
            operands,
            facts,
            obligations,
            assumptions,
        ));
        return;
    }
    if matches!(op, Op::Divide | Op::Remainder)
        && let Some((destination, operands)) = retained_wide_operands(left_value, &right_value)
    {
        paths.extend(super::operators::apply_retained_wide_division_like(
            destination,
            operands,
            facts,
            obligations,
            assumptions,
            op == Op::Remainder,
        ));
        return;
    }
    let operands = [left_value, &right_value];
    let boolean_casts = if matches!(op, Op::BitwiseAnd | Op::BitwiseOr | Op::BitwiseXor)
        && operands.iter().any(|value| {
            value.program_type() == ProgramType::Bool
                && value
                    .shared()
                    .is_some_and(|root| matches!(root.node(), KernelTermNode::Match(_)))
        })
        && operands.iter().all(|value| {
            value.program_type() == ProgramType::Bool
                || value
                    .machine()
                    .is_some_and(|(format, _)| format.format().bits() <= 64)
        }) {
        operands.map(|value| {
            value.boolean().map(|truth| {
                ExecutionValue::Shared(KernelTerm::boolean_cast(MachineIntegerType::Int32, truth))
            })
        })
    } else {
        [None, None]
    };
    let [left_word, right_word] =
        std::array::from_fn(|index| boolean_casts[index].as_ref().unwrap_or(operands[index]));
    let promoted = left_word
        .machine()
        .zip(right_word.machine())
        .and_then(|(left, right)| {
            if left.0 == right.0 && left.0.format().bits() >= 32 {
                return None;
            }
            let (_, operands) = crate::kernel::spec::promoted_machine_operands(left, right)?;
            Some(operands.map(|root| retain_read_for_signed_widening(root).into()))
        });
    let [a, b] = promoted
        .as_ref()
        .map(|pair| pair.each_ref())
        .unwrap_or([left_word, right_word]);
    if let Some(value) = retained_binary(op, a, b) {
        if matches!(op, Op::Divide | Op::Remainder)
            && let Some((format, left)) = a.machine()
        {
            paths.extend(super::operators::division_domains::retained_paths(
                format,
                [left, b.machine().expect("machine divisor").1],
                value,
                facts,
                obligations,
                assumptions,
            ));
            return;
        }
        if let Some(format @ (MachineIntegerType::Int32 | MachineIntegerType::Int64)) =
            MachineIntegerType::from_program_type(value.program_type())
            && let Some(operation) = match op {
                Op::Add => Some(OverflowOperation::Add),
                Op::Subtract => Some(OverflowOperation::Subtract),
                Op::Multiply => Some(OverflowOperation::Multiply),
                _ => None,
            }
        {
            let operands = [a, b].map(|value| value.machine().expect("signed word").1);
            if let Some(requirement) = super::operators::retained_signed_arithmetic_requirement(
                format,
                op,
                operands,
                assumptions,
            ) {
                let mut obligations = obligations;
                obligations.push(requirement);
                paths.push(ExecutionValuePath {
                    outcome: ExpressionOutcome::Value(value),
                    facts,
                    obligations,
                });
                return;
            }
            let overflow = match (format, op) {
                (MachineIntegerType::Int32, Op::Add) => {
                    let terms = operands.map(|word| {
                        assumptions.simplify_machine_operand_under_assumptions(word, format)
                    });
                    StoredConditionTerm::machine_overflows_views(
                        format,
                        operation,
                        terms.each_ref().map(|term| term.operand_view()),
                    )
                }
                (MachineIntegerType::Int32, Op::Multiply) => {
                    let terms = operands.map(|word| {
                        let term = word.retain(format);
                        crate::kernel::memory_history::normalize_exact_machine_operand(
                            &term,
                            assumptions,
                        )
                        .unwrap_or_else(|| {
                            crate::kernel::SharedMachineIntegerTerm::intern(
                                format,
                                crate::kernel::memory_history::normalize_exact_memory_loads_in_bitvector(
                                    term.value(),
                                    assumptions,
                                ),
                            )
                        })
                    });
                    StoredConditionTerm::machine_overflows_views(
                        format,
                        operation,
                        terms.each_ref().map(|term| term.operand_view()),
                    )
                }
                _ => StoredConditionTerm::machine_overflows_views(format, operation, operands),
            };
            paths.extend(super::operators::split_on_undefined_behavior(
                overflow,
                UndefinedBehavior::SignedOverflow,
                facts,
                obligations,
                assumptions,
                |facts, obligations| {
                    vec![ExecutionValuePath {
                        outcome: ExpressionOutcome::Value(value),
                        facts,
                        obligations,
                    }]
                },
            ));
            return;
        }
        if op == Op::BitwiseAnd
            && let ExecutionValue::Shared(root) = &value
            && let Some(equation) = crate::kernel::spec::bitwise_tag_equation(root, assumptions)
        {
            facts.push(ExecutionPureFact::new(Proposition::condition_is(
                equation, true,
            )));
        }
        paths.push(ExecutionValuePath {
            outcome: ExpressionOutcome::Value(value),
            facts,
            obligations,
        });
        return;
    }
    // Preserve the exact produced operands before native formation
    // checking reads them. The result keeps that syntax independently
    // of its native address normalization and compatibility cache.
    let pointer_arithmetic = if matches!(op, Op::Add | Op::Subtract) {
        let width = match (left_value.pointer(), right_value.pointer()) {
            (Some(pointer), None) => {
                super::operators::pointer_value_step_width(pointer, left_step_width)
            }
            (None, Some(pointer)) if op == Op::Add => {
                super::operators::pointer_value_step_width(pointer, right_step_width)
            }
            _ => None,
        };
        width.map(|width| {
            (
                width,
                [left_value.common_operand(), right_value.common_operand()],
            )
        })
    } else {
        None
    };
    let mut obligations = obligations;
    let formation_context = if !matches!(pointer_result_use, PointerResultUse::Access)
        && retains_written_statement_domains(assumptions)
        && let Some((width, _)) = &pointer_arithmetic
    {
        retain_written_pointer_index_bounds(
            state,
            [left_value, &right_value],
            *width,
            op,
            pointer_result_use,
            assumptions,
            &mut obligations,
        )
    } else {
        None
    };
    let assumptions = formation_context.as_deref().unwrap_or(assumptions);
    if op == Op::Add
        && let Some((width, operands)) = &pointer_arithmetic
        && let Some((pointer, offset)) = [(left_value, &right_value), (&right_value, left_value)]
            .into_iter()
            .find_map(|(pointer, index)| {
                let (MachineIntegerType::UInt64, MachineOperandView::Shared(root)) =
                    index.machine()?
                else {
                    return None;
                };
                // A complete pointer word must use its provenance-aware path.
                if index.is_pointer_integer() || !root.has_machine_reads() {
                    return None;
                }
                Some((
                    pointer.pointer()?.clone(),
                    MachineOperandView::Shared(root)
                        .try_written_predicate_operand()
                        .ok()?
                        .into_owned(),
                ))
            })
    {
        paths.extend(
            super::operators::pointer_add_unsigned_word_paths(
                state,
                pointer,
                offset,
                *width,
                facts,
                obligations,
                assumptions,
            )
            .into_iter()
            .map(|path| retain_pointer_arithmetic_path(path, op, *width, operands)),
        );
        return;
    }
    if let Some((outcome, obligations)) =
        retained_mixed_float_binary(op, left_value, &right_value, &obligations, assumptions)
    {
        paths.push(ExecutionValuePath {
            outcome,
            facts,
            obligations,
        });
        return;
    }
    // Full ProgramValue payloads cross this boundary, including pointer
    // provenance and qualifications. No numeric projection is used.
    let left_value = left_value.clone().into_native();
    let right_value = right_value.into_native();
    let native = match op {
        Op::Add => apply_program_add(
            state,
            left_value,
            right_value,
            left_step_width,
            right_step_width,
            facts,
            obligations,
            assumptions,
        )
        .into_iter()
        .map(super::operators::fold_program_int32_constant_increment)
        .collect(),
        Op::Subtract => apply_program_subtract(
            state,
            left_value,
            right_value,
            left_step_width,
            right_step_width,
            facts,
            obligations,
            assumptions,
        ),
        Op::Multiply => {
            apply_program_multiply(left_value, right_value, facts, obligations, assumptions)
        }
        Op::Divide => {
            apply_program_divide(left_value, right_value, facts, obligations, assumptions)
        }
        Op::Remainder => {
            apply_program_remainder(left_value, right_value, facts, obligations, assumptions)
        }
        Op::BitwiseAnd | Op::BitwiseOr | Op::BitwiseXor => apply_program_bitwise_binary(
            left_value,
            right_value,
            facts,
            obligations,
            assumptions,
            match op {
                Op::BitwiseAnd => BitwiseOperation::And,
                Op::BitwiseOr => BitwiseOperation::Or,
                Op::BitwiseXor => BitwiseOperation::Xor,
                _ => unreachable!(),
            },
        ),
        _ => unreachable!(),
    };
    paths.extend(native.into_iter().map(|path| match &pointer_arithmetic {
        Some((width, operands)) => retain_pointer_arithmetic_path(path, op, *width, operands),
        None => path.into(),
    }));
}

/// C's usual arithmetic conversions (C11 6.3.1.8) for a float operand and an
/// integer or other-format float operand, applied to their retained roots:
/// the native evaluator's float coercion and operation, without exporting
/// either operand. Operands it does not cover, such as 128-bit integers and
/// pointer words, keep the native route.
fn retained_mixed_float_binary(
    op: Op,
    left: &ExecutionValue,
    right: &ExecutionValue,
    obligations: &[ProofObligation],
    assumptions: &PureFactContext,
) -> Option<(ExpressionOutcome<ExecutionValue>, Vec<ProofObligation>)> {
    let operator = match op {
        Op::Add => FloatBinaryOperator::Add,
        Op::Subtract => FloatBinaryOperator::Subtract,
        Op::Multiply => FloatBinaryOperator::Multiply,
        Op::Divide => FloatBinaryOperator::Divide,
        _ => return None,
    };
    let (left, right, target_type, obligations) =
        retained_float_operands(left, right, obligations, assumptions)?;
    let outcome = crate::kernel::FloatOperandView::from_value(&left)
        .filter(|left| left.format().program_type() == target_type)
        .zip(crate::kernel::FloatOperandView::from_value(&right))
        .and_then(|(left, right)| left.evaluated_binary(operator, right))
        .map(|root| ExpressionOutcome::Value(ExecutionValue::from(root)))
        .unwrap_or(ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch));
    Some((outcome, obligations))
}

/// A float comparison or equality with at least one float operand,
/// evaluated on retained operands. `None` leaves every other operand pair,
/// pointers, 128-bit integers and parameters among them, to the native
/// comparison.
fn retained_float_comparison(
    operator: ComparisonOperator,
    left: &ExecutionValue,
    right: &ExecutionValue,
    facts: ExecutionFacts,
    obligations: &[ProofObligation],
    assumptions: &PureFactContext,
) -> Result<Vec<ExecutionValuePath>, ExecutionFacts> {
    let Some((left, right, target_type, obligations)) =
        retained_float_operands(left, right, obligations, assumptions)
    else {
        return Err(facts);
    };
    Ok(super::operators::apply_program_float_comparison(
        left,
        right,
        target_type,
        operator,
        facts,
        obligations,
        assumptions,
    )
    .into_iter()
    .map(ExecutionValuePath::from)
    .collect())
}

/// An integer comparison or equality of two operands of at most 64 bits,
/// each converted to their usual arithmetic format with the retained
/// execution cast and compared as machine words of that format, as the
/// native comparison does. Every operand that is not such an integer is
/// left to the native comparison.
fn retained_promoted_integer_comparison(
    operator: ComparisonOperator,
    left: &ExecutionValue,
    right: &ExecutionValue,
    facts: ExecutionFacts,
    obligations: &[ProofObligation],
    assumptions: &PureFactContext,
) -> Result<Vec<ExecutionValuePath>, ExecutionFacts> {
    let Some((format, [left, right])) = promoted_integer_operands(left, right) else {
        return Err(facts);
    };
    let relation = match operator {
        ComparisonOperator::Equal | ComparisonOperator::NotEqual => CompareRelation::Equal,
        ComparisonOperator::LessThan => CompareRelation::LessThan,
        ComparisonOperator::LessEqual => CompareRelation::LessEqual,
        ComparisonOperator::GreaterThan => CompareRelation::GreaterThan,
        ComparisonOperator::GreaterEqual => CompareRelation::GreaterEqual,
    };
    let (Some((_, left)), Some((_, right))) = (left.machine(), right.machine()) else {
        return Err(facts);
    };
    let condition = StoredConditionTerm::machine_compare_views(format, relation, [left, right]);
    Ok(condition_as_program_int32_paths_valued(
        condition,
        facts,
        obligations.to_vec(),
        assumptions,
        operator == ComparisonOperator::NotEqual,
    )
    .into_iter()
    .map(ExecutionValuePath::from)
    .collect())
}

/// Two integer operands of at most 64 bits converted to their usual
/// arithmetic format, with that format.
fn promoted_integer_operands(
    left: &ExecutionValue,
    right: &ExecutionValue,
) -> Option<(MachineIntegerType, [ExecutionValue; 2])> {
    let format = |value: &ExecutionValue| {
        if value.is_pointer_integer() {
            return None;
        }
        let (format, _) = value.machine()?;
        (format.format().bits() <= 64).then_some(format)
    };
    let (left_format, right_format) = (format(left)?, format(right)?);
    let common = crate::kernel::machine_integer::conversion::usual_arithmetic_format(
        left_format,
        right_format,
    )?;
    let convert = |value: &ExecutionValue, format: MachineIntegerType| {
        if format == common {
            return Some(value.clone());
        }
        crate::kernel::spec::execution_machine_cast(
            value,
            common,
            crate::kernel::IntegerCastMode::Modulo,
        )
        .map(ExecutionValue::Shared)
    };
    Some((
        common,
        [convert(left, left_format)?, convert(right, right_format)?],
    ))
}

/// Both operands coerced to their common float type, when at least one is
/// a float and both are numeric values of at most 64 bits.
fn retained_float_operands(
    left: &ExecutionValue,
    right: &ExecutionValue,
    obligations: &[ProofObligation],
    assumptions: &PureFactContext,
) -> Option<(
    ProgramValue,
    ProgramValue,
    ProgramType,
    Vec<ProofObligation>,
)> {
    if left.float().is_none() && right.float().is_none() {
        return None;
    }
    let [left, right] = [left, right].map(retained_numeric_value);
    super::operators::coerce_program_float_operands(&left?, &right?, obligations, assumptions)
}

/// The numeric value a float or integer operand of at most 64 bits retains,
/// carried on its own root. A pointer word and a 128-bit integer have none.
fn retained_numeric_value(value: &ExecutionValue) -> Option<ProgramValue> {
    let root = match value {
        ExecutionValue::Native(value) => {
            return matches!(
                value,
                ProgramValue::Bool(_)
                    | ProgramValue::Float32(_)
                    | ProgramValue::Float64(_)
                    | crate::kernel::integer64_c_value!(_)
            )
            .then(|| value.clone());
        }
        _ if value.is_pointer_integer() => return None,
        ExecutionValue::Shared(root) => root,
    };
    if let Some(float) = value.float() {
        return Some(float.format().retain(root.clone()));
    }
    ProgramValue::from_narrow_root(root)
        .or_else(|| ProgramValue::from_word32_root(root))
        .or_else(|| crate::kernel::RetainedInt64::from_exact_root(root).map(ProgramValue::Int64))
        .or_else(|| RetainedUInt64::from_exact_root(root).map(ProgramValue::UInt64))
}

// Keep the temporary propositions and fact context off the recursive evaluator's stack.
#[inline(never)]
fn retain_written_pointer_index_bounds(
    state: &ExecutionState,
    [left, right]: [&ExecutionValue; 2],
    byte_width: u32,
    operation: Op,
    result_use: PointerResultUse,
    assumptions: &PureFactContext,
    obligations: &mut Vec<ProofObligation>,
) -> Option<Box<PureFactContext>> {
    let domain =
        written_pointer_index_domain(state, left, right, byte_width, operation, result_use)?;
    let [lower, upper] = domain.bounds;
    let mut context = assumptions
        .clone()
        .assume_proposition(lower.clone())
        .assume_proposition(upper.clone());
    for (guard, requirement) in domain.offset_definedness {
        // The guard is the machine overflow check for the same arithmetic
        // whose representability the driver proves in the written domain.
        context = context.assume_proposition(guard);
        obligations.push(requirement);
    }
    obligations.push(pointer_index_requirement([lower, upper], result_use));
    Some(Box::new(context))
}

fn pointer_index_requirement(
    [lower, upper]: [Proposition; 2],
    result_use: PointerResultUse,
) -> ProofObligation {
    match result_use {
        PointerResultUse::Value => pointer_formation_requirement([lower, upper]),
        PointerResultUse::IndexedRead => indexed_read_requirement([lower, upper]),
        PointerResultUse::IndexedWrite => {
            super::statements::indexed_store_requirement([lower, upper], true)
        }
        PointerResultUse::Access => unreachable!("the access has a separate memory domain"),
    }
}

fn pointer_formation_requirement([lower, upper]: [Proposition; 2]) -> ProofObligation {
    ProofObligation::verification_condition(Proposition::And(Box::new(lower), Box::new(upper)))
        .with_context("pointer formation requires an in-bounds offset or the endpoint")
        .with_statement_entry_required(true)
}

struct WrittenPointerIndexDomain {
    bounds: [Proposition; 2],
    offset_definedness: Vec<(Proposition, ProofObligation)>,
}

/// Read a displacement in the signed index format. The caller supplies
/// the evidence that each compound sum is exact.
pub(super) fn written_int32_element_index(
    offset: &AddressOffset,
    byte_width: u32,
    require_sum: &mut impl FnMut([&OldMachineTerm; 2]) -> Option<()>,
) -> Option<OldMachineTerm> {
    let stride = i64::from(byte_width);
    match offset.view() {
        OffsetView::Add(left, right) => {
            let left = written_int32_element_index(left, byte_width, require_sum)?;
            let right = written_int32_element_index(right, byte_width, require_sum)?;
            require_sum([&left, &right])?;
            Some(OldMachineTerm::add(left, right))
        }
        OffsetView::Int32Scaled { index, byte_width } if byte_width == stride => {
            Some(index.structural_value().clone())
        }
        OffsetView::Constant(bytes) if bytes.checked_rem(stride)? == 0 => {
            let index = i32::try_from(bytes.checked_div(stride)?).ok()?;
            Some(OldMachineTerm::constant(index as u32))
        }
        _ => None,
    }
}

fn written_pointer_index_domain(
    state: &ExecutionState,
    left: &ExecutionValue,
    right: &ExecutionValue,
    byte_width: u32,
    operation: Op,
    result_use: PointerResultUse,
) -> Option<WrittenPointerIndexDomain> {
    let inclusive = matches!(result_use, PointerResultUse::Value);
    let (pointer, index) = match operation {
        Op::Add => [(left, right), (right, left)]
            .into_iter()
            .find_map(|(pointer, index)| Some((pointer.pointer()?, index)))?,
        Op::Subtract => (left.pointer()?, right),
        _ => return None,
    };
    let address = pointer.address();
    let subobject = pointer.bounds();
    let base = subobject
        .map(|bounds| bounds.start().clone())
        .unwrap_or_else(|| address.object_base());
    if pointer.provenance() != &base.object_identity() {
        return None;
    }
    // A pointer-sized integer's representation record stays with the value
    // passed to the native operator. Its bound concerns the numeric index.
    let numeric;
    let promoted;
    let (format, index) = if index.is_pointer_integer() {
        numeric = index.native();
        numeric.numeric_value().written_integer_operand()?
    } else if matches!(
        index.program_type(),
        ProgramType::Bool
            | ProgramType::Int8
            | ProgramType::UInt8
            | ProgramType::Int16
            | ProgramType::UInt16
    ) {
        promoted =
            promote_program_path_value(index.clone().into_native(), MachineIntegerType::Int32)?;
        (
            MachineIntegerType::Int32,
            MachineOperandView::Old(&promoted),
        )
    } else {
        index.written_machine()?
    };
    if operation == Op::Subtract
        && !matches!(
            format,
            MachineIntegerType::Int32
                | MachineIntegerType::Int64
                | MachineIntegerType::UInt32
                | MachineIntegerType::UInt64
        )
    {
        return None;
    }
    let upper_relation = if inclusive {
        CompareRelation::LessEqual
    } else {
        CompareRelation::LessThan
    };
    let mut offset_definedness = Vec::new();
    let mut require_sum = |[left, right]: [&OldMachineTerm; 2]| {
        let guard = StoredConditionTerm::signed_add_overflows(left.clone(), right.clone());
        if PureFactContext::decide_intrinsic_operand(guard.producer_view()) != Some(false) {
            let requirement = super::operators::signed_arithmetic_requirement(
                MachineIntegerType::Int32,
                Op::Add,
                [left, right].map(MachineOperandView::Old),
            );
            offset_definedness.push((Proposition::condition_is(guard, false), requirement));
        }
        Some(())
    };
    let previous = if *address == base {
        None
    } else if operation == Op::Add && format == MachineIntegerType::Int32 {
        let previous = address.offset_from_base(&base)?;
        Some(written_int32_element_index(
            &previous,
            byte_width,
            &mut require_sum,
        )?)
    } else {
        return None;
    };
    let accumulated;
    let index = if let Some(previous) = previous {
        let next = index.try_written_predicate_operand().ok()?.into_owned();
        require_sum([&previous, &next])?;
        accumulated = OldMachineTerm::add(previous, next);
        MachineOperandView::Old(&accumulated)
    } else {
        index
    };
    let negated;
    let (format, index) = if operation == Op::Subtract {
        use MachineIntegerType as T;
        let operand = index.try_written_predicate_operand().ok()?.into_owned();
        let format = match format {
            T::Int32 => {
                negated = OldMachineTerm::subtract(OldMachineTerm::constant(0), operand);
                T::Int32
            }
            T::Int64 => {
                let zero = OldMachineTerm::int64_constant(0);
                let guard = StoredConditionTerm::int64_signed_subtract_overflows(
                    zero.clone(),
                    operand.clone(),
                );
                if PureFactContext::decide_intrinsic_operand(guard.producer_view()) != Some(false) {
                    let requirement = super::operators::signed_arithmetic_requirement(
                        format,
                        Op::Subtract,
                        [&zero, &operand].map(MachineOperandView::Old),
                    );
                    offset_definedness.push((Proposition::condition_is(guard, false), requirement));
                }
                negated = OldMachineTerm::int64_subtract(zero, operand);
                T::Int64
            }
            T::UInt32 | T::UInt64 => {
                let operand = if format == T::UInt32 {
                    OldMachineTerm::uint64_from_32(operand)
                } else {
                    let guard = StoredConditionTerm::uint64_less_equal(
                        operand.clone(),
                        OldMachineTerm::uint64_constant(i64::MAX as u64),
                    );
                    if PureFactContext::decide_intrinsic_operand(guard.producer_view())
                        != Some(true)
                    {
                        let bound = Proposition::condition_is(guard, true);
                        let requirement = ProofObligation::verification_condition(bound.clone())
                            .with_context("unsigned pointer subtraction requires a ptrdiff_t index")
                            .with_statement_entry_required(true);
                        offset_definedness.push((bound, requirement));
                    }
                    operand
                };
                negated = OldMachineTerm::int64_subtract(
                    OldMachineTerm::int64_constant(0),
                    OldMachineTerm::int64_from_uint64_bits(operand),
                );
                T::Int64
            }
            _ => unreachable!("a supported pointer displacement format"),
        };
        (format, MachineOperandView::Old(&negated))
    } else {
        (format, index)
    };
    let signed_bounds = |start, end| {
        let index = index.try_written_predicate_operand().ok()?.into_owned();
        let upper = if inclusive {
            StoredConditionTerm::signed_less_equal(index.clone(), end)
        } else {
            StoredConditionTerm::signed_less_than(index.clone(), end)
        };
        Some((StoredConditionTerm::signed_less_equal(start, index), upper))
    };
    let narrow_range_bounds = |start, end| match format {
        MachineIntegerType::Int32 => signed_bounds(start, end),
        MachineIntegerType::Int64 | MachineIntegerType::UInt32 => {
            use crate::kernel::machine_integer::comparison::condition_for_operand_views as compare;
            use crate::kernel::machine_integer::conversion::convert_term;
            use MachineIntegerType as T;

            let converted;
            let index = if format == T::UInt32 {
                converted = convert_term(
                    format,
                    T::Int64,
                    index.try_written_predicate_operand().ok()?.into_owned(),
                );
                MachineOperandView::Old(&converted)
            } else {
                index
            };
            let [start, end] = [start, end].map(|term| convert_term(T::Int32, T::Int64, term));
            Some((
                compare(
                    T::Int64,
                    CompareRelation::LessEqual,
                    [MachineOperandView::Old(&start), index],
                ),
                compare(
                    T::Int64,
                    upper_relation,
                    [index, MachineOperandView::Old(&end)],
                ),
            ))
        }
        _ => None,
    };
    let recorded_extent = if let Some(bounds) = subobject {
        Some(bounds.width().as_const()?)
    } else if address.base.is_local_block() || address.base.is_static_storage_block() {
        Some(state.memory().block_size(&address.base)?.as_const()?)
    } else {
        None
    };
    let (lower, upper) = if let Some(bytes) = recorded_extent {
        let elements = bytes.checked_div(byte_width)?;
        if bytes % byte_width != 0 || elements > i32::MAX as u32 {
            return None;
        }
        if format == MachineIntegerType::Int32 {
            signed_bounds(
                OldMachineTerm::constant(0),
                OldMachineTerm::constant(elements),
            )?
        } else {
            let constant = match format {
                MachineIntegerType::UInt32 => OldMachineTerm::uint32_constant,
                MachineIntegerType::Int64 => {
                    |value| OldMachineTerm::int64_constant(i64::from(value))
                }
                MachineIntegerType::UInt64 => {
                    |value| OldMachineTerm::uint64_constant(u64::from(value))
                }
                _ => return None,
            };
            let zero = constant(0);
            let end = constant(elements);
            let compare = crate::kernel::machine_integer::comparison::condition_for_operand_views;
            (
                compare(
                    format,
                    CompareRelation::LessEqual,
                    [MachineOperandView::Old(&zero), index],
                ),
                compare(
                    format,
                    upper_relation,
                    [index, MachineOperandView::Old(&end)],
                ),
            )
        }
    } else if matches!(address.base, AddressBase::Heap(_)) {
        let size = state.memory().live_heap_block_size(&base)?;
        let count = size.stored_element_count(byte_width)?;
        match count.format() {
            MachineIntegerType::Int32 => narrow_range_bounds(
                OldMachineTerm::constant(0),
                count
                    .operand_view()
                    .try_written_predicate_operand()
                    .ok()?
                    .into_owned(),
            )?,
            MachineIntegerType::UInt64 => written_wide_pointer_index_bounds(
                format,
                index,
                MachineOperandView::Old(&OldMachineTerm::uint64_constant(0)),
                count.operand_view(),
                upper_relation,
            )?,
            _ => return None,
        }
    } else if address.base == AddressBase::ExternalArgument {
        let resources = state.resources();
        let range = if matches!(result_use, PointerResultUse::IndexedWrite) {
            resources.indexed_store_range(&base)?
        } else {
            resources.unique_memory_member_with_base(&base, true)?
        };
        if range.element_width() != byte_width || inclusive && range.start_pointer() != base {
            return None;
        }
        match range.wide_bounds() {
            None => narrow_range_bounds(range.start().clone(), range.end().clone())?,
            Some((start, end)) => written_wide_pointer_index_bounds(
                format,
                index,
                MachineOperandView::Old(start),
                MachineOperandView::Old(end),
                upper_relation,
            )?,
        }
    } else {
        return None;
    };
    if offset_definedness.is_empty()
        && [lower.producer_view(), upper.producer_view()]
            .into_iter()
            .all(|bound| PureFactContext::decide_intrinsic_operand(bound) == Some(true))
    {
        return None;
    }
    Some(WrittenPointerIndexDomain {
        bounds: [
            Proposition::condition_is(lower, true),
            Proposition::condition_is(upper, true),
        ],
        offset_definedness,
    })
}

/// Compare the written index against an unsigned 64-bit extent. A signed
/// index at a zero-based extent also needs an explicit nonnegative bound.
pub(super) fn written_wide_pointer_index_bounds(
    format: MachineIntegerType,
    index: MachineOperandView<'_>,
    start: MachineOperandView<'_>,
    end: MachineOperandView<'_>,
    upper_relation: CompareRelation,
) -> Option<(StoredConditionTerm, StoredConditionTerm)> {
    use crate::kernel::machine_integer::comparison::condition_for_operand_views as compare;
    use crate::kernel::machine_integer::conversion::convert_term;
    use MachineIntegerType as T;

    let signed_zero = match format {
        T::Int32 if start.uint64_constant() == Some(0) => Some(OldMachineTerm::constant(0)),
        T::Int64 if start.uint64_constant() == Some(0) => Some(OldMachineTerm::int64_constant(0)),
        T::UInt32 | T::UInt64 => None,
        _ => return None,
    };
    let unsigned;
    let bits = if format == T::UInt64 {
        index
    } else {
        unsigned = convert_term(
            format,
            T::UInt64,
            index.try_written_predicate_operand().ok()?.into_owned(),
        );
        MachineOperandView::Old(&unsigned)
    };
    let lower = if let Some(zero) = signed_zero {
        compare(
            format,
            CompareRelation::LessEqual,
            [MachineOperandView::Old(&zero), index],
        )
    } else {
        StoredConditionTerm::unsigned_word64_order_views(CompareRelation::LessEqual, start, bits)
    };
    Some((
        lower,
        StoredConditionTerm::unsigned_word64_order_views(upper_relation, bits, end),
    ))
}

fn retain_pointer_arithmetic_path(
    path: ExpressionPath,
    operation: Op,
    byte_width: u32,
    operands: &[KernelTerm; 2],
) -> ExecutionValuePath {
    path.map_value(|value| match value {
        ProgramValue::Pointer(pointer) => KernelTerm::shared_pointer_arithmetic(
            operation,
            byte_width,
            operands.clone(),
            pointer.shared().clone(),
        )
        .into(),
        value => ExecutionValue::retain_native(value),
    })
}

fn retained_match_equality(
    left: &ExecutionValue,
    right: &ExecutionValue,
) -> Option<StoredConditionTerm> {
    let (format, left) = left.written_machine()?;
    let (right_format, right) = right.written_machine()?;
    let operands = [left, right];
    if format != right_format
        || !matches!(format, MachineIntegerType::Int32 | MachineIntegerType::UInt32)
        || !operands
            .iter()
            .any(|operand| matches!(operand, MachineOperandView::Shared(root) if root.has_machine_matches()))
    {
        return None;
    }
    Some(StoredConditionTerm::machine_compare_views(
        format,
        CompareRelation::Equal,
        operands,
    ))
}

fn retained_wide_operands(
    left: &ExecutionValue,
    right: &ExecutionValue,
) -> Option<(MachineIntegerType, [IntegerTerm; 2])> {
    if !matches!(
        left.program_type(),
        ProgramType::Int128 | ProgramType::UInt128
    ) || !(matches!(left, ExecutionValue::Shared(_))
        || matches!(right, ExecutionValue::Shared(_)))
    {
        return None;
    }
    super::operators::matching_wide_integer_operands(
        wide_execution_operand(left)?,
        wide_execution_operand(right)?,
    )
}

fn wide_execution_operand(
    value: &ExecutionValue,
) -> Option<(MachineIntegerType, MachineOperandView<'_>)> {
    match value {
        ExecutionValue::Native(value) => value.written_integer_operand(),
        ExecutionValue::Shared(_) => value.machine(),
    }
}

fn retained_comparison(
    operator: ComparisonOperator,
    left: &ExecutionValue,
    right: &ExecutionValue,
) -> Option<crate::kernel::StoredConditionTerm> {
    let (format, left) = left.machine()?;
    let (right_format, right) = right.machine()?;
    if format != right_format
        || !matches!(
            format,
            MachineIntegerType::Int32
                | MachineIntegerType::UInt32
                | MachineIntegerType::Int64
                | MachineIntegerType::UInt64
        )
    {
        return None;
    }
    let relation = match operator {
        ComparisonOperator::LessThan => CompareRelation::LessThan,
        ComparisonOperator::LessEqual => CompareRelation::LessEqual,
        ComparisonOperator::GreaterThan => CompareRelation::GreaterThan,
        ComparisonOperator::GreaterEqual => CompareRelation::GreaterEqual,
        _ => return None,
    };
    Some(
        crate::kernel::machine_integer::comparison::condition_for_operand_views(
            format,
            relation,
            [left, right],
        ),
    )
}

fn conditional_indexed_read_operands(
    expression: &ProgramExpression,
) -> Option<[&ProgramExpression; 2]> {
    match expression {
        ProgramExpression::Index(base, index) => Some([base, index]),
        ProgramExpression::Load(pointer)
        | ProgramExpression::TypedLoad {
            pointer,
            volatile: false,
            ..
        } if let ProgramExpression::Add(base, index) = pointer.as_ref() => Some([base, index]),
        _ => None,
    }
}

/// These operands observe scalar values without a volatile access.
fn scalar_arithmetic_operand(
    state: &ExecutionState,
    expression: &ProgramExpression,
    allow_pointer: bool,
) -> bool {
    use ProgramExpression as E;
    let pure_operand =
        |operand: &ProgramExpression| scalar_arithmetic_operand(state, operand, allow_pointer);
    let scalar = |ty: ProgramType| {
        if allow_pointer && ty.is_pointer() {
            return true;
        }
        matches!(
            ty,
            ProgramType::Bool | ProgramType::Float32 | ProgramType::Float64
        ) || MachineIntegerType::from_program_type(ty).is_some_and(|ty| ty.format().bits() <= 64)
    };
    let prepare_read = |[base, index]: [&ProgramExpression; 2]| {
        if let E::Variable(name) = base
            && matches!(
                state.locals.binding(name),
                Some(
                    LocalBinding::Object {
                        volatile: false,
                        pointee_volatile: false,
                        ..
                    } | LocalBinding::ArrayObject { .. }
                )
            )
        {
            has_written_indexed_read_plan(state, expression) || pure_operand(index)
        } else {
            false
        }
    };
    crate::instrumentation::record_deterministic_work(1);
    match expression {
        E::Value(value) => scalar(value.program_type()),
        E::Variable(name) => match state.locals.binding(name) {
            Some(LocalBinding::Object {
                storage_declared,
                slot,
                volatile: false,
                program_type,
                ..
            }) => {
                scalar(*program_type)
                    && (!storage_declared
                        || !state.memory().requires_explicit_scalar_ownership(slot))
            }
            Some(LocalBinding::ArrayObject { .. }) => allow_pointer,
            _ => false,
        },
        E::Cast {
            expression,
            target_type,
            ..
        } => scalar(*target_type) && pure_operand(expression),
        E::Not(operand)
        | E::BitwiseNot(operand)
        | E::Negate(operand)
        | E::FloatNegate(operand)
        | E::FloatClassification {
            expression: operand,
            ..
        } => pure_operand(operand),
        E::AddressOf(target) if allow_pointer && let E::Index(base, index) = target.as_ref() => {
            pure_operand(base) && pure_operand(index)
        }
        E::Index(..) | E::Load(_) | E::TypedLoad { .. } => {
            conditional_indexed_read_operands(expression).is_some_and(prepare_read)
        }
        E::Equal(left, right)
        | E::NotEqual(left, right)
        | E::LessThan(left, right)
        | E::LessEqual(left, right)
        | E::GreaterThan(left, right)
        | E::GreaterEqual(left, right)
        | E::Add(left, right)
        | E::Subtract(left, right)
        | E::Multiply(left, right)
        | E::Divide(left, right)
        | E::Remainder(left, right)
        | E::ShiftLeft(left, right)
        | E::ShiftRight(left, right)
        | E::RustShiftLeft(left, right)
        | E::RustShiftRight(left, right)
        | E::BitwiseAnd(left, right)
        | E::BitwiseOr(left, right)
        | E::BitwiseXor(left, right)
        | E::And(left, right)
        | E::Or(left, right) => pure_operand(left) && pure_operand(right),
        E::Ternary {
            condition,
            then_branch,
            else_branch,
        } => pure_operand(condition) && pure_operand(then_branch) && pure_operand(else_branch),
        _ => false,
    }
}

/// A C short-circuit condition has the same proposition as its logical
/// conjunction or disjunction once its own evaluation domains are proved.
fn conditional_guard_proposition(condition: BooleanOperandView<'_>, holds: bool) -> Proposition {
    if let Some([left, right]) = condition.equality() {
        if let Some(truth) = right.constant() {
            return conditional_guard_proposition(left, holds == truth);
        }
        if let Some(truth) = left.constant() {
            return conditional_guard_proposition(right, holds == truth);
        }
    }
    if let Some([guard, yes, no]) = condition.conditional() {
        if yes.constant() == Some(false) && no.constant() == Some(true) {
            return conditional_guard_proposition(guard, !holds);
        }
        let parts = if no.constant() == Some(false) {
            Some((yes, true))
        } else if yes.constant() == Some(true) {
            Some((no, false))
        } else {
            None
        };
        if let Some((arm, is_and)) = parts {
            let guard = Box::new(conditional_guard_proposition(guard, holds));
            let arm = Box::new(conditional_guard_proposition(arm, holds));
            return if is_and == holds {
                Proposition::And(guard, arm)
            } else {
                Proposition::Or(guard, arm)
            };
        }
    }
    condition.truth_claim(holds)
}

enum PreparedConditionalArm {
    Scalar(ExecutionValuePath),
    Deferred(Vec<ProofObligation>),
}

impl PreparedConditionalArm {
    fn obligations(&self) -> &[ProofObligation] {
        match self {
            Self::Scalar(path) => &path.obligations,
            Self::Deferred(requirements) => requirements,
        }
    }
}

struct PreparedConditionalAddress {
    obligations: Vec<ProofObligation>,
    indexed_read: Option<(Pointer, Address, ProgramType)>,
}

/// Prepare a guarded address's obligations without using the address for a read.
fn prepare_conditional_address_requirements(
    state: &ExecutionState,
    arm: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Option<PreparedConditionalAddress>> {
    let (operation, [left, right], result_use) =
        if let Some(operands) = conditional_indexed_read_operands(arm) {
            (Op::Add, operands, PointerResultUse::IndexedRead)
        } else {
            match arm {
                ProgramExpression::Add(left, right)
                    if program_expression_pointee_type(state, arm).is_some() =>
                {
                    (
                        Op::Add,
                        [left.as_ref(), right.as_ref()],
                        PointerResultUse::Value,
                    )
                }
                ProgramExpression::Subtract(left, right)
                    if program_expression_pointee_type(state, arm).is_some() =>
                {
                    (
                        Op::Subtract,
                        [left.as_ref(), right.as_ref()],
                        PointerResultUse::Value,
                    )
                }
                ProgramExpression::AddressOf(target)
                    if let ProgramExpression::Index(base, index) = target.as_ref() =>
                {
                    (
                        Op::Add,
                        [base.as_ref(), index.as_ref()],
                        PointerResultUse::Value,
                    )
                }
                _ => return Ok(None),
            }
        };
    let op = Binary::Machine(operation);
    let Ok([left_path]) = <[_; 1]>::try_from(evaluate_arithmetic_operand(
        state,
        left,
        op,
        assumptions,
        budget,
    )?) else {
        return Ok(None);
    };
    let ExpressionOutcome::Value(left_value) = left_path.outcome else {
        return Ok(None);
    };
    let right_context =
        assumptions_with_path_context(assumptions, &left_path.facts, &left_path.obligations);
    let Ok([right_path]) = <[_; 1]>::try_from(evaluate_arithmetic_operand(
        state,
        right,
        op,
        &right_context,
        budget,
    )?) else {
        return Ok(None);
    };
    let ExpressionOutcome::Value(right_value) = right_path.outcome else {
        return Ok(None);
    };
    let Some((pointer, index, expression)) = [
        (&left_value, &right_value, left),
        (&right_value, &left_value, right),
    ]
    .into_iter()
    .find_map(|(value, index, expression)| Some((value.pointer()?, index, expression))) else {
        return Ok(None);
    };
    let Some(width) = super::operators::pointer_value_step_width(
        pointer,
        program_expression_pointer_step_width(state, expression),
    ) else {
        return Ok(None);
    };
    let Some(domain) = written_pointer_index_domain(
        state,
        &left_value,
        &right_value,
        width,
        operation,
        result_use,
    ) else {
        return Ok(None);
    };
    let mut obligations = left_path.obligations;
    obligations.extend(right_path.obligations);
    obligations.extend(
        domain
            .offset_definedness
            .into_iter()
            .map(|(_, requirement)| requirement),
    );
    obligations.push(pointer_index_requirement(domain.bounds, result_use));
    let indexed_read = if matches!(result_use, PointerResultUse::IndexedRead) {
        let Some(value_type) = program_expression_lvalue_type(state, arm) else {
            return Ok(None);
        };
        let Some(index) = super::operators::pointer_index_term(index.clone().into_native()) else {
            return Ok(None);
        };
        let address = index.offset_address(pointer.address(), width);
        obligations.extend(super::memory_loads::written_initialization_requirement(
            state.memory(),
            state.path_link(),
            &address,
            value_type,
        ));
        Some((pointer.clone(), address, value_type))
    } else {
        None
    };
    Ok(Some(PreparedConditionalAddress {
        obligations,
        indexed_read,
    }))
}

/// Prepare guarded domains where both arms can be read as scalar terms.
/// The surrounding arithmetic sees the written conditional. A statement's
/// final value follows the selected execution path.
fn prepare_scalar_conditional_paths(
    state: &ExecutionState,
    condition: &ProgramExpression,
    arms: [&ProgramExpression; 2],
    as_truth: bool,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Option<Vec<ExecutionValuePath>>> {
    let preparation = SCALAR_PREPARATION.get();
    let reading = preparation.reading;
    let retain_value = as_truth
        || super::ConditionValueScope::is_active()
        || !matches!(reading, OperandReading::Selected);
    if !preparation.operands_validated
        && (!scalar_arithmetic_operand(state, condition, false)
            || !arms
                .iter()
                .all(|arm| scalar_arithmetic_operand(state, arm, !retain_value)))
    {
        return Ok(None);
    }
    let _validated = ScalarPreparationScope::enter(ScalarPreparation {
        operands_validated: true,
        ..preparation
    });
    let entry = assumptions.without_facts();
    let mut prepare = |arm| -> ExecutionResult<Option<PreparedConditionalArm>> {
        if !retain_value {
            if let Some(requirements) = prepare_indexed_read_requirements(state, arm) {
                return Ok(Some(PreparedConditionalArm::Deferred(requirements)));
            }
            if let Some(address) =
                prepare_conditional_address_requirements(state, arm, &entry, budget)?
            {
                return Ok(Some(PreparedConditionalArm::Deferred(address.obligations)));
            }
        }
        let _boolean = super::ConditionValueScope::enter();
        let paths = if let Some(path) = prepare_indexed_scalar_read(state, arm, &entry, budget)? {
            vec![path]
        } else if retain_value
            && matches!(arm, ProgramExpression::Index(_, index) if !matches!(
                index.as_ref(), ProgramExpression::Variable(_) | ProgramExpression::Value(_)
            ))
            && let Some(PreparedConditionalAddress {
                obligations,
                indexed_read: Some((base, address, value_type)),
            }) = prepare_conditional_address_requirements(state, arm, &entry, budget)?
            && let Some(range) = state
                .resources()
                .unique_memory_member_with_base(base.address(), true)
            && let Some(path) = prepare_indexed_entry_value(
                state,
                &base,
                range,
                address,
                value_type,
                obligations,
                &entry,
                budget,
            )?
        {
            vec![path]
        } else {
            evaluate_expression_value_paths(state, arm, &entry, budget)?
        };
        let Ok([path]) = <[_; 1]>::try_from(paths) else {
            return Ok(None);
        };
        let ExpressionOutcome::Value(value) = path.outcome else {
            return Ok(None);
        };
        let value = if as_truth {
            let Ok(Proposition::ConditionIs(test, holds)) = value.program_truth_claim() else {
                return Ok(None);
            };
            let truth = if holds { test } else { test.negated() };
            int32(OldMachineTerm::bool_cast_stored(
                MachineIntegerType::Int32,
                truth,
            ))
            .into()
        } else {
            value
        };
        Ok(Some(PreparedConditionalArm::Scalar(ExecutionValuePath {
            outcome: ExpressionOutcome::Value(value),
            ..path
        })))
    };
    let (Some(then_path), Some(else_path)) = (prepare(arms[0])?, prepare(arms[1])?) else {
        return Ok(None);
    };
    let prepared = [then_path, else_path];
    let conditions = {
        let _boolean = super::ConditionValueScope::enter();
        evaluate_retained_condition_paths(state, condition, &entry, budget)?
    };
    let mut paths = Vec::new();
    for mut path in conditions {
        let ExpressionOutcome::Value(condition) = path.outcome else {
            paths.push(path);
            continue;
        };
        let Ok(holds @ Proposition::ConditionIs(_, _)) = condition.program_truth_claim() else {
            return Ok(None);
        };
        let Proposition::ConditionIs(test, truth) = &holds else {
            unreachable!("prepared scalar guard is a condition")
        };
        for (arm, expected) in prepared.iter().zip([*truth, !*truth]) {
            let guard = conditional_guard_proposition(test.producer_view(), expected);
            path.obligations
                .extend(arm.obligations().iter().cloned().map(|obligation| {
                    obligation.map_proposition(|goal| {
                        Proposition::Implies(Box::new(guard.clone()), Box::new(goal))
                    })
                }));
        }
        if retain_value {
            let [then_value, else_value] = prepared.each_ref().map(|arm| {
                let PreparedConditionalArm::Scalar(arm) = arm else {
                    unreachable!("a scalar conditional value uses prepared value arms")
                };
                let ExpressionOutcome::Value(value) = &arm.outcome else {
                    unreachable!("prepared arithmetic arm is a value")
                };
                if matches!(reading, OperandReading::Numeric) && value.is_pointer_integer() {
                    value.clone().into_native().numeric_value().clone().into()
                } else {
                    value.clone()
                }
            });
            let value = if as_truth {
                // A short-circuit expression still yields a C int. Retain
                // the Boolean conditional under its conversion to int so
                // its truth test can use the original component conditions.
                let (Some(then_truth), Some(else_truth)) = (
                    retained_program_nonzero_test(&then_value),
                    retained_program_nonzero_test(&else_value),
                ) else {
                    return Ok(None);
                };
                let (yes, no) = if *truth {
                    (then_truth, else_truth)
                } else {
                    (else_truth, then_truth)
                };
                let root = KernelTerm::boolean_if([
                    test.kernel_operand(),
                    yes.kernel_operand(),
                    no.kernel_operand(),
                ]);
                int32(OldMachineTerm::bool_cast_stored(
                    MachineIntegerType::Int32,
                    StoredConditionTerm::from_root(root).expect("short-circuit truth"),
                ))
                .into()
            } else {
                let Some(value) =
                    ExecutionValue::conditional(&holds, &then_value, &else_value, true)?
                else {
                    return Ok(None);
                };
                value
            };
            path.outcome = ExpressionOutcome::Value(value);
            paths.push(path);
        } else {
            for truthiness in truthiness_from_condition(
                test.clone(),
                *truth,
                path.facts,
                path.obligations,
                assumptions,
            ) {
                let index = usize::from(!truthiness.is_true);
                let mut deferred;
                let (selected, use_selected_obligations) = match &prepared[index] {
                    PreparedConditionalArm::Scalar(arm) => (std::slice::from_ref(arm), false),
                    PreparedConditionalArm::Deferred(requirements) => {
                        let context = assumptions_with_path_context(
                            assumptions,
                            &truthiness.facts,
                            &truthiness.obligations,
                        );
                        deferred =
                            evaluate_expression_value_paths(state, arms[index], &context, budget)?;
                        // The written conditions are already guarded.
                        for arm in &mut deferred {
                            arm.obligations.retain(|obligation| {
                                !requirements.iter().any(|requirement| {
                                    requirement.proposition() == obligation.proposition()
                                })
                            });
                        }
                        (deferred.as_slice(), true)
                    }
                };
                for arm in selected {
                    let selected_obligations = if use_selected_obligations {
                        arm.obligations.as_slice()
                    } else {
                        &[]
                    };
                    if let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations(
                        &truthiness.facts,
                        &truthiness.obligations,
                        &arm.facts,
                        selected_obligations,
                        assumptions,
                    ) {
                        paths.push(ExecutionValuePath {
                            outcome: arm.outcome.clone(),
                            facts,
                            obligations,
                        });
                    }
                }
            }
        }
    }
    budget.check_path_width(paths.len())?;
    Ok(Some(paths))
}

fn conditional_paths(
    state: &ExecutionState,
    condition: &ProgramExpression,
    then_branch: &ProgramExpression,
    else_branch: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExecutionValuePath>> {
    if retains_written_statement_domains(assumptions)
        && let Some(paths) = prepare_scalar_conditional_paths(
            state,
            condition,
            [then_branch, else_branch],
            false,
            assumptions,
            budget,
        )?
    {
        return Ok(paths);
    }

    let mut paths = Vec::new();
    for path in evaluate_retained_condition_paths(state, condition, assumptions, budget)? {
        let ExpressionOutcome::Value(value) = path.outcome else {
            paths.push(path);
            continue;
        };
        for truthiness in
            retained_program_truthiness_paths(value, path.facts, path.obligations, assumptions)
        {
            let branch = if truthiness.is_true {
                then_branch
            } else {
                else_branch
            };
            let branch_assumptions = assumptions_with_path_context(
                assumptions,
                &truthiness.facts,
                &truthiness.obligations,
            );
            for mut path in evaluate_conditional_operand(|| {
                evaluate_expression_value_paths(state, branch, &branch_assumptions, budget)
            })? {
                guard_conditional_arithmetic(&truthiness.facts, &mut path.obligations);
                let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations(
                    &truthiness.facts,
                    &truthiness.obligations,
                    &path.facts,
                    &path.obligations,
                    assumptions,
                ) else {
                    continue;
                };
                paths.push(ExecutionValuePath {
                    facts,
                    obligations,
                    ..path.map_value(ExecutionValue::retain_pointer_result)
                });
            }
        }
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

pub(super) fn freed_expression_value_pointer_use(
    state: &ExecutionState,
    value: &ExecutionValue,
    assumptions: &PureFactContext,
) -> Option<UndefinedBehavior> {
    value
        .shared_pointer()
        .and_then(|pointer| freed_shared_pointer_use(state, pointer, assumptions))
}

fn slice_from_raw_parts(
    data: &ExecutionValue,
    count: ExecutionValue,
) -> ExpressionOutcome<ExecutionValue> {
    let Some(pointer) = data.shared_pointer() else {
        return ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch);
    };
    if pointer.element_count_operand().is_some() {
        return ExpressionOutcome::RuntimeError(RuntimeError::ThinPointerRequired {
            operation: "`slice::from_raw_parts`",
        });
    }
    if SliceElement::of_thin_pointer_type(pointer.node().program_type).is_none()
        || count.program_type() != ProgramType::UInt64
    {
        return ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch);
    }
    if let Some(count) = count.shared()
        && !count.requires_native_argument_input()
    {
        return ExpressionOutcome::Value(
            KernelTerm::shared_pointer_value(pointer.with_element_count(count.clone())).into(),
        );
    }
    crate::kernel::spec::slice_from_raw_parts_outcome(
        data.clone().into_native(),
        count.into_native(),
    )
    .map_value(ExecutionValue::retain_formed_pointer)
}

pub(super) fn refuse_freed_pointer(
    state: &ExecutionState,
    path: &mut ExecutionValuePath,
    assumptions: &PureFactContext,
) {
    if let ExpressionOutcome::Value(value) = &path.outcome
        && let Some(undefined) = freed_expression_value_pointer_use(state, value, assumptions)
    {
        path.outcome = ExpressionOutcome::UndefinedBehavior(undefined);
    }
}

pub(super) fn float_negate_paths(
    state: &ExecutionState,
    operand: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExecutionValuePath>> {
    let mut paths = evaluate_expression_value_paths(state, operand, assumptions, budget)?;
    for path in &mut paths {
        if let ExpressionOutcome::Value(value) = &path.outcome {
            path.outcome = value
                .float()
                .map(|operand| ExpressionOutcome::Value(operand.evaluated_negate().into()))
                .unwrap_or(ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch));
        }
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

/// C's integer promotion of a native `Bool` shift operand to `int`.
fn promoted_bool_operand(value: &ExecutionValue) -> Option<ExecutionValue> {
    let ExecutionValue::Native(ProgramValue::Bool(value)) = value else {
        return None;
    };
    Some(ExecutionValue::Shared(KernelTerm::boolean_cast(
        MachineIntegerType::Int32,
        value.truth(),
    )))
}

pub(super) fn c_shift_paths(
    op: Op,
    operands: crate::kernel::spec::ShiftOperands,
    facts: ExecutionFacts,
    mut obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath<KernelTerm>> {
    use super::operators::{
        signed_shift_fits_from_bounds, signed_shift_result_path, split_on_undefined_behavior,
    };
    if retains_written_statement_domains(assumptions) {
        if let Some(domain) = operands.logical_domain(op, None) {
            let mut requirement =
                ProofObligation::verification_condition(domain.proposition().clone())
                    .with_context("shift requires a valid count and representable result")
                    .with_statement_entry_required(true);
            requirement.signed_arithmetic_bound = true;
            obligations.push(requirement);
        }
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(operands.execution_result(op)),
            facts,
            obligations,
        }];
    }
    let (negative_count, too_large) = operands.program_count_bounds();
    let upper_bound = |facts, obligations| {
        split_on_undefined_behavior(
            too_large,
            UndefinedBehavior::InvalidShift,
            facts,
            obligations,
            assumptions,
            |facts, obligations| {
                if op != Op::ShiftLeft || !operands.format.format().is_signed() {
                    return vec![ExpressionPath {
                        outcome: ExpressionOutcome::Value(operands.execution_result(op)),
                        facts,
                        obligations,
                    }];
                }
                split_on_undefined_behavior(
                    operands.program_negative_left(),
                    UndefinedBehavior::InvalidShift,
                    facts,
                    obligations,
                    assumptions,
                    |facts, obligations| {
                        let [left, count] = operands.word_operands();
                        let fits = if signed_shift_fits_from_bounds(
                            operands.format,
                            left,
                            count,
                            operands.unsigned_count(),
                            assumptions,
                            &facts,
                        ) {
                            StoredConditionTerm::constant(true)
                        } else {
                            operands.program_signed_result_fits()
                        };
                        signed_shift_result_path(fits, facts, obligations, assumptions, || {
                            operands.execution_result(op)
                        })
                    },
                )
            },
        )
    };
    if let Some(negative) = negative_count {
        split_on_undefined_behavior(
            negative,
            UndefinedBehavior::InvalidShift,
            facts,
            obligations,
            assumptions,
            upper_bound,
        )
    } else {
        upper_bound(facts, obligations)
    }
}

/// Carry the original selected read when program evaluation consumes it in
/// a signed widening. Standalone reads and descriptor inspection stay cold.
pub(super) fn retain_read_for_signed_widening(root: KernelTerm) -> KernelTerm {
    let KernelTermNode::MachineCast {
        encoding,
        source: MachineIntegerType::Int32,
        destination: MachineIntegerType::Int64,
        operand,
    } = root.node()
    else {
        return root;
    };
    let Some((point, address, LoadKind::Int32)) = operand.written_read_descriptor() else {
        return root;
    };
    if point.read_version_id().is_none() {
        return root;
    }
    let read =
        crate::kernel::KernelMemoryRead::at(point.clone(), &address).written_read(LoadKind::Int32);
    KernelTerm::machine_cast_shared(
        *encoding,
        MachineIntegerType::Int32,
        MachineIntegerType::Int64,
        KernelTerm::from_owned_machine_read(MachineIntegerType::Int32, read),
    )
}

pub(super) fn retained_binary(
    op: Op,
    left: &ExecutionValue,
    right: &ExecutionValue,
) -> Option<ExecutionValue> {
    if let (Some(left), Some(right)) = (left.float(), right.float()) {
        let operator = match op {
            Op::Add => FloatBinaryOperator::Add,
            Op::Subtract => FloatBinaryOperator::Subtract,
            Op::Multiply => FloatBinaryOperator::Multiply,
            Op::Divide => FloatBinaryOperator::Divide,
            _ => return None,
        };
        return left.evaluated_binary(operator, right).map(Into::into);
    }
    if !matches!(
        op,
        Op::Add
            | Op::Subtract
            | Op::Multiply
            | Op::Divide
            | Op::Remainder
            | Op::BitwiseAnd
            | Op::BitwiseOr
            | Op::BitwiseXor
    ) {
        return None;
    }
    let (format, left) = left.machine()?;
    let (right_format, right) = right.machine()?;
    if format != right_format
        || !matches!(
            format,
            MachineIntegerType::Int32
                | MachineIntegerType::UInt32
                | MachineIntegerType::Int64
                | MachineIntegerType::UInt64
        )
    {
        return None;
    }
    let mut children = [left, right].map(|word| KernelTerm::retained_machine_operand(format, word));
    let increment = format == MachineIntegerType::Int32 && op == Op::Add;
    if increment && let Some(merged) = combine_int32_increments(&children) {
        children = merged;
    }
    let raw = KernelTerm::machine_binary_shared(format, op, children.clone());
    // These constructors reproduce OldMachineTerm's native root reductions, not
    // an equality/fact-driven choice of the result representation.
    let value =
        crate::kernel::proof::equality_rewrite::rebuild_normalized_machine_node(&raw, &children)?;
    if increment
        && let KernelTermNode::MachineBinary {
            operator: Op::Add,
            arguments,
            ..
        } = value.node()
        && let Some(merged) = combine_int32_increments(arguments)
    {
        let root = KernelTerm::machine_binary_shared(format, op, merged.clone());
        return crate::kernel::proof::equality_rewrite::rebuild_normalized_machine_node(
            &root, &merged,
        )
        .map(Into::into);
    }
    Some(ExecutionValue::from(value))
}

fn combine_int32_increments(operands: &[KernelTerm; 2]) -> Option<[KernelTerm; 2]> {
    let (inner, sum) = super::operators::combined_int32_increment(
        operands.each_ref().map(MachineOperandView::Shared),
    )?;
    Some([
        KernelTerm::retained_machine_operand(MachineIntegerType::Int32, inner),
        KernelTerm::machine_word(MachineIntegerType::Int32, u128::from(sum)),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inline_array_decay_keeps_the_pointer_read_and_its_metadata() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};

        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new().begin_function_entry_memory();
        let point = state.program_point().for_exact_read();
        let cell = Address::symbolic(Variable(1_012_611));
        let address = Address::symbolic(Variable(1_012_612));
        let pointer = Pointer::new(address, ProgramType::UInt8Pointer)
            .with_declared_object_class(Some(CAccessClass::Scalar(CScalarClass::Int)));
        let root = KernelTerm::shared_pointer_read(
            pointer.shared().clone(),
            point.clone(),
            cell.shared().clone(),
        );
        let expression = ProgramExpression::TypedLoad {
            pointer: Box::new(ProgramExpression::value(ExecutionValue::Shared(
                root.clone(),
            ))),
            value_type: ProgramType::Int32Array(4),
            volatile: false,
            pointee_constant: false,
            access_class: None,
            source: Default::default(),
        };
        let paths = evaluate_expression_value_paths(
            &state,
            &expression,
            &PureFactContext::new(),
            &mut ExecutionBudget::new(),
        )
        .unwrap();
        let [
            ExecutionValuePath {
                outcome: ExpressionOutcome::Value(value),
                ..
            },
        ] = paths.as_slice()
        else {
            panic!("expected one array address");
        };
        let output = value.shared().expect("retained array address");
        assert_eq!(value.program_type(), ProgramType::Int32Pointer);
        let read = value.pointer_read_cell().expect("original pointer read");
        let (read_point, read_cell) = read.parts();
        assert!(read_point.is_exact_read());
        assert_eq!(read_point.read_key(), point.read_key());
        assert_eq!(read_cell, cell.shared());
        assert!(!root.has_cached_native_argument());
        assert!(!output.has_cached_native_argument());
        assert_eq!(
            value.native().as_ref(),
            &ProgramValue::Pointer(pointer.with_type(ProgramType::Int32Pointer)),
        );
    }

    #[test]
    fn indexed_and_dereferenced_reads_keep_their_selected_scalar_producer() {
        use crate::kernel::KernelTermExport;

        let _session = crate::kernel::VerificationSession::enter();
        let address = SymbolicMemory::local_pointer("indexed_retained_read");
        let memory = SymbolicMemory::new().with_block(address.base.clone(), 2u32);
        let source = Address::symbolic(Variable(1_050_916));
        let point = ProgramPoint::starting_at(&memory).for_exact_read();
        let format = MachineIntegerType::UInt16;
        let root = KernelTerm::scalar_read_descriptor(format, &point, &source, LoadKind::UInt16)
            .expect("retained read");
        let memory = memory.store_retained(address.clone(), root.clone().into());
        let state = ExecutionState::new().with_memory(memory);
        let pointer = Box::new(ProgramExpression::value(ProgramValue::Pointer(
            Pointer::new(address, ProgramType::UInt16Pointer).with_root_bounds(),
        )));
        let exports = KernelTermExport::machine_export_count();
        for expression in [
            ProgramExpression::Load(pointer.clone()),
            ProgramExpression::Index(
                pointer,
                Box::new(ProgramExpression::value(crate::kernel::int32(0))),
            ),
        ] {
            let mut budget = ExecutionBudget::new();
            budget.install_program_byte_order(super::super::ByteOrder::Little);
            let paths = evaluate_expression_value_paths(
                &state,
                &expression,
                &PureFactContext::new(),
                &mut budget,
            )
            .unwrap();
            let [
                ExecutionValuePath {
                    outcome: ExpressionOutcome::Value(value),
                    ..
                },
            ] = paths.as_slice()
            else {
                panic!("expected one checked scalar read");
            };
            assert_eq!(value.shared(), Some(&root));
            let (actual_format, operand) = value.machine().expect("machine read");
            let (selected_point, selected_cell, kind) =
                operand.written_read_point().expect("written cell read");
            assert_eq!(actual_format, format);
            assert_eq!(kind, LoadKind::UInt16);
            assert_eq!(selected_cell, source);
            assert!(selected_point.written_read_key() == point.written_read_key());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!root.has_cached_native_argument());
    }

    #[test]
    fn typed_load_reads_or_refuses_the_cells_retained_machine_match() {
        use crate::kernel::{KernelMatch, KernelMatchArm, KernelTermExport};

        let _session = crate::kernel::VerificationSession::enter();
        use MachineIntegerType::*;
        let matching_formats = [
            MachineIntegerType::Int128,
            MachineIntegerType::UInt128,
            MachineIntegerType::Int8,
            MachineIntegerType::UInt8,
            MachineIntegerType::Int16,
            MachineIntegerType::UInt16,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt64,
        ];
        let opposite_signedness = [
            (Int8, UInt8),
            (UInt8, Int8),
            (Int16, UInt16),
            (UInt16, Int16),
            (Int32, UInt32),
            (UInt32, Int32),
        ];
        for (format, destination) in matching_formats
            .into_iter()
            .map(|format| (format, format))
            .chain(opposite_signedness)
        {
            let value_type = destination.program_type();
            let ty = KernelType::Program(format.program_type());
            let scrutinee =
                KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![]));
            let root = KernelMatch::new(
                ty.clone(),
                scrutinee,
                vec![(
                    KernelMatchArm {
                        variant: "Arm".into(),
                        bindings: vec![],
                        binding_names: Default::default(),
                    },
                    KernelTerm::variable(ty, Variable(998_541)),
                )],
            )
            .unwrap()
            .into_term();
            let exports = KernelTermExport::machine_export_count();
            let arms = KernelMatch::scalar_output_count();
            let address = SymbolicMemory::local_pointer("typed_match");
            let memory = SymbolicMemory::new()
                .with_block(address.base.clone(), value_type.byte_width())
                .store_retained(address.clone(), root.clone().into());
            let state = ExecutionState::new().with_memory(memory);
            let operand = ProgramExpression::value(ProgramValue::typed_pointer(
                address.clone(),
                ProgramType::pointer_to(value_type).unwrap(),
            ));
            let expression = ProgramExpression::TypedLoad {
                pointer: Box::new(operand),
                value_type,
                volatile: false,
                pointee_constant: false,
                access_class: None,
                source: Default::default(),
            };
            let read = || {
                let mut budget = ExecutionBudget::new();
                budget.install_program_byte_order(super::super::ByteOrder::Little);
                evaluate_expression_value_paths(
                    &state,
                    &expression,
                    &PureFactContext::new(),
                    &mut budget,
                )
                .unwrap()
            };
            let paths = {
                let _numeric = super::super::WordRepresentationScope::enter(false);
                read()
            };
            let [path] = paths.as_slice() else {
                panic!("expected one cell read");
            };
            if format.format().bits() == 128 {
                assert!(matches!(
                    &path.outcome,
                    ExpressionOutcome::RuntimeError(RuntimeError::LoadTypeMismatch {
                        pointer,
                        value_type: refused_type,
                        stored: None,
                    }) if pointer == &address && *refused_type == value_type
                ));
            } else {
                let ExpressionOutcome::Value(value) = &path.outcome else {
                    panic!("expected a value from the owned cell");
                };
                if format == destination {
                    assert_eq!(value.shared(), Some(&root));
                } else {
                    assert!(matches!(
                        value.shared().map(KernelTerm::node),
                        Some(KernelTermNode::MachineCast {
                            encoding: crate::kernel::MachineCastSpelling::Generic,
                            source,
                            destination: result_type,
                            operand,
                        }) if *source == format && *result_type == destination && operand == &root
                    ));
                }
            }
            assert!(!root.has_cached_native_argument());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(KernelMatch::scalar_output_count(), arms);
            if format != destination {
                let source = ExecutionValue::Shared(root.clone()).into_native();
                let ExpressionOutcome::Value(value) = &path.outcome else {
                    unreachable!("checked converted cell");
                };
                assert_eq!(
                    value.clone().into_native(),
                    value_type.read_cell(&source).unwrap()
                );
            }
            if format == MachineIntegerType::UInt64 {
                let _representation = super::super::WordRepresentationScope::enter(true);
                let paths = read();
                assert!(matches!(
                    paths.as_slice(),
                    [ExecutionValuePath {
                        outcome: ExpressionOutcome::Value(ExecutionValue::Native(
                            ProgramValue::PointerInteger(record)
                        )), ..
                    }] if record.kind.is_unchanged_word()
                        && matches!(record.numeric.as_ref(), ProgramValue::UInt64(word)
                            if matches!(word.operand_root().node(), KernelTermNode::Match(_)))
                ));
            }
        }
    }

    #[test]
    fn enum_constructor_keeps_written_match_fields_retained() {
        use crate::kernel::{AlgebraicValueType, KernelMatch, KernelMatchArm, TypeParameterName};

        let _session = crate::kernel::VerificationSession::enter();
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
            MachineIntegerType::Int128,
            MachineIntegerType::UInt128,
        ] {
            let program_type = format.program_type();
            let ty = KernelType::Program(program_type);
            let schema =
                KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(program_type)]);
            let scrutinee = KernelTermImport::default().algebraic(&schema);
            let binder = KernelTerm::variable(ty.clone(), Variable(996_028));
            let field = KernelMatch::new(
                ty,
                scrutinee,
                vec![(
                    KernelMatchArm {
                        variant: "Arm".into(),
                        bindings: vec![binder.clone()],
                        binding_names: crate::kernel::BindingNames::written(&["field".into()]),
                    },
                    binder,
                )],
            )
            .unwrap()
            .into_term();
            let constructor = Box::new(ProgramExpression::EnumConstruct {
                enum_type: TypeParameterName::of(&schema.algebraic_type),
                variant: "Arm".into(),
                fields: vec![ProgramExpression::value(ExecutionValue::Shared(
                    field.clone(),
                ))],
            });
            let expression = ProgramExpression::EnumField {
                value: constructor.clone(),
                variant: "Arm".into(),
                index: 0,
            };
            let exports = KernelTermExport::machine_export_count();
            let arm_outputs = KernelMatch::scalar_output_count();
            let paths = evaluate(&expression);
            let [path] = paths.as_slice() else {
                panic!("one constructor projection");
            };
            if format.format().bits() == 128 {
                assert_eq!(
                    path.outcome,
                    ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch)
                );
            } else {
                let ExpressionOutcome::Value(value) = &path.outcome else {
                    panic!("expected constructor field, got {:?}", path.outcome);
                };
                assert_eq!(value.program_type(), program_type);
                assert_eq!(value.shared(), Some(&field));
                let algebraic_outputs = KernelTermExport::algebraic_export_count();
                for (variant, expected) in [("Arm", true), ("Other", false)] {
                    let paths = evaluate(&ProgramExpression::EnumIs {
                        value: constructor.clone(),
                        variant: variant.into(),
                    });
                    assert_eq!(paths.len(), 1);
                    assert_eq!(
                        paths[0]
                            .outcome
                            .clone()
                            .map_value(ExecutionValue::into_native),
                        ExpressionOutcome::Value(ProgramValue::bool_constant(expected)),
                    );
                }
                assert_eq!(
                    KernelTermExport::algebraic_export_count(),
                    algebraic_outputs
                );
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
        }
    }

    #[test]
    fn compound_update_keeps_a_symbolic_match_through_the_local_store() {
        use crate::kernel::{KernelMatch, KernelMatchArm, KernelTermExport, UpdateOperator};

        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt32;
        let ty = KernelType::Program(format.program_type());
        let scrutinee = KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![]));
        let matched = KernelMatch::new(
            ty.clone(),
            scrutinee,
            vec![(
                KernelMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![],
                    binding_names: Default::default(),
                },
                KernelTerm::variable(ty, Variable(996_025)),
            )],
        )
        .unwrap()
        .into_term();
        let state = ExecutionState::new().with_local(
            "held",
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                OldMachineTerm::uint32_constant(1),
            )),
        );
        let statement = ProgramStatement::Update {
            target: crate::kernel::program_expression::variable("held"),
            operator: UpdateOperator::Add,
            operand: ProgramExpression::value(ExecutionValue::Shared(matched.clone())),
        };
        let exports = KernelTermExport::machine_export_count();
        let arm_outputs = KernelMatch::scalar_output_count();
        let paths = execute_execution_statement_paths(
            &state,
            &statement,
            &PureFactContext::new(),
            ExecutionContext::verify_loops(&ExecutionEnvironment::new()),
            &mut ExecutionBudget::new(),
        )
        .unwrap();
        assert_eq!(paths.len(), 1);
        let StatementOutcome::Normal(next) = &paths[0].outcome else {
            panic!("unsigned compound update should succeed");
        };
        let result = next.retained_scalar_local_value("held").unwrap();
        assert_eq!(result.program_type(), format.program_type());
        let expected = KernelTerm::machine_binary_shared(
            format,
            Op::Add,
            [KernelTerm::machine_word(format, 1), matched],
        );
        assert!(result.same_written_value(&ExecutionValue::Shared(expected)));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
    }

    #[test]
    fn symbolic_machine_match_reaches_truthiness_paths_without_native_output() {
        use crate::kernel::{KernelMatch, KernelMatchArm, KernelTermExport};

        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
            let _session = crate::kernel::VerificationSession::enter();
            let ty = KernelType::Program(format.program_type());
            let scrutinee =
                KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![]));
            let matched = KernelMatch::new(
                ty.clone(),
                scrutinee,
                vec![(
                    KernelMatchArm {
                        variant: "Arm".into(),
                        bindings: vec![],
                        binding_names: Default::default(),
                    },
                    KernelTerm::variable(ty, Variable(996_025)),
                )],
            )
            .unwrap()
            .into_term();
            let condition = Box::new(ProgramExpression::value(ExecutionValue::Shared(
                matched.clone(),
            )));
            let expression = ProgramExpression::Ternary {
                condition: condition.clone(),
                then_branch: Box::new(ProgramExpression::value(crate::kernel::int32(5))),
                else_branch: Box::new(ProgramExpression::value(crate::kernel::int32(8))),
            };
            let exports = KernelTermExport::machine_export_count();
            let arm_outputs = KernelMatch::scalar_output_count();
            let rust_bool = crate::kernel::program_expression::bool_value(*condition.clone());
            let bool_paths = evaluate(&rust_bool);
            let [
                ExecutionValuePath {
                    outcome: ExpressionOutcome::Value(value),
                    ..
                },
            ] = bool_paths.as_slice()
            else {
                panic!("Rust Bool value");
            };
            let zero = OldMachineTerm::constant(0);
            let expected = StoredConditionTerm::machine_compare_views(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    MachineOperandView::Shared(&matched),
                    MachineOperandView::Old(&zero),
                ],
            )
            .negated();
            assert_eq!(
                value.boolean().unwrap(),
                KernelTermImport::default().stored_condition(&expected)
            );
            let paths = evaluate(&expression);
            assert_eq!(paths.len(), 2);
            for (path, expected) in paths.iter().zip([5, 8]) {
                let ExpressionOutcome::Value(value) = &path.outcome else {
                    panic!("ternary result");
                };
                assert_eq!(value.machine().unwrap().1.word32_constant(), Some(expected));
                assert!(!path.facts.is_empty());
            }
            let literal = KernelTerm::machine_word(format, 7);
            let equality = StoredConditionTerm::machine_compare_views(
                format,
                CompareRelation::Equal,
                [
                    MachineOperandView::Shared(&matched),
                    MachineOperandView::Shared(&literal),
                ],
            );
            let right = Box::new(ProgramExpression::value(ExecutionValue::Shared(literal)));
            let known = PureFactContext::new().assume_condition_field(equality.clone(), true);
            for (expression, expected) in [
                (
                    ProgramExpression::Equal(condition.clone(), right.clone()),
                    [1, 0],
                ),
                (
                    ProgramExpression::NotEqual(condition.clone(), right),
                    [0, 1],
                ),
            ] {
                let unknown = evaluate(&expression);
                assert_eq!(unknown.len(), 2);
                for (path, (bits, truth)) in
                    unknown.iter().zip(expected.into_iter().zip([true, false]))
                {
                    let ExpressionOutcome::Value(value) = &path.outcome else {
                        panic!("machine equality result");
                    };
                    assert_eq!(value.machine().unwrap().1.word32_constant(), Some(bits));
                    let premise = Proposition::condition_is(equality.clone(), truth);
                    assert!(path.facts.iter().any(|fact| fact.proposition() == &premise));
                }
                let paths = evaluate_expression_value_paths(
                    &ExecutionState::new(),
                    &expression,
                    &known,
                    &mut ExecutionBudget::new(),
                )
                .unwrap();
                assert!(matches!(
                    paths.as_slice(),
                    [ExecutionValuePath { outcome: ExpressionOutcome::Value(value), .. }]
                        if value.machine().unwrap().1.word32_constant() == Some(expected[0])
                ));
            }
            let constant = |bits| Box::new(ProgramExpression::value(crate::kernel::int32(bits)));
            let connectives = [
                ProgramExpression::Not(condition.clone()),
                ProgramExpression::And(condition.clone(), constant(1)),
                ProgramExpression::And(constant(1), condition.clone()),
                ProgramExpression::Or(condition.clone(), constant(0)),
                ProgramExpression::Or(constant(0), condition),
            ];
            for expression in &connectives {
                let mut results: Vec<_> = evaluate(expression)
                    .into_iter()
                    .map(|path| {
                        let ExpressionOutcome::Value(value) = path.outcome else {
                            panic!("connective result");
                        };
                        value.machine().unwrap().1.word32_constant().unwrap()
                    })
                    .collect();
                results.sort_unstable();
                assert_eq!(results, [0, 1]);
            }
            let _scope = super::super::ConditionValueScope::enter();
            for expression in &connectives {
                let paths = evaluate(expression);
                assert!(matches!(
                    paths.as_slice(),
                    [ExecutionValuePath { outcome: ExpressionOutcome::Value(value), .. }]
                        if value.machine().unwrap().1.boolean_conversion().is_some()
                ));
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
        }
    }

    #[test]
    fn signed_and_unsigned_64_bit_matches_keep_their_truth_test_producer() {
        use crate::kernel::{
            AlgebraicTermNode, AlgebraicValueType, KernelMatch, KernelMatchArm, KernelTermExport,
        };

        for (carrier, scrutinee_call) in [
            (MachineIntegerType::Int64, None),
            (MachineIntegerType::UInt64, None),
            (MachineIntegerType::Int64, Some("signed_wide_match_source")),
            (
                MachineIntegerType::UInt64,
                Some("unsigned_wide_match_source"),
            ),
        ] {
            let _session = crate::kernel::VerificationSession::enter();
            let field = carrier.program_type();
            let ty = KernelType::Program(field);
            let mut source = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(field)]);
            if let Some(name) = scrutinee_call {
                source.node = AlgebraicTermNode::PureFunctionApplication {
                    name: name.into(),
                    arguments: Vec::new(),
                };
            }
            let scrutinee = KernelTermImport::default().algebraic(&source);
            let binding = KernelTerm::variable(ty.clone(), Variable(996_037));
            let matched = KernelMatch::new(
                ty,
                scrutinee,
                vec![(
                    KernelMatchArm {
                        variant: "Arm".into(),
                        bindings: vec![binding.clone()],
                        binding_names: Default::default(),
                    },
                    binding,
                )],
            )
            .unwrap()
            .into_term();
            let expression = ProgramExpression::Ternary {
                condition: Box::new(ProgramExpression::value(ExecutionValue::from(
                    matched.clone(),
                ))),
                then_branch: Box::new(ProgramExpression::value(int32(5))),
                else_branch: Box::new(ProgramExpression::value(int32(8))),
            };
            let facts = PureFactContext::new().assume_condition_field(
                StoredConditionTerm::int32_equal(
                    OldMachineTerm::var(Variable(996_038)),
                    OldMachineTerm::constant(17),
                ),
                true,
            );
            let exports = KernelTermExport::machine_export_count();
            let arm_outputs = KernelMatch::scalar_output_count();
            let paths = evaluate_expression_value_paths(
                &ExecutionState::new(),
                &expression,
                &facts,
                &mut ExecutionBudget::new(),
            )
            .unwrap();
            assert_eq!(paths.len(), 2);
            for (path, (expected, is_zero)) in paths.iter().zip([(5, false), (8, true)]) {
                let ExpressionOutcome::Value(value) = &path.outcome else {
                    panic!("ternary result");
                };
                assert_eq!(value.machine().unwrap().1.word32_constant(), Some(expected));
                let condition = path
                    .facts
                    .iter()
                    .find_map(|fact| {
                        let Proposition::ConditionIs(condition, holds) = fact.proposition() else {
                            return None;
                        };
                        (*holds == is_zero).then_some(condition)
                    })
                    .expect("truth test fact");
                let Some((MachineIntegerType::Int64, CompareRelation::Equal, [operand, zero])) =
                    condition.producer_view().comparison()
                else {
                    panic!("64-bit word equality");
                };
                assert!(matches!(operand, MachineOperandView::Shared(root) if root == &matched));
                assert_eq!(zero.written_literal_bits(), Some((carrier, 0)));
            }
            let zero = match carrier {
                MachineIntegerType::Int64 => OldMachineTerm::int64_constant(0),
                MachineIntegerType::UInt64 => OldMachineTerm::uint64_constant(0),
                _ => unreachable!(),
            };
            let condition = StoredConditionTerm::machine_compare_views(
                carrier,
                CompareRelation::Equal,
                [
                    MachineOperandView::Shared(&matched),
                    MachineOperandView::Old(&zero),
                ],
            );
            let facts = facts.assume_condition_field(condition, true);
            let selected = evaluate_expression_value_paths(
                &ExecutionState::new(),
                &expression,
                &facts,
                &mut ExecutionBudget::new(),
            )
            .unwrap();
            assert!(matches!(selected.as_slice(),
                [ExecutionValuePath { outcome: ExpressionOutcome::Value(value), .. }]
                    if value.machine().unwrap().1.word32_constant() == Some(8)));
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
        }
    }

    #[test]
    fn retained_pointer_numeric_results_match_native_casts_and_differences() {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = ProgramExpression::value(ProgramValue::Pointer(Pointer::new(
            Address::symbolic(Variable(1024100)),
            ProgramType::Int32Pointer,
        )));
        let cast = |expression: ProgramExpression, target_type| ProgramExpression::Cast {
            expression: Box::new(expression),
            target_type,
            integer_mode: IntegerCastMode::Standard,
            pointee_struct: None,
            pointee_struct_size: None,
            pointee_volatile: false,
            pointee_constant: false,
            explicit_qualification: false,
        };
        let mut expressions = Vec::new();
        for ty in [ProgramType::Int64, ProgramType::UInt64, ProgramType::Int32] {
            expressions.push(cast(pointer.clone(), ty));
            expressions.push(cast(ProgramExpression::FunctionAddress("f".into()), ty));
            expressions.push(cast(
                ProgramExpression::value(ProgramValue::typed_pointer(
                    Address::null(),
                    ProgramType::Int32Pointer,
                )),
                ty,
            ));
        }
        expressions.push(cast(
            cast(pointer.clone(), ProgramType::UInt64),
            ProgramType::Int32Pointer,
        ));
        expressions.push(ProgramExpression::Subtract(
            Box::new(pointer.clone()),
            Box::new(pointer.clone()),
        ));
        expressions.push(ProgramExpression::Subtract(
            Box::new(pointer),
            Box::new(ProgramExpression::value(ProgramValue::typed_pointer(
                Address::symbolic(Variable(1024101)),
                ProgramType::Int32Pointer,
            ))),
        ));
        for expression in expressions {
            let expected = super::super::expression::evaluate_native_expression_paths(
                &ExecutionState::new(),
                &expression,
                &PureFactContext::new(),
                &mut ExecutionBudget::new(),
            )
            .unwrap();
            let actual = evaluate(&expression);
            assert_eq!(actual.len(), expected.len());
            for (actual, expected) in actual.into_iter().zip(expected) {
                if matches!(
                    expected.outcome,
                    ExpressionOutcome::Value(ProgramValue::PointerInteger(_))
                ) {
                    let ExpressionOutcome::Value(value) = &actual.outcome else {
                        panic!("value");
                    };
                    assert!(
                        matches!(
                            value,
                            ExecutionValue::Native(ProgramValue::PointerInteger(_))
                        ),
                        "complete conversion records remain execution metadata"
                    );
                }
                assert_eq!(actual.into_native(), expected, "{expression:?}");
            }
        }
    }

    #[test]
    fn retained_pointer_arithmetic_preserves_operands_metadata_and_refusals() {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = ProgramExpression::value(ProgramValue::Pointer(Pointer::new(
            Address::symbolic(Variable(1023000)),
            ProgramType::Int32Pointer,
        )));
        let index = ProgramExpression::Add(
            Box::new(ProgramExpression::value(
                crate::kernel::test_terms::int32_variable_value(1023001),
            )),
            Box::new(ProgramExpression::value(
                crate::kernel::test_terms::int32_literal_value(2),
            )),
        );
        let index_paths = evaluate(&index);
        let ExpressionOutcome::Value(index_value) = &index_paths[0].outcome else {
            panic!("index value");
        };
        let index_root = index_value.shared().unwrap();
        let wide = ProgramExpression::value(ProgramValue::UInt64(
            crate::kernel::RetainedUInt64::from_test_word(OldMachineTerm::var(Variable(1023002))),
        ));
        let expressions = vec![
            ProgramExpression::Add(Box::new(pointer.clone()), Box::new(index.clone())),
            ProgramExpression::Add(Box::new(index), Box::new(pointer.clone())),
            ProgramExpression::Subtract(Box::new(pointer.clone()), Box::new(wide.clone())),
            ProgramExpression::Add(Box::new(pointer.clone()), Box::new(wide)),
            ProgramExpression::PointerOffsetBytes {
                pointer: Box::new(pointer),
                bytes: 8.into(),
            },
            ProgramExpression::Add(
                Box::new(ProgramExpression::value(ProgramValue::typed_pointer(
                    Address::null(),
                    ProgramType::Int32Pointer,
                ))),
                Box::new(ProgramExpression::value(
                    crate::kernel::test_terms::int32_literal_value(1),
                )),
            ),
            ProgramExpression::Add(
                Box::new(ProgramExpression::FunctionAddress("f".into())),
                Box::new(ProgramExpression::value(
                    crate::kernel::test_terms::int32_literal_value(1),
                )),
            ),
        ];
        let state = ExecutionState::new();
        let assumptions = PureFactContext::new();
        for (position, expression) in expressions.into_iter().enumerate() {
            let expected = super::super::expression::evaluate_native_expression_paths(
                &state,
                &expression,
                &assumptions,
                &mut ExecutionBudget::new(),
            )
            .unwrap();
            let actual = evaluate(&expression);
            assert_eq!(actual.len(), expected.len());
            for (actual, expected) in actual.into_iter().zip(expected) {
                if let ExpressionOutcome::Value(ProgramValue::Pointer(pointer)) = &expected.outcome
                {
                    let ExpressionOutcome::Value(value) = &actual.outcome else {
                        panic!("pointer result");
                    };
                    let root = value.shared().expect("retained arithmetic");
                    let KernelTermNode::PointerArithmetic {
                        byte_width,
                        operands,
                        value,
                        ..
                    } = root.node()
                    else {
                        panic!("arithmetic root");
                    };
                    assert_eq!(*byte_width, if position == 4 { 1 } else { 4 });
                    assert!(value.same_source_payload(pointer.shared()));
                    if position < 2 {
                        assert_eq!(&operands[1 - position], index_root);
                    }
                }
                assert_eq!(actual.into_native(), expected, "{expression:?}");
            }
        }
    }

    #[test]
    fn symbolic_match_index_keeps_the_written_displacement() {
        use crate::kernel::{
            AlgebraicValueType, KernelMatch, KernelMatchArm, KernelTermExport, OffsetTree,
            OffsetView,
        };

        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let ty = KernelType::Program(ProgramType::Int32);
        let scrutinee = KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![
            AlgebraicValueType::Program(ProgramType::Int32),
        ]));
        let payload = KernelTerm::variable(ty.clone(), Variable(1_023_003));
        let root = KernelMatch::new(
            ty,
            scrutinee,
            vec![(
                KernelMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![payload.clone()],
                    binding_names: Default::default(),
                },
                payload,
            )],
        )
        .unwrap()
        .into_term();
        let base = SymbolicMemory::local_pointer("retained_index_base");
        let pointer = Pointer::new(base.clone(), ProgramType::Int32Pointer).with_root_bounds();
        let expression = ProgramExpression::Index(
            Box::new(ProgramExpression::value(ProgramValue::Pointer(pointer))),
            Box::new(ProgramExpression::value(ExecutionValue::Shared(
                root.clone(),
            ))),
        );
        let state = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block(base.base.clone(), 16u32));
        let exports = KernelTermExport::machine_export_count();
        let arm_outputs = KernelMatch::scalar_output_count();
        let paths = super::super::expression::evaluate_program_lvalue_paths(
            &state,
            &expression,
            &PureFactContext::new(),
            &mut ExecutionBudget::new(),
        )
        .unwrap();
        let address = paths
            .iter()
            .find_map(|path| match &path.outcome {
                LValueOutcome::LValue(value) => value.pointer(&state),
                _ => None,
            })
            .unwrap_or_else(|| panic!("expected a formed element address, got {paths:?}"));
        assert_eq!(address.base, base.base);
        let OffsetView::Int32Scaled { index, byte_width } = address.offset.view() else {
            panic!("written scaled match index");
        };
        assert_eq!(byte_width, 4);
        assert_eq!(index.ty(), format);
        assert_eq!(index.shared_operand(), Some(&root));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
    }

    #[test]
    fn formed_pointer_roots_match_native_values_qualifiers_and_obligations() {
        let _session = crate::kernel::VerificationSession::enter();
        let mut state = ExecutionState::new();
        state
            .locals
            .set("x", crate::kernel::test_terms::int32_literal_value(7));
        let array = Address::symbolic(Variable(1022001));
        state
            .locals
            .set_array_object_at("array", ProgramType::Int32, 4, array.clone());
        state.set_memory(SymbolicMemory::new().with_block(array.base.clone(), 16));
        let pointer = Pointer::new(
            Address::symbolic(Variable(1022000)),
            ProgramType::Int32Pointer,
        );
        let source = ProgramExpression::value(ProgramValue::Pointer(pointer));
        let mut expressions = vec![
            ProgramExpression::value(ProgramValue::typed_pointer(
                Address::null(),
                ProgramType::VoidPointer,
            )),
            source.clone(),
            ProgramExpression::Variable("array".into()),
            ProgramExpression::FunctionAddress("callback".into()),
            ProgramExpression::AddressOf(Box::new(ProgramExpression::Variable("x".into()))),
            ProgramExpression::CheckedObjectAddress(Box::new(ProgramExpression::Variable(
                "x".into(),
            ))),
            ProgramExpression::Subobject {
                pointer: Box::new(source.clone()),
                width: 4,
            },
            ProgramExpression::PointerOffsetBytes {
                pointer: Box::new(source.clone()),
                bytes: 0.into(),
            },
        ];
        for explicit_qualification in [false, true] {
            expressions.push(ProgramExpression::Cast {
                expression: Box::new(source.clone()),
                target_type: ProgramType::UInt8Pointer,
                integer_mode: IntegerCastMode::Standard,
                pointee_struct: None,
                pointee_struct_size: None,
                pointee_volatile: false,
                pointee_constant: false,
                explicit_qualification,
            });
        }
        let assumptions = PureFactContext::new();
        for expression in expressions {
            let expected = super::super::expression::evaluate_native_expression_paths(
                &state,
                &expression,
                &assumptions,
                &mut ExecutionBudget::new(),
            )
            .unwrap();
            let actual = evaluate_expression_value_paths(
                &state,
                &expression,
                &assumptions,
                &mut ExecutionBudget::new(),
            )
            .unwrap();
            assert_eq!(actual.len(), expected.len());
            for (actual, expected) in actual.into_iter().zip(expected) {
                if let ExpressionOutcome::Value(ProgramValue::Pointer(expected_pointer)) =
                    &expected.outcome
                {
                    let ExpressionOutcome::Value(value) = &actual.outcome else {
                        panic!("formed pointer");
                    };
                    let retained = value
                        .shared()
                        .and_then(KernelTerm::pointer_payload)
                        .expect("formed common root");
                    assert!(
                        retained.same_source_payload(expected_pointer.shared()),
                        "{expression:?}"
                    );
                }
                assert_eq!(actual.into_native(), expected, "{expression:?}");
            }
        }
    }

    #[test]
    fn retained_pointer_reads_preserve_freed_value_refusal() {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::symbolic(Variable(1021001));
        let assumptions = PureFactContext::new();
        let memory = SymbolicMemory::new();
        let native = memory.symbolic_pointer_load_here(&cell, ProgramType::Int32Pointer);
        let ProgramValue::Pointer(pointer) = &native else {
            unreachable!()
        };
        // Allocation contracts can name a retained read as their exact base.
        // Value-use refusal consults that base's own freed-block record.
        let base = pointer.address().clone();
        let retained = ExecutionValue::retain_native(native.clone());
        assert!(matches!(
            retained.shared().map(KernelTerm::node),
            Some(KernelTermNode::PointerRead { .. })
        ));
        let memory = memory
            .with_heap_allocation_claim(base.clone(), AllocationSize::int32(4))
            .unwrap();
        let freed = memory.free_heap_block(&base, &assumptions).unwrap();
        let state = ExecutionState::new().with_memory(freed);
        assert_eq!(
            freed_pointer_use(&state, &native, &assumptions),
            Some(UndefinedBehavior::FreedPointerUse)
        );
        let mut path = ExecutionValuePath {
            outcome: ExpressionOutcome::Value(retained),
            facts: Default::default(),
            obligations: vec![],
        };
        refuse_freed_pointer(&state, &mut path, &assumptions);
        assert!(matches!(
            path.outcome,
            ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::FreedPointerUse)
        ));
    }

    #[test]
    fn static_array_addresses_do_not_require_the_callee_local_bindings() {
        let _session = crate::kernel::VerificationSession::enter();
        let functions = crate::languages::c::syntax::parse_functions_for_source(
            "int32 scalar(void) { static int32 values[2]; return values[0]; } \
             struct cell { int32 value; }; \
             int32 aggregate(void) { static struct cell values[2]; return values[0].value; }",
            "statics.c",
        )
        .unwrap();
        for function in &functions {
            let binding = function
                .static_arrays()
                .values()
                .next()
                .map(|object| object.kernel_name())
                .or_else(|| {
                    function
                        .static_aggregate_arrays()
                        .values()
                        .next()
                        .map(|object| object.kernel_name())
                })
                .unwrap();
            let base = ProgramExpression::Variable(binding.clone());
            let bytes = ProgramExpression::Cast {
                expression: Box::new(base.clone()),
                target_type: ProgramType::UInt8Pointer,
                integer_mode: IntegerCastMode::Standard,
                pointee_struct: None,
                pointee_struct_size: None,
                pointee_volatile: false,
                pointee_constant: false,
                explicit_qualification: false,
            };
            for (expression, offset) in [
                (base, 0),
                (bytes.clone(), 0),
                (
                    ProgramExpression::Add(
                        Box::new(bytes),
                        Box::new(ProgramExpression::value(crate::kernel::int32(4))),
                    ),
                    4,
                ),
            ] {
                let paths = evaluate(&expression);
                assert_eq!(paths.len(), 1);
                let ExpressionOutcome::Value(value) = &paths[0].outcome else {
                    panic!("{expression:?}: {:?}", paths[0].outcome);
                };
                let native = value.native();
                let ProgramValue::Pointer(pointer) = native.as_ref() else {
                    panic!("a static array must decay to its address: {native:?}");
                };
                assert_eq!(
                    pointer.address().base,
                    SymbolicMemory::global_pointer(binding).base
                );
                assert_eq!(pointer.address().offset, AddressOffset::constant(offset));
            }
        }
    }

    fn evaluate(expression: &ProgramExpression) -> Vec<ExecutionValuePath> {
        evaluate_expression_value_paths(
            &ExecutionState::new(),
            expression,
            &PureFactContext::new(),
            &mut ExecutionBudget::new(),
        )
        .unwrap()
    }
    #[test]
    fn retained_float_arithmetic_keeps_written_children_through_both_negations() {
        use crate::kernel::{FloatOperandView, KernelFloatType, KernelTermExport, KernelTermNode};
        let _session = crate::kernel::VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let variable =
                |v| ProgramExpression::value(format.value(OldMachineTerm::var(Variable(v))));
            for negate in [ProgramExpression::FloatNegate, ProgramExpression::Negate] {
                let expression = negate(Box::new(ProgramExpression::Subtract(
                    Box::new(variable(10993901)),
                    Box::new(variable(10993902)),
                )));
                let exports = KernelTermExport::float_export_count();
                let paths = evaluate(&expression);
                let [
                    ExpressionPath {
                        outcome: ExpressionOutcome::Value(ExecutionValue::Shared(root)),
                        ..
                    },
                ] = paths.as_slice()
                else {
                    panic!("expected one retained float result");
                };
                let KernelTermNode::FloatNegate { operand } = root.node() else {
                    panic!("expected negation");
                };
                let KernelTermNode::FloatBinary {
                    operator,
                    arguments,
                } = operand.node()
                else {
                    panic!("expected subtraction");
                };
                assert_eq!(*operator, FloatBinaryOperator::Subtract);
                assert_eq!(
                    arguments
                        .each_ref()
                        .map(|arg| FloatOperandView::from_shared(arg).unwrap().variable()),
                    [Some(Variable(10993901)), Some(Variable(10993902))]
                );
                assert_eq!(
                    FloatOperandView::from_shared(root).unwrap().format(),
                    format
                );
                assert_eq!(KernelTermExport::float_export_count(), exports);
            }
        }
    }

    #[test]
    fn program_capture_keeps_a_declared_leaf_distinct_from_its_read() {
        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new());
        let variable = crate::kernel::eval::load_variable_for_exact_cell(
            &point,
            &Address::null(),
            LoadKind::Int32,
            4,
        );
        let word = OldMachineTerm::var(variable);
        let read = KernelTermImport::default().machine(MachineIntegerType::Int32, &word);
        let declared = KernelTerm::variable(
            crate::kernel::KernelType::Program(ProgramType::Int32),
            variable,
        );
        assert_ne!(read, declared);
        for (input, expected) in [
            (ExecutionValue::Shared(read.clone()), read),
            (ExecutionValue::Native(crate::kernel::int32(word)), declared),
        ] {
            let paths = evaluate(&ProgramExpression::value(input));
            assert!(
                matches!(&paths[0].outcome, ExpressionOutcome::Value(value) if value.shared()==Some(&expected))
            );
        }
    }

    #[test]
    fn program_value_expression_keeps_its_producer_and_refuses_an_invalid_wide_cast() {
        use crate::kernel::{KernelTermExport, KernelType, MachineCastSpelling};
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let variable =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(991108));
        let root = KernelTerm::machine_binary_shared(
            format,
            Op::Add,
            [variable, KernelTerm::machine_word(format, 1)],
        );
        let invalid = KernelTerm::machine_cast_shared(
            MachineCastSpelling::Generic,
            MachineIntegerType::Int128,
            MachineIntegerType::UInt128,
            root.clone(),
        );
        let exports = KernelTermExport::machine_export_count();
        let evaluate_root =
            |root| evaluate(&ProgramExpression::value(ExecutionValue::Shared(root)));
        let accepted = evaluate_root(root.clone());
        assert!(
            matches!(&accepted[0].outcome, ExpressionOutcome::Value(ExecutionValue::Shared(result)) if result == &root)
        );
        assert!(matches!(
            &evaluate_root(invalid.clone())[0].outcome,
            ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch)
        ));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!root.has_cached_machine_leaf());
        assert!(!invalid.has_cached_machine_leaf());
    }

    #[test]
    fn machine_leaf_paths_preserve_written_bits_format_and_variable() {
        use crate::kernel::{KernelType, WrittenMachineLeaf};
        use MachineIntegerType::*;
        let _session = crate::kernel::VerificationSession::enter();
        let variable = Variable(991107);
        for format in [
            Int8, UInt8, Int16, UInt16, Int32, UInt32, Int64, UInt64, Int128, UInt128,
        ] {
            let bits = format.format().mask();
            for (value, expected) in [
                (
                    format
                        .value_from_term(OldMachineTerm::literal_word(format, bits))
                        .expect("written test value"),
                    WrittenMachineLeaf::Literal(format, bits),
                ),
                (
                    format
                        .value_from_term(OldMachineTerm::var(variable))
                        .expect("written test value"),
                    WrittenMachineLeaf::Variable(variable),
                ),
            ] {
                let paths = evaluate(&ProgramExpression::value(value.clone()));
                let ExpressionOutcome::Value(result) = &paths[0].outcome else {
                    panic!("expected integer value");
                };
                let root = result.shared().expect("machine leaf producer");
                assert_eq!(root.ty(), &KernelType::Program(value.program_type()));
                assert_eq!(result.machine().unwrap().1.written_leaf(), Some(expected));
                let exports = crate::kernel::KernelTermExport::machine_export_count();
                assert_eq!(result.clone().into_native(), value);
                assert_eq!(
                    crate::kernel::KernelTermExport::machine_export_count(),
                    exports
                );
            }
        }
        // A stored unsigned word can retain the signed spelling of its bits.
        let value = ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
            OldMachineTerm::constant(u32::MAX),
        ));
        let result = ExecutionValue::retain_native(value.clone());
        assert_eq!(
            result.machine().unwrap().1.written_leaf(),
            Some(WrittenMachineLeaf::Literal(Int32, u128::from(u32::MAX))),
        );
        assert_eq!(result.into_native(), value);
    }

    #[test]
    fn retained_execution_unsigned_operators_match_native_roots() {
        for format in [MachineIntegerType::UInt32, MachineIntegerType::UInt64] {
            let wrap = |term| match format {
                MachineIntegerType::UInt32 => {
                    ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(term))
                }
                MachineIntegerType::UInt64 => {
                    ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(term))
                }
                _ => unreachable!(),
            };
            let constant = |n| {
                if format == MachineIntegerType::UInt32 {
                    OldMachineTerm::uint32_constant(n as u32)
                } else {
                    OldMachineTerm::uint64_constant(n)
                }
            };
            let variable = OldMachineTerm::var(Variable(991101));
            let terms = [
                constant(0),
                constant(1),
                constant(u64::MAX),
                variable.clone(),
                OldMachineTerm::machine_binary(format, Op::Add, variable.clone(), constant(2)),
                OldMachineTerm::machine_binary(format, Op::Subtract, variable.clone(), constant(2)),
            ];
            for op in [Op::Add, Op::Subtract, Op::Multiply] {
                for left in &terms {
                    for right in &terms {
                        let a = ExecutionValue::from(wrap(left.clone()));
                        let b = ExecutionValue::from(wrap(right.clone()));
                        let result = retained_binary(op, &a, &b).unwrap();
                        assert_eq!(
                            result.into_native(),
                            wrap(OldMachineTerm::machine_binary(
                                format,
                                op,
                                left.clone(),
                                right.clone()
                            )),
                            "{format:?} {op:?}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn retained_execution_conditional_keeps_selected_value_without_export() {
        let expression = ProgramExpression::Ternary {
            condition: Box::new(ProgramExpression::value(
                crate::kernel::test_terms::int32_literal_value(1),
            )),
            then_branch: Box::new(ProgramExpression::BitwiseXor(
                Box::new(ProgramExpression::value(ProgramValue::UInt32(
                    crate::kernel::RetainedUInt32::from_written_word(OldMachineTerm::var(
                        Variable(991103),
                    )),
                ))),
                Box::new(ProgramExpression::value(ProgramValue::UInt32(
                    crate::kernel::RetainedUInt32::from_written_word(
                        OldMachineTerm::uint32_constant(7),
                    ),
                ))),
            )),
            else_branch: Box::new(ProgramExpression::Variable("not_evaluated".into())),
        };
        let exports = KernelTermExport::machine_export_count();
        let paths = evaluate(&expression);
        assert_eq!(paths.len(), 1);
        assert!(matches!(
            paths[0].outcome,
            ExpressionOutcome::Value(ref value) if matches!(value, ExecutionValue::Shared(_))
        ));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn pointer_conditional_paths_keep_scoped_facts_and_complete_values() {
        let _session = crate::kernel::VerificationSession::enter();
        let left = ProgramValue::Pointer(Pointer::new(
            Address::symbolic(Variable(1026200)),
            ProgramType::Int32Pointer,
        ));
        let right = ProgramValue::Pointer(Pointer::new(
            Address::symbolic(Variable(1026201)),
            ProgramType::Int32Pointer,
        ));
        let expression = ProgramExpression::Ternary {
            condition: Box::new(ProgramExpression::value(
                crate::kernel::test_terms::int32_variable_value(1026202),
            )),
            then_branch: Box::new(ProgramExpression::value(left)),
            else_branch: Box::new(ProgramExpression::value(right)),
        };
        let actual = evaluate(&expression);
        let expected = evaluate_program_expression_paths(
            &ExecutionState::new(),
            &expression,
            &PureFactContext::new(),
            &mut ExecutionBudget::new(),
        )
        .unwrap();
        assert_eq!(actual.len(), 2);
        for (path, native) in actual.into_iter().zip(expected) {
            let ExpressionOutcome::Value(value) = &path.outcome else {
                panic!("pointer result")
            };
            assert!(value.shared().is_some());
            assert!(matches!(
                &native.outcome,
                ExpressionOutcome::Value(ProgramValue::Pointer(_))
            ));
            assert_eq!(path.into_native(), native);
        }
    }

    #[test]
    fn program_bitwise_not_uses_the_typed_operand_and_preserves_c_promotions() {
        use MachineIntegerType::*;
        let _session = crate::kernel::VerificationSession::enter();
        for format in [Int8, UInt16, Int32, UInt32, Int64, UInt64] {
            let value = format
                .value_from_term(OldMachineTerm::var(Variable(991109)))
                .expect("written test value");
            let expression =
                ProgramExpression::BitwiseNot(Box::new(ProgramExpression::value(value.clone())));
            let expected = apply_program_bitwise_not(value, ExecutionFacts::new(), vec![]);
            let exports = crate::kernel::KernelTermExport::machine_export_count();
            let paths = evaluate(&expression);
            let ExpressionOutcome::Value(result) = &paths[0].outcome else {
                panic!("expected bitwise result")
            };
            assert!(result.shared().is_some());
            assert_eq!(
                crate::kernel::KernelTermExport::machine_export_count(),
                exports
            );
            assert_eq!(
                paths
                    .into_iter()
                    .map(ExecutionValuePath::into_native)
                    .collect::<Vec<_>>(),
                expected
            );
        }
    }

    fn written_boolean_match() -> OldMachineTerm {
        use crate::kernel::{AlgebraicBitvectorMatchArm, KernelMatch};

        OldMachineTerm::AlgebraicMatch {
            scrutinee: Box::new(KernelMatch::test_scrutinee(vec![])),
            arms: vec![AlgebraicBitvectorMatchArm {
                variant: "Arm".into(),
                bindings: vec![],
                binding_names: Default::default(),
                body: OldMachineTerm::literal_word(MachineIntegerType::UInt8, 2),
            }],
        }
    }

    #[test]
    fn program_bitwise_not_promotes_bool_match_without_assembling_arms() {
        use crate::kernel::{KernelMatch, KernelTermExport, MachineUnaryOp};

        let _session = crate::kernel::VerificationSession::enter();
        let written = written_boolean_match();
        let matched = KernelTermImport::default().boolean_word_match(&written);
        let truth = matched.boolean_match_truth().unwrap();
        let expression = ProgramExpression::BitwiseNot(Box::new(ProgramExpression::value(
            ExecutionValue::Shared(matched),
        )));
        let exports = KernelTermExport::machine_export_count();
        let arm_outputs = KernelMatch::scalar_output_count();
        let paths = evaluate(&expression);
        let [
            ExecutionValuePath {
                outcome: ExpressionOutcome::Value(value),
                ..
            },
        ] = paths.as_slice()
        else {
            panic!("expected one retained bitwise result");
        };
        let (MachineIntegerType::Int32, MachineUnaryOp::BitwiseNot, operand) =
            value.machine().unwrap().1.unary().unwrap()
        else {
            panic!("expected Int32 bitwise complement");
        };
        assert!(matches!(operand, MachineOperandView::Shared(root)
            if matches!(root.node(), KernelTermNode::BoolCast { operand, .. } if operand == &truth)));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
        assert_eq!(
            paths
                .into_iter()
                .map(ExecutionValuePath::into_native)
                .collect::<Vec<_>>(),
            apply_program_bitwise_not(
                ProgramValue::from_written_bool(written),
                ExecutionFacts::new(),
                vec![]
            ),
        );
    }

    #[test]
    fn program_binary_bitwise_promotes_bool_match_without_assembling_arms() {
        use crate::kernel::{KernelMatch, KernelTermExport};

        for operation in [
            BitwiseOperation::And,
            BitwiseOperation::Or,
            BitwiseOperation::Xor,
        ] {
            for reversed in [false, true] {
                let _session = crate::kernel::VerificationSession::enter();
                let written = written_boolean_match();
                let matched = KernelTermImport::default().boolean_word_match(&written);
                let unsigned =
                    ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                        OldMachineTerm::var(Variable(991_110)),
                    ));
                let mut retained = [ExecutionValue::Shared(matched), unsigned.clone().into()];
                let mut native = [ProgramValue::from_written_bool(written), unsigned];
                if reversed {
                    retained.reverse();
                    native.reverse();
                }
                let [left, right] = retained.map(|value| Box::new(ProgramExpression::value(value)));
                let expression = match operation {
                    BitwiseOperation::And => ProgramExpression::BitwiseAnd(left, right),
                    BitwiseOperation::Or => ProgramExpression::BitwiseOr(left, right),
                    BitwiseOperation::Xor => ProgramExpression::BitwiseXor(left, right),
                };
                let exports = KernelTermExport::machine_export_count();
                let arm_outputs = KernelMatch::scalar_output_count();
                let paths = evaluate(&expression);
                assert!(matches!(&paths[..], [path] if matches!(&path.outcome,
                    ExpressionOutcome::Value(value)
                        if value.program_type() == ProgramType::UInt32 && value.shared().is_some())));
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
                let [left, right] = native;
                assert_eq!(
                    paths
                        .into_iter()
                        .map(ExecutionValuePath::into_native)
                        .collect::<Vec<_>>(),
                    apply_program_bitwise_binary(
                        left,
                        right,
                        ExecutionFacts::new(),
                        vec![],
                        &PureFactContext::new(),
                        operation
                    ),
                    "reversed = {reversed}",
                );
            }
        }
    }

    #[test]
    fn retained_execution_bitwise_formats_match_native() {
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let left = format.symbolic_value(Variable(991104));
            let right = format.symbolic_value(Variable(991105));
            for (op, operation) in [
                (Op::BitwiseAnd, BitwiseOperation::And),
                (Op::BitwiseOr, BitwiseOperation::Or),
                (Op::BitwiseXor, BitwiseOperation::Xor),
            ] {
                let retained =
                    retained_binary(op, &left.clone().into(), &right.clone().into()).unwrap();
                let expected = apply_program_bitwise_binary(
                    left.clone(),
                    right.clone(),
                    ExecutionFacts::new(),
                    Vec::new(),
                    &PureFactContext::new(),
                    operation,
                );
                assert_eq!(
                    ExpressionOutcome::Value(retained.into_native()),
                    expected[0].outcome
                );
            }
        }
    }

    #[test]
    fn retained_execution_order_comparisons_match_native_paths() {
        for (left, right) in [(0, 1), (1, 0), (u32::MAX, 0), (7, 7)] {
            for (operator, expression) in [
                (
                    ComparisonOperator::LessThan,
                    ProgramExpression::LessThan as fn(_, _) -> _,
                ),
                (ComparisonOperator::LessEqual, ProgramExpression::LessEqual),
                (
                    ComparisonOperator::GreaterThan,
                    ProgramExpression::GreaterThan,
                ),
                (
                    ComparisonOperator::GreaterEqual,
                    ProgramExpression::GreaterEqual,
                ),
            ] {
                let left = ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                    OldMachineTerm::uint32_constant(left),
                ));
                let right = ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                    OldMachineTerm::uint32_constant(right),
                ));
                let result = evaluate(&expression(
                    Box::new(ProgramExpression::value(left.clone())),
                    Box::new(ProgramExpression::value(right.clone())),
                ));
                let expected = super::super::operators::apply_program_comparison(
                    &ExecutionState::new(),
                    operator,
                    left,
                    right,
                    None,
                    None,
                    ExecutionFacts::new(),
                    Vec::new(),
                    &PureFactContext::new(),
                );
                assert_eq!(
                    result
                        .into_iter()
                        .map(|path| path.map_value(ExecutionValue::into_native))
                        .collect::<Vec<_>>(),
                    expected
                );
            }
        }
    }

    #[test]
    fn retained_execution_comparison_reads_shared_operands_without_export() {
        let format = MachineIntegerType::UInt32;
        let mut left = ExecutionValue::from(format.symbolic_value(Variable(991106)));
        for _ in 0..32 {
            left = retained_binary(
                Op::Multiply,
                &left,
                &ExecutionValue::from(ProgramValue::UInt32(
                    crate::kernel::RetainedUInt32::from_written_word(
                        OldMachineTerm::uint32_constant(3),
                    ),
                )),
            )
            .unwrap();
        }
        let exports = KernelTermExport::machine_export_count();
        assert!(
            retained_comparison(
                ComparisonOperator::LessThan,
                &left,
                &ExecutionValue::from(ProgramValue::UInt32(
                    crate::kernel::RetainedUInt32::from_written_word(
                        OldMachineTerm::uint32_constant(10)
                    )
                ))
            )
            .is_some()
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_wide_comparisons_preserve_signedness_and_complement_without_export() {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new();
        for (format, expected) in [
            (MachineIntegerType::Int128, true),
            (MachineIntegerType::UInt128, false),
        ] {
            let literal = |bits| {
                Box::new(ProgramExpression::value(ExecutionValue::Shared(
                    KernelTerm::machine_word(format, bits),
                )))
            };
            let exports = KernelTermExport::machine_export_count();
            let paths = evaluate(&ProgramExpression::LessThan(literal(1 << 127), literal(0)));
            assert_eq!(paths.len(), 1);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(
                paths[0]
                    .outcome
                    .clone()
                    .map_value(ExecutionValue::into_native),
                ExpressionOutcome::Value(int32(u32::from(expected)))
            );

            let variable = Variable(991109);
            let operand = || {
                Box::new(ProgramExpression::value(ExecutionValue::Shared(
                    KernelTerm::variable(
                        crate::kernel::KernelType::Program(format.program_type()),
                        variable,
                    ),
                )))
            };
            let against_zero = ProgramExpression::LessThan(operand(), literal(0));
            let observed =
                IntegerTerm::from_machine(format, OldMachineTerm::var(variable)).unwrap();
            let opposite = crate::kernel::IntegerComparisonOperator::GreaterEqual
                .condition(observed.clone(), IntegerTerm::constant(0.into()));
            let assumptions = PureFactContext::new()
                .assume_proposition(Proposition::condition_is(opposite, true));
            let exports = KernelTermExport::machine_export_count();
            let paths = evaluate_expression_value_paths(
                &state,
                &against_zero,
                &assumptions,
                &mut ExecutionBudget::new(),
            )
            .unwrap();
            assert_eq!(paths.len(), 1);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(
                paths[0]
                    .outcome
                    .clone()
                    .map_value(ExecutionValue::into_native),
                ExpressionOutcome::Value(int32(0))
            );

            let equal = ProgramExpression::Equal(operand(), literal(0));
            let opposite = crate::kernel::IntegerComparisonOperator::NotEqual
                .condition(observed, IntegerTerm::constant(0.into()));
            let assumptions = PureFactContext::new()
                .assume_proposition(Proposition::condition_is(opposite, true));
            let exports = KernelTermExport::machine_export_count();
            let paths = evaluate_expression_value_paths(
                &state,
                &equal,
                &assumptions,
                &mut ExecutionBudget::new(),
            )
            .unwrap();
            assert_eq!(paths.len(), 1);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(
                paths[0]
                    .outcome
                    .clone()
                    .map_value(ExecutionValue::into_native),
                ExpressionOutcome::Value(int32(0))
            );
        }
    }

    #[test]
    fn retained_wide_division_keeps_native_guards_and_the_typed_result() {
        let _session = crate::kernel::VerificationSession::enter();
        let variables = [Variable(991112), Variable(991113)];
        for format in [MachineIntegerType::Int128, MachineIntegerType::UInt128] {
            for remainder in [false, true] {
                let [left, right] = variables.map(|variable| {
                    Box::new(ProgramExpression::value(ExecutionValue::Shared(
                        KernelTerm::variable(
                            crate::kernel::KernelType::Program(format.program_type()),
                            variable,
                        ),
                    )))
                });
                let expression = if remainder {
                    ProgramExpression::Remainder(left, right)
                } else {
                    ProgramExpression::Divide(left, right)
                };
                let exports = KernelTermExport::machine_export_count();
                let retained = evaluate(&expression);
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert!(retained.iter().any(|path| matches!(
                    &path.outcome,
                    ExpressionOutcome::Value(ExecutionValue::Shared(root))
                        if matches!(root.node(), KernelTermNode::IntegerToMachine { destination, .. }
                            if *destination == format)
                )));

                let [left, right] = variables.map(|variable| {
                    format
                        .value_from_term(OldMachineTerm::var(variable))
                        .unwrap()
                });
                let native = if remainder {
                    super::super::operators::apply_program_remainder
                } else {
                    super::super::operators::apply_program_divide
                };
                let expected = native(
                    left,
                    right,
                    ExecutionFacts::new(),
                    Vec::new(),
                    &PureFactContext::new(),
                );
                assert_eq!(
                    retained
                        .into_iter()
                        .map(ExpressionPath::into_native)
                        .collect::<Vec<_>>(),
                    expected
                );
            }
        }
    }

    #[test]
    fn retained_wide_multiply_keeps_certified_bounds_without_export() {
        let _session = crate::kernel::VerificationSession::enter();
        let left = Variable(991114);
        let right = Variable(991115);
        for right_format in [MachineIntegerType::Int128, MachineIntegerType::UInt64] {
            let operand = |format: MachineIntegerType, variable| {
                Box::new(ProgramExpression::value(ExecutionValue::Shared(
                    KernelTerm::variable(
                        crate::kernel::KernelType::Program(format.program_type()),
                        variable,
                    ),
                )))
            };
            let expression = ProgramExpression::Multiply(
                operand(MachineIntegerType::Int128, left),
                operand(right_format, right),
            );
            let exports = KernelTermExport::machine_export_count();
            let retained = evaluate(&expression);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(retained.iter().any(|path| matches!(&path.outcome,
                ExpressionOutcome::Value(ExecutionValue::Shared(root))
                    if matches!(root.node(), KernelTermNode::IntegerToMachine {
                        destination: MachineIntegerType::Int128, ..
                    })
            )));
            let expected = super::super::operators::apply_program_multiply(
                MachineIntegerType::Int128.symbolic_value(left),
                right_format.symbolic_value(right),
                ExecutionFacts::new(),
                Vec::new(),
                &PureFactContext::new(),
            );
            assert_eq!(
                retained
                    .into_iter()
                    .map(ExpressionPath::into_native)
                    .collect::<Vec<_>>(),
                expected,
            );
        }
    }

    #[test]
    fn signed_subtraction_preserves_the_value_and_overflow_paths() {
        let _session = crate::kernel::VerificationSession::enter();
        for (left, right) in [
            (OldMachineTerm::constant(5), OldMachineTerm::constant(3)),
            (
                OldMachineTerm::constant(i32::MIN as u32),
                OldMachineTerm::constant(1),
            ),
            (
                OldMachineTerm::var(Variable(991110)),
                OldMachineTerm::constant(1),
            ),
        ] {
            let expr = |word| Box::new(ProgramExpression::value(crate::kernel::int32(word)));
            let paths = evaluate(&ProgramExpression::Subtract(
                expr(left.clone()),
                expr(right.clone()),
            ));
            for path in &paths {
                if let ExpressionOutcome::Value(value) = &path.outcome {
                    assert!(value.shared().is_some());
                }
            }
            let expected = super::super::operators::apply_program_int32_subtract(
                left,
                right,
                ExecutionFacts::new(),
                vec![],
                &PureFactContext::new(),
            );
            assert_eq!(
                paths
                    .into_iter()
                    .map(ExecutionValuePath::into_native)
                    .collect::<Vec<_>>(),
                expected
            );
        }
    }

    #[test]
    fn signed_wide_arithmetic_preserves_checked_paths_and_retained_results() {
        let _session = crate::kernel::VerificationSession::enter();
        for (left, right) in [
            (
                OldMachineTerm::int64_constant(-5),
                OldMachineTerm::int64_constant(3),
            ),
            (
                OldMachineTerm::int64_constant(i64::MAX),
                OldMachineTerm::int64_constant(2),
            ),
            (
                OldMachineTerm::int64_constant(i64::MIN),
                OldMachineTerm::int64_constant(1),
            ),
            (
                OldMachineTerm::var(Variable(991113)),
                OldMachineTerm::int64_constant(3),
            ),
        ] {
            let expr = |word| {
                Box::new(ProgramExpression::value(ProgramValue::Int64(
                    crate::kernel::RetainedInt64::from_test_word(word),
                )))
            };
            for build in [
                ProgramExpression::Add,
                ProgramExpression::Subtract,
                ProgramExpression::Multiply,
            ] {
                let operation = build(expr(left.clone()), expr(right.clone()));
                let expected = super::super::expression::evaluate_native_expression_paths(
                    &ExecutionState::new(),
                    &operation,
                    &PureFactContext::new(),
                    &mut ExecutionBudget::new(),
                )
                .unwrap();
                let actual = evaluate(&operation);
                for path in &actual {
                    if let ExpressionOutcome::Value(value) = &path.outcome {
                        assert!(value.shared().is_some());
                    }
                }
                assert_eq!(
                    actual
                        .into_iter()
                        .map(ExecutionValuePath::into_native)
                        .collect::<Vec<_>>(),
                    expected
                );
            }
        }
    }

    #[test]
    fn retained_execution_preserves_signed_overflow_and_unbound_errors() {
        let overflow = ProgramExpression::Add(
            Box::new(ProgramExpression::value(
                crate::kernel::test_terms::int32_literal_value(i32::MAX as u32),
            )),
            Box::new(ProgramExpression::value(
                crate::kernel::test_terms::int32_literal_value(1),
            )),
        );
        assert!(
            evaluate(&overflow)
                .iter()
                .any(|path| matches!(path.outcome, ExpressionOutcome::UndefinedBehavior(_)))
        );
        let missing = ProgramExpression::Multiply(
            Box::new(ProgramExpression::Variable("missing".into())),
            Box::new(ProgramExpression::value(ProgramValue::UInt32(
                crate::kernel::RetainedUInt32::from_written_word(OldMachineTerm::uint32_constant(
                    2,
                )),
            ))),
        );
        assert!(matches!(&evaluate(&missing)[0].outcome,
            ExpressionOutcome::RuntimeError(RuntimeError::UnboundVariable(name)) if name == "missing"));
        assert!(
            retained_binary(
                Op::Add,
                &crate::kernel::test_terms::int32_literal_value(1).into(),
                &ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                    OldMachineTerm::uint32_constant(1)
                ))
                .into()
            )
            .is_none()
        );
    }

    #[test]
    fn retained_bitwise_and_preserves_tag_facts_and_missing_bound_refusals() {
        let _session = crate::kernel::VerificationSession::enter();
        let word = OldMachineTerm::var(Variable(998272));
        let tag = OldMachineTerm::var(Variable(998273));
        let lower = StoredConditionTerm::signed_less_equal(0u32.into(), tag.clone());
        let upper = StoredConditionTerm::signed_less_equal(tag.clone(), 1u32.into());
        let empty = PureFactContext::new();
        let nonnegative = empty.clone().assume_condition_field(lower, true);
        let bounded = nonnegative
            .clone()
            .assume_condition_field(upper.clone(), true);
        let upper_only = empty.clone().assume_condition_field(upper, true);
        let left = ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(
            OldMachineTerm::uint64_bitwise_or(word.clone(), OldMachineTerm::uint64_from_int32(tag)),
        ));
        let right = ProgramValue::UInt64(crate::kernel::RetainedUInt64::literal(!3));
        let added = ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(
            OldMachineTerm::uint64_add(word.clone(), OldMachineTerm::uint64_constant(1)),
        ));
        let clear = empty.clone().assume_condition_field(
            StoredConditionTerm::uint64_equal(
                OldMachineTerm::uint64_bitwise_and(word, OldMachineTerm::uint64_constant(1)),
                OldMachineTerm::uint64_constant(0),
            ),
            true,
        );
        for (left, context, count) in [
            (left.clone(), &empty, 0),
            (left.clone(), &nonnegative, 0),
            (left.clone(), &upper_only, 0),
            (left, &bounded, 1),
            (added.clone(), &empty, 0),
            (added, &clear, 1),
        ] {
            let expression = ProgramExpression::BitwiseAnd(
                Box::new(ProgramExpression::value(left.clone())),
                Box::new(ProgramExpression::value(right.clone())),
            );
            let expected = apply_program_bitwise_binary(
                left.clone(),
                right.clone(),
                ExecutionFacts::new(),
                Vec::new(),
                context,
                BitwiseOperation::And,
            );
            let exports = KernelTermExport::machine_export_count();
            let actual = evaluate_expression_value_paths(
                &ExecutionState::new(),
                &expression,
                context,
                &mut ExecutionBudget::new(),
            )
            .unwrap();
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(actual.len(), 1);
            assert_eq!(actual[0].facts.len(), count);
            assert_eq!(actual[0].facts.len(), expected[0].facts.len());
            assert_eq!(
                actual[0]
                    .outcome
                    .clone()
                    .map_value(ExecutionValue::into_native),
                expected[0].outcome
            );
            for (actual, expected) in actual[0].facts.iter().zip(expected[0].facts.iter()) {
                let actual =
                    crate::kernel::proof::proposition_identity_key(actual.proposition()).unwrap();
                let expected =
                    crate::kernel::proof::proposition_identity_key(expected.proposition()).unwrap();
                assert_eq!(actual, expected);
            }
        }
    }

    fn narrow_expression(
        expression: ProgramExpression,
        target_type: ProgramType,
    ) -> ProgramExpression {
        ProgramExpression::Cast {
            expression: Box::new(expression),
            target_type,
            integer_mode: IntegerCastMode::NarrowArithmetic,
            pointee_struct: None,
            pointee_struct_size: None,
            pointee_volatile: false,
            pointee_constant: false,
            explicit_qualification: false,
        }
    }

    #[test]
    fn execution_narrow_complement_retains_its_operand_and_rejects_other_formats() {
        use MachineIntegerType as T;
        let _session = crate::kernel::VerificationSession::enter();
        for format in [T::Int8, T::UInt8, T::Int16, T::UInt16] {
            let variable = crate::kernel::KernelTerm::variable(
                crate::kernel::KernelType::Program(format.program_type()),
                Variable(998325),
            );
            for value in [
                crate::kernel::ExecutionValue::Shared(variable.clone()),
                crate::kernel::ExecutionValue::Shared(KernelTerm::written_machine_literal(
                    T::Int32,
                    (1 << 96) + 3,
                )),
                crate::kernel::test_terms::int32_literal_value(3).into(),
                crate::kernel::int32(OldMachineTerm::uint32_constant(3)).into(),
                ProgramValue::uint64_literal(3).into(),
            ] {
                let expression = narrow_expression(
                    ProgramExpression::BitwiseNot(Box::new(ProgramExpression::Value(value.into()))),
                    format.program_type(),
                );
                let before = KernelTermExport::machine_export_count();
                let actual = evaluate(&expression);
                assert_eq!(KernelTermExport::machine_export_count(), before);
                if let ExpressionOutcome::Value(value) = &actual[0].outcome {
                    let root = value.shared().expect("retained complement");
                    if let KernelTermNode::MachineUnary { operand, .. } = root.node() {
                        assert_eq!(operand, &variable);
                    }
                }
                let expected = super::super::expression::evaluate_native_expression_paths(
                    &ExecutionState::new(),
                    &expression,
                    &PureFactContext::new(),
                    &mut ExecutionBudget::new(),
                )
                .unwrap();
                assert_eq!(
                    actual
                        .into_iter()
                        .map(ExecutionValuePath::into_native)
                        .collect::<Vec<_>>(),
                    expected
                );
            }
        }
    }

    #[test]
    fn c_arithmetic_promotes_each_written_word_before_checking_its_result() {
        use MachineIntegerType as T;
        let _session = crate::kernel::VerificationSession::enter();
        for (left, right, expected_format) in [
            (T::Int8, T::UInt16, T::Int32),
            (T::UInt16, T::UInt32, T::UInt32),
            (T::UInt32, T::Int64, T::Int64),
            (T::Int64, T::UInt64, T::UInt64),
            (T::Int32, T::UInt32, T::UInt32),
        ] {
            let a = ProgramExpression::value(
                left.value_from_term(OldMachineTerm::var(Variable(998380)))
                    .expect("written test value"),
            );
            let b = ProgramExpression::value(
                right
                    .value_from_term(OldMachineTerm::var(Variable(998381)))
                    .expect("written test value"),
            );
            for build in [
                ProgramExpression::Add,
                ProgramExpression::Subtract,
                ProgramExpression::Multiply,
                ProgramExpression::Divide,
                ProgramExpression::Remainder,
                ProgramExpression::BitwiseXor,
            ] {
                let expression = build(Box::new(a.clone()), Box::new(b.clone()));
                let paths = evaluate(&expression);
                for path in &paths {
                    if let ExpressionOutcome::Value(value) = &path.outcome {
                        assert_eq!(value.program_type(), expected_format.program_type());
                        assert!(value.shared().is_some());
                    }
                }
                let native = super::super::expression::evaluate_native_expression_paths(
                    &ExecutionState::new(),
                    &expression,
                    &PureFactContext::new(),
                    &mut ExecutionBudget::new(),
                )
                .unwrap();
                assert_eq!(
                    paths
                        .into_iter()
                        .map(ExecutionValuePath::into_native)
                        .collect::<Vec<_>>(),
                    native,
                    "{expression:?}"
                );
            }
        }
    }

    #[test]
    fn signed_word_execution_keeps_increment_guards_and_checked_negation() {
        let _session = crate::kernel::VerificationSession::enter();
        let signed = MachineIntegerType::Int32;
        let base = KernelTerm::variable(
            crate::kernel::KernelType::Program(ProgramType::Int32),
            Variable(998370),
        );
        let add = |left: KernelTerm, bits: u32| {
            KernelTerm::machine_binary_shared(
                signed,
                Op::Add,
                [left, KernelTerm::machine_word(signed, bits.into())],
            )
        };
        let source = add(add(base, 3), 2);
        let operand = || {
            Box::new(ProgramExpression::Value(
                ExecutionValue::Shared(source.clone()).into(),
            ))
        };
        let one = || Box::new(ProgramExpression::value(int32(1)));
        let min = || {
            Box::new(ProgramExpression::value(ProgramValue::Int64(
                crate::kernel::RetainedInt64::from_test_word(OldMachineTerm::int64_constant(
                    i64::MIN,
                )),
            )))
        };
        for expression in [
            ProgramExpression::Add(operand(), one()),
            ProgramExpression::Multiply(operand(), one()),
            ProgramExpression::Negate(operand()),
            ProgramExpression::Negate(min()),
        ] {
            let paths = evaluate(&expression);
            for path in &paths {
                if let ExpressionOutcome::Value(value) = &path.outcome {
                    assert!(value.shared().is_some());
                }
            }
            let native = super::super::expression::evaluate_native_expression_paths(
                &ExecutionState::new(),
                &expression,
                &PureFactContext::new(),
                &mut ExecutionBudget::new(),
            )
            .unwrap();
            assert_eq!(
                paths
                    .into_iter()
                    .map(ExecutionValuePath::into_native)
                    .collect::<Vec<_>>(),
                native,
                "{expression:?}"
            );
        }
    }

    #[test]
    fn retained_division_and_remainder_preserve_signed_exceptions_and_unsigned_domains() {
        use MachineIntegerType as T;
        let _session = crate::kernel::VerificationSession::enter();
        for format in [T::Int32, T::UInt32, T::Int64, T::UInt64] {
            let word = |bits| {
                ProgramExpression::Value(
                    ExecutionValue::Shared(KernelTerm::machine_word(format, bits)).into(),
                )
            };
            let variable = |id| {
                ProgramExpression::value(
                    format
                        .value_from_term(OldMachineTerm::var(Variable(id)))
                        .expect("written test value"),
                )
            };
            let bits = format.format().bits();
            for (left, right) in [
                (word(1 << (bits - 1)), word((1 << bits) - 1)),
                (word(7), word(0)),
                (word(7), word(3)),
                (variable(998360), variable(998361)),
            ] {
                for build in [ProgramExpression::Divide, ProgramExpression::Remainder] {
                    let expression = build(Box::new(left.clone()), Box::new(right.clone()));
                    let paths = evaluate(&expression);
                    assert!(paths.iter().all(|path| !matches!(
                        path.outcome,
                        ExpressionOutcome::Value(ExecutionValue::Native(_))
                    )));
                    let expected = super::super::expression::evaluate_native_expression_paths(
                        &ExecutionState::new(),
                        &expression,
                        &PureFactContext::new(),
                        &mut ExecutionBudget::new(),
                    )
                    .unwrap();
                    assert_eq!(
                        paths
                            .into_iter()
                            .map(ExecutionValuePath::into_native)
                            .collect::<Vec<_>>(),
                        expected,
                        "{expression:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn c_shift_paths_check_the_full_count_before_forming_the_retained_word() {
        use MachineIntegerType as T;
        let _session = crate::kernel::VerificationSession::enter();
        let variable = |format: MachineIntegerType, id| {
            format
                .value_from_term(OldMachineTerm::var(Variable(id)))
                .expect("written test value")
        };
        for left in [
            variable(T::Int32, 998350),
            variable(T::UInt64, 998351),
            ProgramValue::int64_literal(-1),
            crate::kernel::test_terms::int32_literal_value(i32::MAX as u32),
            ProgramValue::UInt8(crate::kernel::RetainedUInt8::from_written_word(
                OldMachineTerm::narrow_constant(T::UInt8, 3),
            )),
        ] {
            for right in [
                variable(T::Int64, 998352),
                variable(T::UInt32, 998353),
                ProgramValue::UInt64(crate::kernel::RetainedUInt64::literal(1 << 32)),
                crate::kernel::test_terms::int32_literal_value(u32::MAX),
                ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                    OldMachineTerm::uint32_constant(1),
                )),
            ] {
                for build in [ProgramExpression::ShiftLeft, ProgramExpression::ShiftRight] {
                    let expression = build(
                        Box::new(ProgramExpression::value(left.clone())),
                        Box::new(ProgramExpression::value(right.clone())),
                    );
                    let paths = evaluate(&expression);
                    for path in &paths {
                        if let ExpressionOutcome::Value(value) = &path.outcome {
                            assert!(value.shared().is_some());
                        }
                    }
                    let native = super::super::expression::evaluate_native_expression_paths(
                        &ExecutionState::new(),
                        &expression,
                        &PureFactContext::new(),
                        &mut ExecutionBudget::new(),
                    )
                    .unwrap();
                    assert_eq!(
                        paths
                            .into_iter()
                            .map(ExecutionValuePath::into_native)
                            .collect::<Vec<_>>(),
                        native,
                        "{expression:?}"
                    );
                }
            }
        }
    }

    /// A `Bool` shift operand is promoted to `int` and shifted as a retained
    /// word, with the native shift's result and refusals.
    #[test]
    fn a_promoted_bool_shift_operand_keeps_the_native_shift() {
        let _session = crate::kernel::VerificationSession::enter();
        let bools = [
            ProgramValue::bool_constant(true),
            ProgramValue::bool_constant(false),
            ProgramValue::from_written_bool(OldMachineTerm::var(Variable(998_380))),
        ];
        let counts = [0, 1, 30, 31, 32, u32::MAX]
            .map(crate::kernel::test_terms::int32_literal_value)
            .into_iter()
            .chain(bools.clone());
        for (left, right) in bools
            .iter()
            .flat_map(|left| counts.clone().map(move |right| (left.clone(), right)))
            .chain([(
                crate::kernel::test_terms::int32_literal_value(1),
                ProgramValue::bool_constant(true),
            )])
        {
            for build in [ProgramExpression::ShiftLeft, ProgramExpression::ShiftRight] {
                let expression = build(
                    Box::new(ProgramExpression::value(left.clone())),
                    Box::new(ProgramExpression::value(right.clone())),
                );
                let paths = evaluate(&expression);
                for path in &paths {
                    if let ExpressionOutcome::Value(value) = &path.outcome {
                        assert!(value.shared().is_some(), "{expression:?}");
                    }
                }
                let native = super::super::expression::evaluate_native_expression_paths(
                    &ExecutionState::new(),
                    &expression,
                    &PureFactContext::new(),
                    &mut ExecutionBudget::new(),
                )
                .unwrap();
                assert_eq!(
                    paths
                        .into_iter()
                        .map(ExecutionValuePath::into_native)
                        .collect::<Vec<_>>(),
                    native,
                    "{expression:?}"
                );
            }
        }
    }

    #[test]
    fn annotated_narrow_left_shift_keeps_its_word_count_and_native_refusals() {
        use MachineIntegerType as T;
        let _session = crate::kernel::VerificationSession::enter();
        let count = KernelTerm::variable(
            crate::kernel::KernelType::Program(ProgramType::UInt32),
            Variable(998326),
        );
        for format in [T::Int8, T::UInt8, T::Int16, T::UInt16] {
            let narrow = format
                .value_from_term(OldMachineTerm::narrow_constant(format, 0x81))
                .expect("written test value");
            for right in [
                ExecutionValue::Shared(count.clone()),
                crate::kernel::test_terms::int32_literal_value(1).into(),
                ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                    OldMachineTerm::uint32_constant(format.format().bits()),
                ))
                .into(),
                ProgramValue::uint64_literal(1).into(),
                narrow.clone().into(),
            ] {
                let variable_count = right.shared() == Some(&count);
                let expression = narrow_expression(
                    ProgramExpression::ShiftLeft(
                        Box::new(ProgramExpression::value(narrow.clone())),
                        Box::new(ProgramExpression::Value(right.into())),
                    ),
                    format.program_type(),
                );
                let before = KernelTermExport::machine_export_count();
                let paths = evaluate(&expression);
                assert_eq!(KernelTermExport::machine_export_count(), before);
                if variable_count {
                    let ExpressionOutcome::Value(ExecutionValue::Shared(root)) = &paths[0].outcome
                    else {
                        panic!("expected a retained narrow shift");
                    };
                    let KernelTermNode::MachineBinary { arguments, .. } = root.node() else {
                        panic!("expected a symbolic shift");
                    };
                    assert_eq!(arguments[1], count);
                }
                let expected = super::super::expression::evaluate_native_expression_paths(
                    &ExecutionState::new(),
                    &expression,
                    &PureFactContext::new(),
                    &mut ExecutionBudget::new(),
                )
                .unwrap();
                assert_eq!(
                    paths
                        .into_iter()
                        .map(ExecutionValuePath::into_native)
                        .collect::<Vec<_>>(),
                    expected
                );
            }
        }
    }

    #[test]
    fn rust_execution_handoffs_preserve_original_widths_and_refusals() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt8,
            MachineIntegerType::Int16,
            MachineIntegerType::UInt16,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let left = ProgramExpression::value(
                format
                    .value_from_term(OldMachineTerm::var(Variable(998300)))
                    .expect("written test value"),
            );
            for count in [-1i32, 0, 1, 7, 8, 16, 32, 64] {
                let right = ProgramExpression::value(
                    crate::kernel::test_terms::int32_literal_value(count as u32),
                );
                for expression in [
                    ProgramExpression::RustShiftLeft(
                        Box::new(left.clone()),
                        Box::new(right.clone()),
                    ),
                    ProgramExpression::RustShiftRight(
                        Box::new(left.clone()),
                        Box::new(right.clone()),
                    ),
                ] {
                    let actual = evaluate(&expression);
                    let expected = super::super::expression::evaluate_native_expression_paths(
                        &ExecutionState::new(),
                        &expression,
                        &PureFactContext::new(),
                        &mut ExecutionBudget::new(),
                    )
                    .unwrap();
                    assert_eq!(actual.len(), expected.len());
                    for (actual, expected) in actual.into_iter().zip(expected) {
                        assert_eq!(
                            actual.outcome.map_value(ExecutionValue::into_native),
                            expected.outcome
                        );
                        assert_eq!(actual.facts, expected.facts);
                        assert_eq!(actual.obligations.len(), expected.obligations.len());
                        assert!(actual.obligations.iter().all(|debt| !debt.is_assumable()));
                    }
                }
            }
        }
        for format in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt8,
            MachineIntegerType::Int16,
            MachineIntegerType::UInt16,
        ] {
            for right in [
                format
                    .value_from_term(OldMachineTerm::var(Variable(998301)))
                    .expect("written test value"),
                crate::kernel::test_terms::int32_literal_value(3),
                crate::kernel::test_terms::int32_literal_value(70000),
                ProgramValue::uint64_literal(3),
            ] {
                let expression = narrow_expression(
                    ProgramExpression::Add(
                        Box::new(ProgramExpression::value(
                            format
                                .value_from_term(OldMachineTerm::var(Variable(998300)))
                                .expect("written test value"),
                        )),
                        Box::new(ProgramExpression::value(right)),
                    ),
                    format.program_type(),
                );
                let actual = evaluate(&expression);
                let expected = super::super::expression::evaluate_native_expression_paths(
                    &ExecutionState::new(),
                    &expression,
                    &PureFactContext::new(),
                    &mut ExecutionBudget::new(),
                )
                .unwrap();
                assert_eq!(
                    actual
                        .into_iter()
                        .map(|p| p.map_value(ExecutionValue::into_native))
                        .collect::<Vec<_>>(),
                    expected
                );
            }
        }
    }

    #[test]
    fn retained_rust_shift_discharges_only_established_count_domains() {
        let _session = crate::kernel::VerificationSession::enter();
        let count = OldMachineTerm::var(Variable(998302));
        let bound = StoredConditionTerm::unsigned_less_than(
            count.clone(),
            OldMachineTerm::uint32_constant(8),
        );
        let expression = ProgramExpression::RustShiftLeft(
            Box::new(ProgramExpression::value(ProgramValue::Int8(
                crate::kernel::RetainedInt8::from_written_word(OldMachineTerm::var(Variable(
                    998303,
                ))),
            ))),
            Box::new(ProgramExpression::value(ProgramValue::UInt32(
                crate::kernel::RetainedUInt32::from_written_word(count),
            ))),
        );
        let empty = PureFactContext::new();
        let valid = empty.clone().assume_condition_field(bound.clone(), true);
        let invalid = empty.clone().assume_condition_field(bound, false);
        let mut roots = Vec::new();
        for (context, pending) in [(&empty, 1), (&valid, 0), (&invalid, 1)] {
            let paths = evaluate_expression_value_paths(
                &ExecutionState::new(),
                &expression,
                context,
                &mut ExecutionBudget::new(),
            )
            .unwrap();
            assert_eq!(paths.len(), 1);
            assert_eq!(paths[0].obligations.len(), pending);
            roots.push(paths[0].outcome.clone());
        }
        assert!(roots.windows(2).all(|pair| pair[0] == pair[1]));

        let written = |context: PureFactContext| {
            evaluate_expression_value_paths(
                &ExecutionState::new(),
                &expression,
                &context.retaining_written_statement_domains(),
                &mut ExecutionBudget::new(),
            )
            .unwrap()
        };
        let (Ok([before]), Ok([after])) = (
            <[_; 1]>::try_from(written(empty)),
            <[_; 1]>::try_from(written(valid)),
        ) else {
            panic!("written shifts have one prepared value path");
        };
        assert_eq!(before.outcome, after.outcome);
        assert_eq!(before.obligations.len(), 1);
        assert_eq!(before.obligations, after.obligations);
        assert!(after.obligations[0].requires_statement_entry());
    }

    fn machine_handoff_caller(rust: bool) -> ExecutionState {
        let format = if rust {
            MachineIntegerType::UInt8
        } else {
            MachineIntegerType::UInt32
        };
        let zero = if rust {
            OldMachineTerm::narrow_constant(format, 0)
        } else {
            OldMachineTerm::uint32_constant(0)
        };
        ExecutionState::new().with_local(
            "received",
            format
                .value_from_term(zero)
                .expect("test value admits its written operand"),
        )
    }

    fn complete_machine_handoff_program(
        rust: bool,
        size: usize,
        declared: bool,
    ) -> (ExecutionEnvironment, ProgramStatement) {
        let format = if rust {
            MachineIntegerType::UInt8
        } else {
            MachineIntegerType::UInt32
        };
        let program_type = format.program_type();
        let three = if rust {
            OldMachineTerm::narrow_constant(format, 3)
        } else {
            OldMachineTerm::uint32_constant(3)
        };
        let multiply = ProgramExpression::Multiply(
            Box::new(crate::kernel::program_expression::variable("held")),
            Box::new(ProgramExpression::value(
                format.value_from_term(three).expect("written test value"),
            )),
        );
        let expression = if rust {
            narrow_expression(multiply, program_type)
        } else {
            multiply
        };
        let mut body = program_return(crate::kernel::program_expression::variable("held"));
        for _ in 0..size {
            body = program_seq(program_assign("held", expression.clone()), body);
        }
        if declared {
            body = program_seq(
                program_declare("held", program_type),
                program_seq(
                    program_assign("held", crate::kernel::program_expression::variable("x")),
                    body,
                ),
            );
        }
        let helper = program_function(
            program_type,
            "machine_handoff",
            vec![program_parameter(
                if declared { "x" } else { "held" },
                program_type,
            )],
            body,
        );
        let environment = ExecutionEnvironment::new().with_function(helper.with_inline_body());
        let (mut call, result) = program_call_value(
            0,
            "machine_handoff",
            vec![ProgramExpression::value(
                format
                    .value_from_term(OldMachineTerm::var(Variable(998341)))
                    .expect("written test value"),
            )],
        );
        if !rust && let ProgramStatement::CallResult { result_type, .. } = &mut call {
            // C states its declared return type; Rust retains the callee's.
            *result_type = Some(program_type);
        }
        let statement = program_seq(
            call,
            program_seq(
                program_assign("received", result),
                program_return(crate::kernel::program_expression::variable("received")),
            ),
        );
        (environment, statement)
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.5s in the parallel gate"]
    fn complete_machine_handoffs_keep_roots_across_retained_memory_cells() {
        for rust in [false, true] {
            for size in [16, 64, 256] {
                let _session = crate::kernel::VerificationSession::enter();
                let (environment, statement) = complete_machine_handoff_program(rust, size, true);
                let exports = KernelTermExport::machine_export_count();
                let paths = super::super::statements::execute_execution_statement_paths(
                    &machine_handoff_caller(rust),
                    &statement,
                    &PureFactContext::new(),
                    ExecutionContext::verify_loops(&environment),
                    &mut ExecutionBudget::new(),
                )
                .unwrap();
                let [path] = paths.as_slice() else {
                    panic!("one complete declared-local path");
                };
                let StatementOutcome::Return { value, state } = &path.outcome else {
                    panic!("return: {:?}", path.outcome);
                };
                assert!(path.obligations.is_empty());
                assert!(value.shared().is_some());
                assert_eq!(
                    value.shared(),
                    state.locals.get("received").unwrap().shared()
                );
                // Declared slots synchronize retained roots with their memory
                // cells without exporting the expression to a native term.
                assert_eq!(
                    KernelTermExport::machine_export_count(),
                    exports,
                    "rust={rust}, size={size}"
                );
            }
        }
    }

    #[test]
    fn retained_execution_return_and_function_handoff_keep_the_root() {
        let _session = crate::kernel::VerificationSession::enter();
        let statement = ProgramStatement::Return(ProgramExpression::Multiply(
            Box::new(ProgramExpression::value(ProgramValue::UInt32(
                crate::kernel::RetainedUInt32::from_written_word(OldMachineTerm::var(Variable(
                    998330,
                ))),
            ))),
            Box::new(ProgramExpression::value(ProgramValue::UInt32(
                crate::kernel::RetainedUInt32::from_written_word(OldMachineTerm::uint32_constant(
                    3,
                )),
            ))),
        ));
        let exports = KernelTermExport::machine_export_count();
        let outcome = super::super::statements::execute_execution_statement(
            &ExecutionState::new(),
            &statement,
            &PureFactContext::new(),
        )
        .unwrap();
        let StatementOutcome::Return { value, .. } = outcome else {
            panic!("return result");
        };
        let root = value.shared().expect("retained return root").clone();
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let function = program_function(
            ProgramType::UInt32,
            "retained_return",
            Vec::new(),
            statement,
        );
        let environment = ExecutionEnvironment::new();
        let paths = execute_program_function_paths(
            &ExecutionState::new(),
            &function,
            &[],
            &PureFactContext::new(),
            ExecutionContext::verify_loops(&environment),
            &mut ExecutionBudget::new(),
        )
        .unwrap();
        let FunctionOutcome::Return { value, .. } = &paths[0].outcome else {
            panic!("function result");
        };
        assert_eq!(value.shared(), Some(&root));
        let mut caller = ExecutionState::new();
        let mut obligations = Vec::new();
        crate::kernel::loops::assign_call_result(
            &mut caller,
            &("received").into(),
            value.clone(),
            &mut obligations,
            &PureFactContext::new(),
        )
        .unwrap();
        assert_eq!(caller.locals.get("received").unwrap().shared(), Some(&root));
        assert!(obligations.is_empty());
    }

    #[test]
    fn retained_local_reads_restore_roots_and_preserve_const_refusal() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt32;
        let root = KernelTerm::machine_binary_shared(
            format,
            Op::Multiply,
            [
                KernelTerm::variable(KernelType::Program(ProgramType::UInt32), Variable(998322)),
                KernelTerm::retained_native_machine_operand(
                    format,
                    &OldMachineTerm::uint32_constant(3),
                ),
            ],
        );
        let mut state = ExecutionState::new();
        let exports = KernelTermExport::machine_export_count();
        state.locals.set_retained_typed_with_all_qualifiers(
            "source",
            ExecutionValue::from(root.clone()),
            ProgramType::UInt32,
            false,
            false,
            false,
            false,
        );
        let saved = state.locals.binding("source").unwrap().clone();
        state.locals.set(
            "source",
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                OldMachineTerm::uint32_constant(7),
            )),
        );
        state.locals.restore_binding("source", saved);
        let paths = evaluate_expression_value_paths(
            &state,
            &ProgramExpression::Variable("source".into()),
            &PureFactContext::new(),
            &mut ExecutionBudget::new(),
        )
        .unwrap();
        let ExpressionOutcome::Value(value) = &paths[0].outcome else {
            panic!("local read");
        };
        assert_eq!(value.shared(), Some(&root));
        assert_eq!(
            state
                .locals
                .names_holding_kernel_integer(&root)
                .map(BindingName::source_name)
                .collect::<Vec<_>>(),
            vec!["source"]
        );
        state.locals.set_typed_with_all_qualifiers(
            "target",
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                OldMachineTerm::uint32_constant(0),
            )),
            ProgramType::UInt32,
            false,
            false,
            true,
            false,
        );
        let assignment = ProgramStatement::Assign {
            name: "target".into(),
            expression: ProgramExpression::Variable("source".into()),
            source: Default::default(),
            prior_result: None,
        };
        let outcome = super::super::statements::execute_execution_statement(
            &state,
            &assignment,
            &PureFactContext::new(),
        )
        .unwrap();
        assert!(matches!(
            outcome,
            StatementOutcome::UndefinedBehavior(UndefinedBehavior::InvalidMemory)
        ));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_local_call_and_conditional_names_use_the_existing_index() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt32;
        let value =
            KernelTerm::variable(KernelType::Program(ProgramType::UInt32), Variable(998323));
        let call = KernelTerm::fixture_call(
            KernelType::Program(ProgramType::UInt32),
            "held_call".into(),
            vec![value.clone()],
        );
        let conditional = KernelTerm::machine_if_shared(
            format,
            [
                KernelTerm::variable(KernelType::Bool, Variable(998324)),
                call.clone(),
                value,
            ],
        );
        let mut state = ExecutionState::new();
        let exports = KernelTermExport::machine_export_count();
        for (name, root) in [("call", call), ("conditional", conditional)] {
            state.locals.set_retained_typed_with_all_qualifiers(
                name,
                ExecutionValue::from(root.clone()),
                ProgramType::UInt32,
                false,
                false,
                false,
                false,
            );
            assert_eq!(
                state
                    .locals
                    .names_holding_kernel_integer(&root)
                    .map(BindingName::source_name)
                    .collect::<Vec<_>>(),
                vec![name]
            );
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn local_call_output_equations_keep_call_and_match_producers() {
        use crate::kernel::{
            IntegerTerm, KernelMatch, KernelMatchArm, PureFunctionArgument,
            SharedMachineIntegerTerm, WrittenWordSlot,
        };

        let _session = crate::kernel::VerificationSession::enter();
        let ty = ProgramType::Int32;
        let format = MachineIntegerType::Int32;
        let cell = SymbolicMemory::local_pointer("output");
        let state = ExecutionState::new().begin_function_entry_memory();
        let declared = state.memory().clone().with_declared_scalar_block(
            cell.base.clone(),
            ty.byte_width(),
            ty,
        );
        let output =
            state.with_memory(declared.with_initialized_call_output(&cell, ty.byte_width()));
        let mut state = output.clone().with_memory(
            output
                .memory()
                .clone()
                .with_block(SymbolicMemory::local_pointer("other").base.clone(), 4),
        );
        assert_ne!(state.program_point_id(), output.program_point_id());

        let pure = KernelTerm::written_word_call(
            format,
            "pure".into(),
            [WrittenWordSlot::from(OldMachineTerm::var(Variable(
                996_032,
            )))],
        );
        let mixed = KernelTerm::fixture_call(
            KernelType::Program(ty),
            "mixed".into(),
            vec![KernelTerm::variable(KernelType::Integer, Variable(996_033))],
        );
        let observed_pure = KernelTerm::machine_observation_leaf(
            format,
            SharedMachineIntegerTerm::intern(
                format,
                OldMachineTerm::PureFunctionApplication {
                    name: "observed_pure".into(),
                    arguments: vec![OldMachineTerm::var(Variable(996_032))],
                },
            ),
        );
        let observed_mixed = KernelTerm::machine_observation_leaf(
            format,
            SharedMachineIntegerTerm::intern(
                format,
                OldMachineTerm::ClickFunctionApplication {
                    name: "observed_mixed".into(),
                    arguments: vec![PureFunctionArgument::Integer(
                        IntegerTerm::constant_i64(1).into(),
                    )],
                    declared: crate::kernel::DeclaredResultType::int32(),
                },
            ),
        );
        let scrutinee = KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![]));
        let matched = KernelMatch::new(
            KernelType::Program(ty),
            scrutinee,
            vec![(
                KernelMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![],
                    binding_names: Default::default(),
                },
                KernelTerm::variable(KernelType::Program(ty), Variable(996_034)),
            )],
        )
        .unwrap()
        .into_term();
        let exports = KernelTermExport::machine_export_count();
        let arm_outputs = KernelMatch::scalar_output_count();
        for root in [pure, mixed, observed_pure, observed_mixed, matched] {
            state.locals.set_retained_typed_with_all_qualifiers(
                "output",
                ExecutionValue::from(root.clone()),
                ty,
                false,
                false,
                false,
                false,
            );
            let paths = evaluate_expression_value_paths(
                &state,
                &ProgramExpression::Variable("output".into()),
                &PureFactContext::new(),
                &mut ExecutionBudget::new(),
            )
            .unwrap();
            let [path] = paths.as_slice() else {
                panic!("one local output read");
            };
            assert!(matches!(&path.outcome, ExpressionOutcome::Value(value)
                if value.shared() == Some(&root)));
            let observation = path
                .facts
                .iter()
                .find_map(|fact| {
                    let Proposition::ConditionIs(condition, true) = fact.proposition() else {
                        return None;
                    };
                    let KernelTermNode::BoolCompare {
                        format: MachineIntegerType::Int32,
                        relation: CompareRelation::Equal,
                        arguments: [read, producer],
                    } = condition.root()?.node()
                    else {
                        return None;
                    };
                    assert_eq!(producer, &root);
                    super::super::scalar_read_observation(MachineOperandView::Shared(read))
                })
                .expect("the read equation names the retained producer");
            assert_eq!(
                observation.point.read_version_id(),
                output.program_point_id()
            );
            assert_eq!(observation.pointer, cell);
            assert_eq!(observation.kind, LoadKind::Int32);
            assert!(!root.node().written_call_has_native_output());
            if let Some(application) = root.captured_machine_application() {
                assert!(!application.has_native_call_output());
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
    }

    #[test]
    fn execution_modulo_casts_keep_the_conversion_table_spelling_and_bool_guard() {
        use MachineIntegerType as T;
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new();
        let evaluate = |value, destination: MachineIntegerType, integer_mode| {
            let expression = ProgramExpression::Cast {
                expression: Box::new(ProgramExpression::value(value)),
                target_type: destination.program_type(),
                integer_mode,
                pointee_struct: None,
                pointee_struct_size: None,
                pointee_volatile: false,
                pointee_constant: false,
                explicit_qualification: false,
            };
            evaluate_expression_value_paths(
                &state,
                &expression,
                &PureFactContext::new(),
                &mut ExecutionBudget::new(),
            )
            .unwrap()
            .pop()
            .unwrap()
        };
        let formats = [
            T::Int8,
            T::UInt8,
            T::Int16,
            T::UInt16,
            T::Int32,
            T::UInt32,
            T::Int64,
            T::UInt64,
        ];
        for source in formats {
            let sign_bit = 1u128 << (source.format().bits() - 1);
            for word in [
                OldMachineTerm::var(Variable(998328)),
                source
                    .constant_term(crate::kernel::MachineIntegerConstant::from_term_bits(
                        source.format(),
                        sign_bit,
                    ))
                    .unwrap(),
            ] {
                let input = source.value_from_term(word).expect("written test value");
                for destination in formats {
                    for mode in [
                        IntegerCastMode::Modulo,
                        IntegerCastMode::CConversion,
                        IntegerCastMode::ResultConversion,
                    ] {
                        let expected = if mode == IntegerCastMode::Modulo {
                            crate::kernel::machine_integer::conversion::convert_value(
                                input.clone(),
                                destination,
                            )
                            .unwrap()
                        } else {
                            super::super::expression::cast_program_value_to_type(
                                input.clone(),
                                destination.program_type(),
                                super::super::expression::IntegerConversion::Modular,
                                &mut Vec::new(),
                                &PureFactContext::new(),
                            )
                            .unwrap()
                        };
                        let exports = KernelTermExport::machine_export_count();
                        let path = evaluate(input.clone(), destination, mode);
                        assert!(path.facts.is_empty() && path.obligations.is_empty());
                        let ExpressionOutcome::Value(result) = path.outcome else {
                            panic!("conversion refused");
                        };
                        assert_eq!(KernelTermExport::machine_export_count(), exports);
                        if source != destination {
                            assert!(result.shared().is_some());
                        }
                        assert_eq!(
                            result.into_native(),
                            expected,
                            "{source:?} to {destination:?} in {mode:?}"
                        );
                    }
                }
            }
        }
        let guard =
            KernelTerm::fixture_call(KernelType::Bool, "execution_cast_guard".into(), vec![]);
        let input =
            ProgramValue::of_stored_bool(StoredConditionTerm::from_root(guard.clone()).unwrap());
        for mode in [
            IntegerCastMode::Standard,
            IntegerCastMode::CConversion,
            IntegerCastMode::ResultConversion,
            IntegerCastMode::Modulo,
        ] {
            let path = evaluate(input.clone(), T::Int16, mode);
            assert!(path.obligations.is_empty());
            let ExpressionOutcome::Value(ExecutionValue::Shared(result)) = path.outcome else {
                panic!("expected typed Boolean cast");
            };
            assert!(
                matches!(result.node(), KernelTermNode::BoolCast { destination: T::Int16, operand } if operand == &guard)
            );
        }
    }

    #[test]
    fn cpp_signed_word_cast_retains_the_selected_read_and_written_reinterpretation() {
        use crate::kernel::{KernelTermImport, MachineCastSpelling as S, intern_memory};
        use MachineIntegerType as T;

        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::symbolic(Variable(1_009_146));
        let memory = SymbolicMemory::new();
        let point = ProgramPoint::at(&intern_memory(memory));
        let word = OldMachineTerm::read_named(point, cell, LoadKind::Bits64);
        let read = KernelTermImport::for_exact_field_inputs().machine(T::UInt64, &word);
        let signed_read = read.with_machine_observation_type(T::Int64);
        let signed =
            KernelTerm::machine_cast_shared(S::UInt64FromInt64, T::Int64, T::UInt64, signed_read);
        let literal = KernelTerm::written_machine_literal(T::UInt64, u64::MAX as u128);
        let choice = KernelTerm::machine_if_shared(
            T::UInt64,
            [
                KernelTerm::variable(KernelType::Bool, Variable(1_009_147)),
                read.clone(),
                literal.clone(),
            ],
        );
        for input in [read, signed, literal, choice] {
            let written = KernelTermExport::machine(&input).unwrap();
            let expected =
                crate::kernel::machine_integer::conversion::reinterpret_uint64_as_signed(written);
            let expression = crate::kernel::program_expression::uint64_bits_to_int64(
                ProgramExpression::value(ExecutionValue::Shared(input)),
            );
            let exports = KernelTermExport::machine_export_count();
            let mut paths = evaluate_expression_value_paths(
                &ExecutionState::new(),
                &expression,
                &PureFactContext::new(),
                &mut ExecutionBudget::new(),
            )
            .unwrap();
            assert_eq!(paths.len(), 1);
            let path = paths.pop().unwrap();
            assert!(path.obligations.is_empty());
            let ExpressionOutcome::Value(ExecutionValue::Shared(result)) = path.outcome else {
                panic!("expected retained signed word");
            };
            assert_eq!(result.ty(), &KernelType::Program(ProgramType::Int64));
            assert!(
                crate::kernel::machine_operand_syntax_cmp(
                    MachineOperandView::Shared(&result),
                    MachineOperandView::Old(&expected),
                )
                .is_eq()
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn retained_local_bool_cast_keeps_its_original_range_facts() {
        let _session = crate::kernel::VerificationSession::enter();
        use crate::kernel::{CompareRelation as R, MachineIntegerConstant, StoredConditionTerm};
        use MachineIntegerType as T;
        for format in [
            T::Int8,
            T::UInt8,
            T::Int16,
            T::UInt16,
            T::Int32,
            T::UInt32,
            T::Int64,
            T::UInt64,
        ] {
            let guard = StoredConditionTerm::variable(Variable(998325));
            let root = KernelTerm::bool_cast(format, guard.kernel_operand()).unwrap();
            let word = OldMachineTerm::bool_cast_stored(format, guard);
            let width = format.format().bits();
            let literal_format = if width == 32 { T::Int32 } else { format };
            let comparison_format = if width == 64 {
                T::Int64
            } else {
                literal_format
            };
            let compare = |relation, bits| {
                let endpoint = literal_format
                    .constant_term(MachineIntegerConstant::from_term_bits(
                        literal_format.format(),
                        bits,
                    ))
                    .unwrap();
                Proposition::condition_is(
                    StoredConditionTerm::machine_compare(
                        comparison_format,
                        relation,
                        word.clone(),
                        endpoint,
                    ),
                    true,
                )
            };
            let mut expected = Vec::new();
            if width < 64 {
                expected.extend([compare(R::GreaterEqual, 0), compare(R::LessEqual, 1)]);
            }
            expected.push(Proposition::Or(
                Box::new(compare(R::Equal, 0)),
                Box::new(compare(R::Equal, 1)),
            ));
            let mut state = ExecutionState::new();
            state.locals.set_retained_typed_with_all_qualifiers(
                "flag",
                ExecutionValue::from(root.clone()),
                format.program_type(),
                false,
                false,
                false,
                false,
            );
            let exports = KernelTermExport::machine_export_count();
            let paths = evaluate_expression_value_paths(
                &state,
                &ProgramExpression::Variable("flag".into()),
                &PureFactContext::new(),
                &mut ExecutionBudget::new(),
            )
            .unwrap();
            assert!(
                !root.has_cached_machine_leaf(),
                "{format:?} reboxed the cast"
            );
            let actual = paths[0]
                .facts
                .iter()
                .map(|fact| {
                    crate::kernel::proof::proposition_identity_key(fact.proposition()).unwrap()
                })
                .collect::<Vec<_>>();
            let expected = expected
                .iter()
                .map(|fact| crate::kernel::proof::proposition_identity_key(fact).unwrap())
                .collect::<Vec<_>>();
            assert_eq!(actual, expected);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn bool_local_keeps_the_range_facts_of_its_written_comparison() {
        let _session = crate::kernel::VerificationSession::enter();
        let check = |root: KernelTerm, ty: ProgramType, word: ProgramValue| {
            let expected = crate::kernel::program_bool_cast_range_facts(&word).unwrap();
            let mut state = ExecutionState::new();
            state.locals.set_retained_typed_with_all_qualifiers(
                "flag",
                ExecutionValue::from(root),
                ty,
                false,
                false,
                false,
                false,
            );
            let exports = KernelTermExport::machine_export_count();
            let paths = evaluate_expression_value_paths(
                &state,
                &ProgramExpression::Variable("flag".into()),
                &PureFactContext::new(),
                &mut ExecutionBudget::new(),
            )
            .unwrap();
            let actual = paths[0]
                .facts
                .iter()
                .map(|fact| {
                    crate::kernel::proof::proposition_identity_key(fact.proposition()).unwrap()
                })
                .collect::<Vec<_>>();
            let expected = expected
                .iter()
                .map(|fact| crate::kernel::proof::proposition_identity_key(fact).unwrap())
                .collect::<Vec<_>>();
            assert_eq!(actual, expected);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        };
        // A Bool local holds the comparison at its written operands even when
        // both operands are identical. Its byte-sized cast still has range facts.
        let value = OldMachineTerm::constant(3);
        let format = MachineIntegerType::Int32;
        let relation = crate::kernel::CompareRelation::Equal;
        let stored = StoredConditionTerm::written_machine_comparison(
            format,
            relation,
            [&value, &value].map(MachineOperandView::Old),
        );
        let root = stored.kernel_operand();
        let written = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
            format,
            relation,
            [&value, &value],
        );
        let word = ProgramValue::from_written_bool(OldMachineTerm::bool_cast_stored(
            MachineIntegerType::UInt8,
            written,
        ));
        check(root.clone(), ProgramType::Bool, word);
    }

    mod scaling_tests {
        include!("../../scaling_tests/kernel/eval/retained_expression/tests.rs");
    }
    #[test]
    fn signed_read_condition_keeps_both_native_paths_without_export() {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::symbolic(Variable(1_009_149));
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let word = OldMachineTerm::read_named(ProgramPoint::at(&memory), cell, LoadKind::Bits64);
        let root = KernelTermImport::default().machine(MachineIntegerType::Int64, &word);
        let expression = ProgramExpression::Ternary {
            condition: Box::new(ProgramExpression::value(ExecutionValue::Shared(
                root.clone(),
            ))),
            then_branch: Box::new(crate::kernel::program_expression::int32_literal(1)),
            else_branch: Box::new(crate::kernel::program_expression::int32_literal(0)),
        };
        let state = ExecutionState::new();
        let context = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let paths = evaluate_expression_value_paths(
            &state,
            &expression,
            &context,
            &mut ExecutionBudget::new(),
        )
        .unwrap();
        assert_eq!(paths.len(), 2);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        for path in &paths {
            assert!(path.facts.iter().any(|fact| {
                matches!(fact.proposition(), Proposition::ConditionIs(condition, _) if
                    matches!(condition.kernel_operand().node(),
                        KernelTermNode::BoolCompare {
                            format: MachineIntegerType::Int64,
                            relation: CompareRelation::Equal,
                            arguments,
                        } if arguments[0] == root))
            }));
        }

        let native = super::super::expression::evaluate_native_expression_paths(
            &state,
            &expression,
            &context,
            &mut ExecutionBudget::new(),
        )
        .unwrap();
        assert_eq!(
            paths
                .into_iter()
                .map(ExecutionValuePath::into_native)
                .collect::<Vec<_>>(),
            native,
        );
    }

    #[test]
    fn signed_word_step_result_keeps_the_selected_read_without_export() {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::symbolic(Variable(1_009_148));
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let point = ProgramPoint::at(&memory);
        let word = OldMachineTerm::read_named(point, cell.clone(), LoadKind::Bits64);
        let root = KernelTermImport::default().machine(MachineIntegerType::Int64, &word);
        let view = MachineOperandView::Shared(&root);
        let (selected_point, _, _) = view.written_read_parts().expect("selected read");
        let exports = KernelTermExport::machine_export_count();

        for value_type in [None, Some(ProgramType::Int64)] {
            let statement = ProgramStatement::StepValue {
                aggregate_layout: None,
                steps: vec![11],
                expression: ProgramExpression::value(ExecutionValue::Shared(root.clone())),
                value_type,
                pointee_constant: false,
            };
            let outcome = super::super::statements::execute_execution_statement(
                &ExecutionState::new(),
                &statement,
                &PureFactContext::new(),
            )
            .unwrap();
            let StatementOutcome::Normal(after) = outcome else {
                panic!("signed word step: {outcome:?}");
            };
            let paths = evaluate_expression_value_paths(
                &after,
                &ProgramExpression::StepResult {
                    step: 11,
                    origin: crate::kernel::StepOrigin::Operator(
                        crate::kernel::OperatorKind::Ternary,
                    ),
                    ends: true,
                },
                &PureFactContext::new(),
                &mut ExecutionBudget::new(),
            )
            .unwrap();
            assert_eq!(paths.len(), 1);
            let ExpressionOutcome::Value(ExecutionValue::Shared(result)) = &paths[0].outcome else {
                panic!("expected the retained signed word");
            };
            assert_eq!(result, &root);
            let (point, address, kind) = MachineOperandView::Shared(result)
                .written_read_parts()
                .expect("the step kept its read descriptor");
            assert!(point.written_read_key() == selected_point.written_read_key());
            assert_eq!(address, &cell);
            assert_eq!(kind, LoadKind::Bits64);
            assert!(!result.has_cached_machine_leaf());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn boolean_temporary_results_keep_the_producer_root() {
        let _session = crate::kernel::VerificationSession::enter();
        let root = KernelTermImport::default().boolean_call(
            &SharedPureApplication::intern_fixture("boolean_step".into(), vec![]),
        );
        for value_type in [None, Some(ProgramType::Bool)] {
            let mut state = ExecutionState::new();
            state.locals.set_retained_typed_with_all_qualifiers(
                "b",
                ExecutionValue::Shared(root.clone()),
                ProgramType::Bool,
                false,
                false,
                false,
                false,
            );
            let statement = ProgramStatement::StepValue {
                aggregate_layout: None,
                steps: vec![11],
                expression: ProgramExpression::Variable("b".into()),
                value_type,
                pointee_constant: false,
            };
            let outcome = super::super::statements::execute_execution_statement(
                &state,
                &statement,
                &PureFactContext::new(),
            )
            .unwrap();
            let StatementOutcome::Normal(after) = outcome else {
                panic!("{outcome:?}")
            };
            let paths = evaluate_expression_value_paths(
                &after,
                &ProgramExpression::StepResult {
                    step: 11,
                    origin: crate::kernel::StepOrigin::Operator(
                        crate::kernel::OperatorKind::Ternary,
                    ),
                    ends: true,
                },
                &PureFactContext::new(),
                &mut ExecutionBudget::new(),
            )
            .unwrap();
            let ExpressionOutcome::Value(value) = &paths[0].outcome else {
                panic!()
            };
            assert_eq!(value.shared(), Some(&root));
            let address = SymbolicMemory::local_pointer("boolean_step_cell");
            let memory = SymbolicMemory::new()
                .with_block(address.base.clone(), 1)
                .store_retained(address.clone(), value.clone());
            let loaded = super::super::memory_loads::evaluate_retained_memory_load_paths(
                &crate::kernel::ProgramPoint::of_memory(&memory),
                address,
                ProgramType::Bool,
                ExecutionFacts::new(),
                vec![],
                &PureFactContext::new(),
                false,
                false,
                None,
                None,
                false,
            );
            let ExpressionOutcome::Value(loaded) = &loaded[0].outcome else {
                panic!("memory receipt")
            };
            assert_eq!(loaded.shared(), Some(&root));
            let mut store_state = (*after).clone();
            let address = SymbolicMemory::local_pointer("boolean_statement_cell");
            store_state.set_memory(SymbolicMemory::new().with_block(address.base.clone(), 1));
            let statement = ProgramStatement::TypedStore {
                pointer: ProgramExpression::value(ProgramValue::typed_pointer(
                    address.clone(),
                    ProgramType::VoidPointer,
                )),
                value: ProgramExpression::Variable("b".into()),
                value_type: ProgramType::Bool,
                access_class: None,
                volatile: false,
                pointee_constant: false,
                source: Default::default(),
            };
            let stored = super::super::statements::execute_execution_statement(
                &store_state,
                &statement,
                &PureFactContext::new(),
            )
            .unwrap();
            let StatementOutcome::Normal(stored) = stored else {
                panic!("Boolean store: {stored:?}")
            };
            assert_eq!(
                stored
                    .memory()
                    .known_retained_value(&address)
                    .unwrap()
                    .shared(),
                Some(&root)
            );
        }
    }

    #[test]
    fn pointer_steps_keep_nested_read_call_and_arithmetic_roots_through_storage() {
        let _session = crate::kernel::VerificationSession::enter();
        let source_memory = SymbolicMemory::new();
        let source_address = Address::symbolic(Variable(1027900));
        let read = ExecutionValue::retain_native(
            source_memory.symbolic_pointer_load_here(&source_address, ProgramType::Int32Pointer),
        );
        let read_root = read.shared().unwrap().clone();
        let call_root = KernelTerm::shared_pointer_call(
            KernelTerm::fixture_call(
                KernelType::Program(ProgramType::Int32Pointer),
                "nested".into(),
                vec![read_root.clone()],
            ),
            Pointer::new(
                SymbolicMemory::local_pointer("pointer_step_pointee"),
                ProgramType::Int32Pointer,
            )
            .into_shared(),
        );
        let mut state = ExecutionState::new();
        state.set_memory(
            SymbolicMemory::new().with_block(
                SymbolicMemory::local_pointer("pointer_step_pointee")
                    .base
                    .clone(),
                16,
            ),
        );
        state.locals.set_retained_typed_with_all_qualifiers(
            "p",
            ExecutionValue::Shared(call_root.clone()),
            ProgramType::Int32Pointer,
            false,
            false,
            false,
            false,
        );
        let statement = ProgramStatement::StepValue {
            aggregate_layout: None,
            steps: vec![11],
            expression: ProgramExpression::Add(
                Box::new(ProgramExpression::Variable("p".into())),
                Box::new(ProgramExpression::value(
                    crate::kernel::test_terms::int32_literal_value(1),
                )),
            ),
            value_type: Some(ProgramType::Int32Pointer),
            pointee_constant: false,
        };
        let result = super::super::statements::execute_execution_statement(
            &state,
            &statement,
            &PureFactContext::new(),
        )
        .unwrap();
        let StatementOutcome::Normal(after) = result else {
            panic!("pointer step: {result:?}")
        };
        let expression = ProgramExpression::StepResult {
            step: 11,
            origin: crate::kernel::StepOrigin::Operator(crate::kernel::OperatorKind::Ternary),
            ends: true,
        };
        let paths = evaluate_expression_value_paths(
            &after,
            &expression,
            &PureFactContext::new(),
            &mut ExecutionBudget::new(),
        )
        .unwrap();
        let ExpressionOutcome::Value(value) = &paths[0].outcome else {
            panic!("step receipt")
        };
        let root = value.shared().unwrap();
        let KernelTermNode::PointerArithmetic { operands, .. } = root.node() else {
            panic!("arithmetic root")
        };
        assert_eq!(operands[0], call_root);
        let KernelTermNode::PointerCall { call, .. } = operands[0].node() else {
            panic!("call root")
        };
        let KernelTermNode::Call { arguments, .. } = call.node() else {
            panic!("call arguments")
        };
        assert_eq!(arguments[0], read_root);
        let KernelTermNode::PointerRead { point, .. } = arguments[0].node() else {
            panic!("state read")
        };
        assert_eq!(
            &point.seen_memory(),
            &crate::kernel::intern_memory_ref(&source_memory)
        );
        let address = SymbolicMemory::local_pointer("pointer_step_cell");
        let stored = after
            .memory()
            .clone()
            .with_block(address.base.clone(), 8)
            .store_retained(address.clone(), value.clone());
        let loaded = super::super::memory_loads::evaluate_retained_memory_load_paths(
            &crate::kernel::ProgramPoint::of_memory(&stored),
            address,
            ProgramType::Int32Pointer,
            ExecutionFacts::new(),
            vec![],
            &PureFactContext::new(),
            false,
            false,
            None,
            None,
            false,
        );
        let ExpressionOutcome::Value(loaded) = &loaded[0].outcome else {
            panic!("memory receipt")
        };
        assert_eq!(loaded.shared(), Some(root));
        assert_eq!(
            after
                .step_result(11)
                .map(|value| value.native().into_owned()),
            Some(value.native().into_owned())
        );
    }
}

#[cfg(test)]
mod mixed_float_tests {
    use super::*;
    use crate::kernel::{KernelFloatType, KernelType};

    #[test]
    fn a_mixed_float_operation_keeps_its_operands_retained() {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new();
        let context = PureFactContext::new();
        let variable = |ty, index| KernelTerm::variable(KernelType::Program(ty), Variable(index));
        let float64 = ExecutionValue::Shared(variable(ProgramType::Float64, 996_201));
        let float32 = ExecutionValue::Shared(variable(ProgramType::Float32, 996_202));
        let integers = [
            ExecutionValue::Shared(variable(ProgramType::Int32, 996_203)),
            ExecutionValue::Shared(variable(ProgramType::UInt64, 996_204)),
            ExecutionValue::Shared(variable(ProgramType::Int16, 996_205)),
            ExecutionValue::Native(crate::kernel::test_terms::int32_literal_value(3)),
        ];
        let mut pairs = Vec::new();
        for integer in &integers {
            for float in [&float64, &float32] {
                pairs.push((float.clone(), integer.clone()));
                pairs.push((integer.clone(), float.clone()));
            }
        }
        pairs.push((float32.clone(), float64.clone()));
        for (left, right) in pairs {
            for op in [Op::Add, Op::Subtract, Op::Multiply, Op::Divide] {
                let (outcome, obligations) =
                    retained_mixed_float_binary(op, &left, &right, &[], &context).unwrap();
                assert!(obligations.is_empty());
                let ExpressionOutcome::Value(value) = outcome else {
                    panic!("{op:?} {left:?} {right:?}");
                };
                assert!(value.shared().is_some(), "{op:?}: a retained result");
                let native = match op {
                    Op::Add => super::super::operators::apply_program_add(
                        &state,
                        left.clone().into_native(),
                        right.clone().into_native(),
                        None,
                        None,
                        ExecutionFacts::default(),
                        Vec::new(),
                        &context,
                    ),
                    Op::Subtract => super::super::operators::apply_program_subtract(
                        &state,
                        left.clone().into_native(),
                        right.clone().into_native(),
                        None,
                        None,
                        ExecutionFacts::default(),
                        Vec::new(),
                        &context,
                    ),
                    Op::Multiply => super::super::operators::apply_program_multiply(
                        left.clone().into_native(),
                        right.clone().into_native(),
                        ExecutionFacts::default(),
                        Vec::new(),
                        &context,
                    ),
                    _ => super::super::operators::apply_program_divide(
                        left.clone().into_native(),
                        right.clone().into_native(),
                        ExecutionFacts::default(),
                        Vec::new(),
                        &context,
                    ),
                };
                let [native] = native.try_into().unwrap();
                let ExpressionOutcome::Value(native) = ExecutionValuePath::from(native).outcome
                else {
                    panic!("native {op:?}");
                };
                assert_eq!(value.program_type(), native.program_type(), "{op:?}");
                assert!(
                    KernelFloatType::from_program_type(value.program_type()).is_some(),
                    "{op:?}"
                );
                assert_eq!(value, native, "{op:?} {left:?} {right:?}");
            }
        }
    }

    #[test]
    fn a_float_comparison_keeps_its_operands_retained() {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new();
        let context = PureFactContext::new();
        let variable = |ty, index| KernelTerm::variable(KernelType::Program(ty), Variable(index));
        let float64 = ExecutionValue::Shared(variable(ProgramType::Float64, 996_211));
        let float32 = ExecutionValue::Shared(variable(ProgramType::Float32, 996_212));
        let other64 = ExecutionValue::Shared(variable(ProgramType::Float64, 996_213));
        let integers = [
            ExecutionValue::Shared(variable(ProgramType::Int32, 996_214)),
            ExecutionValue::Shared(variable(ProgramType::UInt64, 996_215)),
            ExecutionValue::Shared(variable(ProgramType::Int16, 996_216)),
            ExecutionValue::Native(ProgramValue::int32_literal(3)),
        ];
        let mut pairs = vec![
            (float32.clone(), float64.clone()),
            (float64.clone(), other64.clone()),
        ];
        for integer in &integers {
            for float in [&float64, &float32] {
                pairs.push((float.clone(), integer.clone()));
                pairs.push((integer.clone(), float.clone()));
            }
        }
        use ComparisonOperator::*;
        for (left, right) in pairs {
            for operator in [
                LessThan,
                LessEqual,
                GreaterThan,
                GreaterEqual,
                Equal,
                NotEqual,
            ] {
                let retained = retained_float_comparison(
                    operator,
                    &left,
                    &right,
                    ExecutionFacts::default(),
                    &[],
                    &context,
                )
                .unwrap_or_else(|_| panic!("{operator:?} {left:?} {right:?}"));
                let native = if matches!(operator, Equal | NotEqual) {
                    super::super::operators::apply_program_equality(
                        &state,
                        operator,
                        left.clone().into_native(),
                        right.clone().into_native(),
                        ExecutionFacts::default(),
                        Vec::new(),
                        &context,
                    )
                } else {
                    super::super::operators::apply_program_comparison(
                        &state,
                        operator,
                        left.clone().into_native(),
                        right.clone().into_native(),
                        None,
                        None,
                        ExecutionFacts::default(),
                        Vec::new(),
                        &context,
                    )
                };
                let retained: Vec<_> = retained
                    .into_iter()
                    .map(ExecutionValuePath::into_native)
                    .collect();
                assert!(!retained.is_empty(), "{operator:?}");
                assert_eq!(
                    format!("{retained:?}"),
                    format!("{native:?}"),
                    "{operator:?} {left:?} {right:?}"
                );
            }
        }
        let integer = integers[0].clone();
        assert!(
            retained_float_comparison(
                LessThan,
                &integer,
                &integer,
                ExecutionFacts::default(),
                &[],
                &context,
            )
            .is_err(),
            "integers keep their own comparison"
        );
    }
}

#[cfg(test)]
mod promoted_integer_comparison_tests {
    use super::*;
    use crate::kernel::{Address, KernelMemoryRead, KernelType, LoadKind, MachineIntegerType as T};

    const FORMATS: [T; 8] = [
        T::Int8,
        T::Int16,
        T::Int32,
        T::Int64,
        T::UInt8,
        T::UInt16,
        T::UInt32,
        T::UInt64,
    ];

    /// A variable, a literal, each as a native value, and a written memory
    /// read, of one format.
    fn operands(format: T, index: u64) -> [ExecutionValue; 5] {
        let variable =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(index));
        let literal = KernelTerm::machine_word(format, 48);
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point()
            .for_exact_read();
        let read = KernelMemoryRead::at(point, &Address::symbolic(Variable(index + 500)))
            .written_read(LoadKind::of_type(format.program_type()).unwrap());
        [
            ExecutionValue::Shared(variable.clone()),
            ExecutionValue::Shared(literal.clone()),
            ExecutionValue::Native(ExecutionValue::Shared(variable).into_native()),
            ExecutionValue::Native(ExecutionValue::Shared(literal).into_native()),
            ExecutionValue::Shared(KernelTerm::owned_written_machine_operand(
                format,
                read.into_word(),
            )),
        ]
    }

    /// The retained comparison gives the native comparison's paths exactly,
    /// facts and obligations included, for each operand pair of these
    /// formats.
    fn check_formats(pairs: &[(T, T)], combinations: &[(usize, usize)]) {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new();
        let context = PureFactContext::new();
        use ComparisonOperator::*;
        for (pair, &(left_format, right_format)) in pairs.iter().enumerate() {
            let index = 996_400 + 2 * pair as u64;
            let (lefts, rights) = (
                operands(left_format, index),
                operands(right_format, index + 1),
            );
            for &(left, right) in combinations {
                let (left, right) = (&lefts[left], &rights[right]);
                for operator in [
                    LessThan,
                    LessEqual,
                    GreaterThan,
                    GreaterEqual,
                    Equal,
                    NotEqual,
                ] {
                    let retained: Vec<_> = retained_promoted_integer_comparison(
                        operator,
                        left,
                        right,
                        ExecutionFacts::default(),
                        &[],
                        &context,
                    )
                    .unwrap_or_else(|_| panic!("{left:?} {operator:?} {right:?}"))
                    .into_iter()
                    .map(ExecutionValuePath::into_native)
                    .collect();
                    let native = if matches!(operator, Equal | NotEqual) {
                        super::super::operators::apply_program_equality(
                            &state,
                            operator,
                            left.clone().into_native(),
                            right.clone().into_native(),
                            ExecutionFacts::default(),
                            Vec::new(),
                            &context,
                        )
                    } else {
                        super::super::operators::apply_program_comparison(
                            &state,
                            operator,
                            left.clone().into_native(),
                            right.clone().into_native(),
                            None,
                            None,
                            ExecutionFacts::default(),
                            Vec::new(),
                            &context,
                        )
                    };
                    assert_eq!(
                        format!("{retained:?}"),
                        format!("{native:?}"),
                        "{left:?} {operator:?} {right:?}"
                    );
                }
            }
        }
    }

    fn all_pairs() -> Vec<(T, T)> {
        FORMATS
            .iter()
            .flat_map(|&left| FORMATS.iter().map(move |&right| (left, right)))
            .collect()
    }

    #[test]
    fn a_promoted_integer_comparison_keeps_its_operands_retained() {
        // Each format against itself, a promoted 32-bit format and the
        // widest unsigned one; the nightly test takes every pair.
        let pairs: Vec<_> = FORMATS
            .iter()
            .flat_map(|&format| [(format, format), (format, T::Int32), (T::UInt64, format)])
            .collect();
        check_formats(&pairs, &[(0, 0)]);
        // A promoted read against a literal, as `input[i] >= '0'` over a
        // `char` array compares, and the other operand kinds.
        check_formats(
            &[(T::UInt8, T::UInt8), (T::Int16, T::UInt64)],
            &[(4, 1), (0, 4), (3, 2)],
        );
    }

    /// A narrow read converted by `convert_value` compares exactly as the
    /// written conversion term it replaced.
    #[test]
    fn a_converted_narrow_read_compares_as_its_written_conversion() {
        use crate::kernel::KernelTermExport;
        use crate::kernel::machine_integer::conversion::{convert_term, convert_value};
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new();
        let context = PureFactContext::new();
        let narrow = [T::Int8, T::Int16, T::Int32, T::UInt8, T::UInt16, T::UInt32];
        for (index, source) in narrow.into_iter().enumerate() {
            let read = operands(source, 996_700 + index as u64)[4].clone();
            let word = KernelTermExport::machine(read.shared().unwrap()).unwrap();
            for destination in narrow {
                if destination == source {
                    continue;
                }
                let converted = convert_value(read.clone().into_native(), destination).unwrap();
                let written = destination
                    .value_from_term(convert_term(source, destination, word.clone()))
                    .unwrap();
                let literal =
                    ExecutionValue::Shared(KernelTerm::machine_word(destination, 48)).into_native();
                let compare = |value: ProgramValue| {
                    super::super::operators::apply_program_comparison(
                        &state,
                        ComparisonOperator::GreaterEqual,
                        value,
                        literal.clone(),
                        None,
                        None,
                        ExecutionFacts::default(),
                        Vec::new(),
                        &context,
                    )
                };
                // Term ids differ only by interning order.
                let shape = |value: ProgramValue| {
                    let text = format!("{:?}", compare(value));
                    let mut parts = text.split("id: ");
                    let mut shape = parts.next().unwrap_or_default().to_string();
                    for part in parts {
                        shape.push_str(part.trim_start_matches(|c: char| c.is_ascii_digit()));
                    }
                    shape
                };
                assert_eq!(
                    shape(converted),
                    shape(written),
                    "{source:?} to {destination:?}"
                );
            }
        }
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 7s in the parallel gate"]
    fn every_promoted_integer_operand_pair_keeps_the_native_comparison() {
        let combinations: Vec<_> = (0..5)
            .flat_map(|left| (0..5).map(move |right| (left, right)))
            .collect();
        check_formats(&all_pairs(), &combinations);
    }
}
