//! Exact comparison: `to_integer(a) R to_integer(b)` holds exactly when the
//! native comparison of `a` and `b` at their format does. `to_integer` is
//! injective and order-preserving on every format, so the two comparisons
//! have the same truth.

mod fact_identity;
pub(in crate::kernel) use fact_identity::fact_operand_identity_with;
pub(crate) use fact_identity::{FactOperand, fact_operand_identity};

#[cfg(test)]
use super::range;
use super::{Relation, identity, representation};
use crate::kernel::{
    BooleanOperandView, CompareRelation, IntegerComparisonOperator, IntegerNode, IntegerTerm,
    KernelIntegerOperator, KernelTerm, KernelTermImport, KernelTermNode, MachineIntegerType,
    MachineOperandView, OldMachineTerm, Proposition, SharedIntegerTerm, SharedMachineIntegerTerm,
    StoredConditionTerm,
};

/// A written comparison for structural matching. Unlike checking views, this
/// preserves direction and performs no arithmetic cancellation or evaluation.
pub(crate) struct StructuralComparisonView<'a> {
    pub(crate) format: MachineIntegerType,
    pub(crate) relation: crate::kernel::CompareRelation,
    pub(crate) negated: bool,
    pub(crate) operands: [ComparisonOperand<'a>; 2],
}

/// Read a retained primitive comparison without exporting its machine operands.
/// Other selected atoms keep the existing structural classifier; connectives
/// are deliberately not opened by that classifier.
pub(crate) fn structural_boolean_comparison_view(
    condition: crate::kernel::BooleanOperandView<'_>,
) -> Option<StructuralComparisonView<'_>> {
    if let Some(view) = structural_machine_comparison_view(condition) {
        return Some(view);
    }
    let (operator, [left, right]) = written_integer_comparison(condition)?;
    structural_integer_comparison_view(operator, [&left, &right])
}

pub(crate) fn structural_machine_comparison_view(
    condition: BooleanOperandView<'_>,
) -> Option<StructuralComparisonView<'_>> {
    let (format, relation, operands) = condition.comparison()?;
    let [left, right] = operands.map(|operand| {
        if let crate::kernel::MachineOperandView::Old(value) = operand {
            return Some(ComparisonOperand::Written(value));
        }
        operand
            .try_retain(format)
            .map(ComparisonOperand::Observation)
    });
    Some(StructuralComparisonView {
        format,
        relation,
        negated: false,
        operands: [left?, right?],
    })
}

/// The written Integer operands, with their original scopes and direction.
pub(crate) fn written_integer_comparison(
    condition: crate::kernel::BooleanOperandView<'_>,
) -> Option<(IntegerComparisonOperator, [SharedIntegerTerm; 2])> {
    let (operator, roots) = written_integer_comparison_roots(condition)?;
    Some((
        operator,
        roots.map(|root| SharedIntegerTerm::from_root(root.clone())),
    ))
}

/// Borrow the producer's operands for readers that return a reference into one side.
pub(in crate::kernel) fn written_integer_comparison_roots(
    condition: BooleanOperandView<'_>,
) -> Option<(IntegerComparisonOperator, [&KernelTerm; 2])> {
    integer_comparison_field_roots(condition.root())
}

/// A nested Boolean field takes its operator from its own node.
pub(in crate::kernel) fn integer_comparison_field(
    root: &KernelTerm,
) -> Option<(IntegerComparisonOperator, [SharedIntegerTerm; 2])> {
    let (operator, roots) = integer_comparison_field_roots(root)?;
    Some((
        operator,
        roots.map(|root| SharedIntegerTerm::from_root(root.clone())),
    ))
}

fn integer_comparison_field_roots(
    root: &KernelTerm,
) -> Option<(IntegerComparisonOperator, [&KernelTerm; 2])> {
    let KernelTermNode::IntegerCompare {
        operator,
        arguments,
    } = root.node()
    else {
        return None;
    };
    Some((
        *operator,
        arguments.each_ref().map(written_integer_operand_root),
    ))
}

pub(in crate::kernel) fn written_integer_operand_root(root: &KernelTerm) -> &KernelTerm {
    match root.written_argument() {
        Some(crate::kernel::PureFunctionArgument::Integer(integer)) => integer.root(),
        _ => root,
    }
}

pub(crate) fn structural_integer_comparison_view(
    operator: IntegerComparisonOperator,
    operands: [&SharedIntegerTerm; 2],
) -> Option<StructuralComparisonView<'static>> {
    use crate::kernel::CompareRelation as R;
    use IntegerComparisonOperator as Op;
    let (relation, negated) = match operator {
        Op::Equal => (R::Equal, false),
        Op::NotEqual => (R::Equal, true),
        Op::LessThan => (R::LessThan, false),
        Op::LessEqual => (R::LessEqual, false),
        Op::GreaterThan => (R::GreaterThan, false),
        Op::GreaterEqual => (R::GreaterEqual, false),
    };
    let (ordered_relation, left, right) = order_integer_operands(operator, operands, true);
    let mut view = comparison_view_at_format_from_handles(ordered_relation, left, right)?;
    if matches!(relation, R::GreaterThan | R::GreaterEqual) {
        view.operands.swap(0, 1);
    }
    Some(StructuralComparisonView {
        format: view.format,
        relation,
        negated,
        operands: view.operands,
    })
}

pub(crate) fn order_integer_operands<T>(
    operator: IntegerComparisonOperator,
    [left, right]: [T; 2],
    value: bool,
) -> (Relation, T, T) {
    use IntegerComparisonOperator as Op;
    let (relation, left, right) = match operator {
        Op::LessThan => (Relation::Less, left, right),
        Op::LessEqual => (Relation::LessEqual, left, right),
        Op::GreaterThan => (Relation::Less, right, left),
        Op::GreaterEqual => (Relation::LessEqual, right, left),
        Op::Equal => (Relation::Equal, left, right),
        Op::NotEqual => (Relation::NotEqual, left, right),
    };
    match (relation, value) {
        (relation, true) => (relation, left, right),
        (Relation::Less, false) => (Relation::LessEqual, right, left),
        (Relation::LessEqual, false) => (Relation::Less, right, left),
        (Relation::Equal, false) => (Relation::NotEqual, left, right),
        (Relation::NotEqual, false) => (Relation::Equal, left, right),
    }
}

/// The native machine comparison equivalent to the Integer comparison
/// `condition` with truth `value`, when both sides observe one machine
/// format exactly: `to_integer(x)` against `to_integer(y)` of the same
/// format, or against a constant that format represents. A constant outside
/// the format's range makes the Integer comparison decided by the range
/// alone; nothing is returned for it, nor for a format whose Integer
/// comparisons keep their Integer spelling
/// (`representation::spells_comparison_natively`).
#[cfg(test)]
pub(crate) fn native_comparison_of_integer_observation(
    condition: BooleanOperandView<'_>,
    value: bool,
) -> Option<(StoredConditionTerm, bool)> {
    let (operator, operands) = written_integer_comparison(condition)?;
    native_comparison_from_integer_operands(operator, operands.each_ref(), value)?
        .canonical_condition()
}

/// Decide a written machine comparison without assumptions. Wide equality
/// also admits expressions recognized by the native 64-bit constant reader.
pub(crate) fn literal_native_comparison_value(condition: BooleanOperandView<'_>) -> Option<bool> {
    let (format, relation, operands) = condition.comparison()?;
    literal_machine_comparison_value(format, relation, operands)
}

pub(crate) fn literal_machine_comparison_value(
    format: MachineIntegerType,
    relation: CompareRelation,
    operands: [MachineOperandView<'_>; 2],
) -> Option<bool> {
    use crate::kernel::KernelMachineLiteral;
    let [left, right] = operands.map(|operand| match operand {
        MachineOperandView::Shared(root) if let Some(value) = root.written_machine_input() => {
            MachineOperandView::Old(value)
        }
        _ => operand,
    });
    if format.format().bits() > 64 {
        return None;
    }
    let literal_at = |operand: MachineOperandView<'_>, ty: MachineIntegerType| {
        if let Some((destination, value)) = operand.checked_literal_integer_conversion() {
            return KernelMachineLiteral::from_term_bits(destination, value.bits()).constant_at(ty);
        }
        match operand {
            MachineOperandView::Shared(root) => root.machine_literal()?.constant_at(ty),
            MachineOperandView::Old(term) => ty.constant_from_term(term),
        }
    };
    if format == MachineIntegerType::Int64 && relation == crate::kernel::CompareRelation::Equal {
        // Wide equality accepts the bits of either signedness, including
        // constant arithmetic. A top-level Integer conversion must be in range.
        let bits = |operand: MachineOperandView<'_>| {
            if operand.integer_conversion_destination().is_some() {
                let (destination, value) = operand.checked_literal_integer_conversion()?;
                return (destination.format().bits() == 64).then_some(value.bits() as u64);
            }
            operand.int64_constant().map(|n| n as u64)
        };
        return Some(bits(left)? == bits(right)?);
    }
    let left = literal_at(left, format)?;
    let right = literal_at(right, format)?;
    Some(relation.holds(left.to_i128()?, right.to_i128()?))
}

/// The value of a closed machine comparison, floating-point literal comparison,
/// Boolean literal or equality of Boolean literals.
pub(crate) fn closed_condition_value(condition: BooleanOperandView<'_>) -> Option<bool> {
    if let Some(value) = condition.constant() {
        return Some(value);
    }
    if let Some([left, right]) = condition.equality() {
        return Some(left.constant()? == right.constant()?);
    }
    if let Some([left, right]) = condition.float_identity_operands() {
        return Some(left.literal_bits()? == right.literal_bits()?);
    }
    if let Some((format, operator, [left, right])) = condition.float_comparison() {
        return Some(format.compare_bits(left.literal_bits()?, right.literal_bits()?, operator));
    }
    literal_native_comparison_value(condition)
}

/// Whether a written machine comparison retains a simple int32 match operand.
pub(crate) fn retains_int32_match(
    format: MachineIntegerType,
    operands: [crate::kernel::MachineOperandView<'_>; 2],
) -> bool {
    format == MachineIntegerType::Int32
        && operands.into_iter().any(|operand| {
            matches!(operand, crate::kernel::MachineOperandView::Shared(root)
                if matches!(root.node(), crate::kernel::KernelTermNode::Match(matched)
                    if matched.has_simple_int32_arms()))
        })
}

/// Select a machine equality over a retained int32 fold or its immediate sum.
/// Surface raises these operands as explicit Integer observations because
/// direct machine comparison syntax retains a different comparison node.
pub(crate) fn int32_fold_equality_operands(
    format: MachineIntegerType,
    relation: CompareRelation,
    operands: [MachineOperandView<'_>; 2],
) -> Option<[MachineOperandView<'_>; 2]> {
    if format != MachineIntegerType::Int32 || relation != CompareRelation::Equal {
        return None;
    }
    let is_fold = |operand: crate::kernel::MachineOperandView<'_>| operand.fold().is_some();
    operands
        .into_iter()
        .any(|operand| {
            is_fold(operand)
                || operand.binary().is_some_and(|(format, operator, terms)| {
                    format == MachineIntegerType::Int32
                        && operator == crate::kernel::MachineBinaryOp::Add
                        && terms.into_iter().any(is_fold)
                })
        })
        .then_some(operands)
}

/// Preserve comparisons over literals, identical variables, and bounded
/// operations during logical lowering. Inspect only operand roots.
pub(crate) fn logical_condition_for_operand_views(
    format: MachineIntegerType,
    relation: crate::kernel::CompareRelation,
    operands: [crate::kernel::MachineOperandView<'_>; 2],
) -> StoredConditionTerm {
    logical_comparison(format, relation, operands, false)
}

#[cfg(test)]
pub(in crate::kernel) fn logical_conditional_guard_for_operand_views(
    format: MachineIntegerType,
    relation: crate::kernel::CompareRelation,
    operands: [crate::kernel::MachineOperandView<'_>; 2],
) -> StoredConditionTerm {
    logical_comparison(format, relation, operands, true)
}

/// Construct the logical comparison selected by specification lowering, keeping
/// the written operand formats for exact rewriting and condition export.
pub(in crate::kernel) fn stored_logical_comparison(
    format: MachineIntegerType,
    relation: crate::kernel::CompareRelation,
    operands: [crate::kernel::MachineOperandView<'_>; 2],
    in_conditional: bool,
) -> crate::kernel::StoredConditionTerm {
    use crate::kernel::{CompareRelation, MachineOperandView};
    if format.format().bits() == 64
        && relation == CompareRelation::Equal
        && let [
            MachineOperandView::Old(left),
            MachineOperandView::Old(right),
        ] = operands
    {
        return StoredConditionTerm::logical_word64_equality(
            format,
            left.clone(),
            right.clone(),
            in_conditional,
        );
    }
    if let Some(arguments) =
        retained_comparison_operands(format, relation, operands, in_conditional)
    {
        return retained_compare(format, relation, arguments);
    }
    condition_for_operand_views_in(format, relation, operands, true)
}

/// The truth value specification lowering gives a written top-level 32- or
/// 64-bit comparison of these operands, when lowering decides it (`0u64 <= k`
/// is `true`). This is [`stored_logical_comparison`] itself, as
/// `SpecValue::comparison_in` reaches it outside a conditional guard, so a caller
/// that folds by it folds exactly what lowering folds: literal and identical
/// operands stay retained. Exact rewriting folds a rebuilt goal comparison by
/// it so that the goal raises to Surface text that lowers back to it.
pub(crate) fn logical_comparison_decision(
    format: MachineIntegerType,
    relation: crate::kernel::CompareRelation,
    operands: [crate::kernel::MachineOperandView<'_>; 2],
) -> Option<bool> {
    if !matches!(format.format().bits(), 32 | 64) || retains_int32_match(format, operands) {
        return None;
    }
    stored_logical_comparison(format, relation, operands, false)
        .operand_view()
        .constant()
}

fn logical_comparison(
    format: MachineIntegerType,
    relation: crate::kernel::CompareRelation,
    operands: [crate::kernel::MachineOperandView<'_>; 2],
    in_conditional: bool,
) -> StoredConditionTerm {
    stored_logical_comparison(format, relation, operands, in_conditional)
}

/// Wide equality observes both words at Int64, independent of their signedness.
fn comparison_observation(
    format: MachineIntegerType,
    relation: CompareRelation,
) -> MachineIntegerType {
    if relation == CompareRelation::Equal && format.format().bits() == 64 {
        MachineIntegerType::Int64
    } else {
        format
    }
}

pub(in crate::kernel) fn retained_comparison_operands(
    format: MachineIntegerType,
    relation: CompareRelation,
    operands: [MachineOperandView<'_>; 2],
    in_conditional: bool,
) -> Option<[KernelTerm; 2]> {
    let observation = comparison_observation(format, relation);
    let variables = operands.map(|operand| operand.variable().copied());
    if matches!(format.format().bits(), 32 | 64)
        && matches!(variables, [Some(left), Some(right)] if left == right)
    {
        return Some([
            comparison_leaf_root(observation, operands[0])?,
            comparison_leaf_root(observation, operands[1])?,
        ]);
    }
    if format.format().bits() == 64
        && let [Some(left), Some(right)] = operands.map(pointer_address_operand)
        && left == right
    {
        // `address(p) == address(p)` names one address word twice.
        return Some([left, right].map(|word| import_comparison_leaf(observation, word)));
    }
    if operands
        .iter()
        .all(|operand| operand.written_literal_bits().is_some())
        && let [Some(left), Some(right)] =
            operands.map(|operand| comparison_atom_root(observation, operand, true))
    {
        return Some([left, right]);
    }
    if !matches!(format.format().bits(), 32 | 64) {
        return None;
    }
    let [left, right] = operands
        .map(|operand| bounded_comparison_operand(format, observation, operand, in_conditional));
    if left.is_none() && right.is_none() {
        return None;
    }
    Some([
        left.or_else(|| comparison_leaf_root(observation, operands[0]))?,
        right.or_else(|| comparison_leaf_root(observation, operands[1]))?,
    ])
}

/// Store a written logical comparison without deciding it.
fn retained_compare(
    format: MachineIntegerType,
    relation: CompareRelation,
    arguments: [KernelTerm; 2],
) -> StoredConditionTerm {
    StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
        comparison_observation(format, relation),
        relation,
        arguments,
    ))
    .expect("logical machine comparison")
}

fn import_comparison_leaf(format: MachineIntegerType, word: OldMachineTerm) -> KernelTerm {
    let word = if format.format().bits() == 32 {
        word.into_word32()
    } else {
        word
    };
    KernelTermImport::for_exact_field_inputs().machine(format, &word)
}

fn comparison_leaf_root(
    format: MachineIntegerType,
    operand: MachineOperandView<'_>,
) -> Option<KernelTerm> {
    comparison_atom_root(format, operand, true)
}

fn comparison_atom_root(
    format: MachineIntegerType,
    operand: MachineOperandView<'_>,
    normalize_word32: bool,
) -> Option<KernelTerm> {
    if let Some(variable) = operand.variable() {
        // Preserve the declared name through exact field import.
        crate::instrumentation::record_deterministic_work(2);
        return Some(KernelTerm::variable(
            crate::kernel::KernelType::Program(format.program_type()),
            *variable,
        ));
    }
    if let MachineOperandView::Shared(root) = operand
        && let KernelTermNode::MachineLiteral(literal) = root.node()
    {
        crate::instrumentation::record_deterministic_work(2);
        let (source, bits) = literal.written_bits();
        if normalize_word32 && format.format().bits() == 32 && source == MachineIntegerType::UInt32
        {
            use crate::kernel::machine_integer::format_audit::{self, WordIdentity};
            format_audit::record(
                WordIdentity::UInt32ConstantPeeled,
                std::panic::Location::caller(),
            );
            return Some(
                KernelTerm::written_machine_literal(
                    MachineIntegerType::Int32,
                    u128::from(crate::kernel::constant_u32(bits)),
                )
                .with_machine_observation_type(format),
            );
        }
        return Some(root.with_machine_observation_type(format));
    }
    let literal = operand.literal()?;
    Some(if normalize_word32 {
        import_comparison_leaf(format, literal)
    } else {
        KernelTermImport::for_exact_field_inputs().machine(format, &literal)
    })
}

/// Whether logical lowering retained a comparison containing a bounded machine
/// operation. Conditional evaluation must retain it even when checking can decide
/// its truth intrinsically (a mask bound or reflexive operands, for example).
pub(crate) fn is_bounded_machine_comparison(condition: BooleanOperandView<'_>) -> bool {
    let Some((format, _, [left, right])) = condition.comparison() else {
        return false;
    };
    if !matches!(format.format().bits(), 32 | 64) {
        return false;
    }
    let a = bounded_comparison_operand(format, format, left, true);
    let b = bounded_comparison_operand(format, format, right, true);
    (a.is_some() || b.is_some())
        && (a.is_some() || comparison_atom_root(format, left, false).is_some())
        && (b.is_some() || comparison_atom_root(format, right, false).is_some())
}

/// An address word `address(p)` as its comparison atom.
fn pointer_address_operand(
    operand: crate::kernel::MachineOperandView<'_>,
) -> Option<OldMachineTerm> {
    use crate::kernel::MachineOperandView as V;
    match operand {
        V::Shared(root)
            if matches!(
                root.node(),
                crate::kernel::KernelTermNode::IntegerAddress { .. }
            ) =>
        {
            root.machine_conversion_leaf().cloned()
        }
        V::Old(term @ OldMachineTerm::IntegerAddress(..)) => Some(term.clone()),
        _ => None,
    }
}

/// Read a bounded bitwise, shift, unsigned arithmetic, or word cast operand.
/// Inspect only immediate leaves. Use the established word encoding for
/// unsigned 32-bit arithmetic.
fn bounded_comparison_operand(
    observation: MachineIntegerType,
    result: MachineIntegerType,
    operand: crate::kernel::MachineOperandView<'_>,
    in_conditional: bool,
) -> Option<KernelTerm> {
    if let Some((format, op @ crate::kernel::MachineUnaryOp::BitwiseNot, child)) = operand.unary()
        && matches!(format.format().bits(), 32 | 64)
    {
        crate::instrumentation::record_deterministic_work(1);
        let child = comparison_atom_root(format, child, false)?;
        return Some(
            KernelTerm::machine_unary_shared(format, op, child)
                .with_machine_observation_type(result),
        );
    }
    if in_conditional
        && let Some((spelling, source, destination, child)) = operand.cast()
        && observation.format().bits() == destination.format().bits()
        && (matches!(
            spelling,
            crate::kernel::MachineCastSpelling::Int64From32
                | crate::kernel::MachineCastSpelling::Int64FromUInt32
                | crate::kernel::MachineCastSpelling::UInt64FromInt32
                | crate::kernel::MachineCastSpelling::UInt64From32
                | crate::kernel::MachineCastSpelling::UInt32From64
        ) || (child.variable().is_some()
            && (spelling == crate::kernel::MachineCastSpelling::UInt64FromInt64
                || (spelling == crate::kernel::MachineCastSpelling::Generic
                    && crate::kernel::is_sign_cast32(source, destination)))))
    {
        crate::instrumentation::record_deterministic_work(1);
        let child = comparison_atom_root(source, child, false)?;
        return Some(
            KernelTerm::machine_cast_shared(spelling, source, destination, child)
                .with_machine_observation_type(result),
        );
    }
    let (format, operator, arguments) = operand.binary()?;
    let width = format.format().bits();
    if !matches!(width, 32 | 64) {
        return None;
    }
    use crate::kernel::MachineBinaryOp as O;
    let normalize_word32 = match operator {
        O::BitwiseAnd | O::BitwiseOr | O::BitwiseXor => false,
        O::Add | O::Subtract | O::Multiply if in_conditional => {
            let word32 = observation == MachineIntegerType::UInt32 && width == 32;
            let unsigned = !format.format().is_signed();
            match arguments.map(|argument| argument.variable().is_some()) {
                // Exact rewriting keeps the explicit operator format for
                // two variables. Arithmetic with a literal can use word32.
                [true, true] => false,
                [true, false] | [false, true] if unsigned || word32 => word32,
                _ => return None,
            }
        }
        // Read the literal in the operator's format. Signed -1 can overflow
        // for the minimum dividend, while an unsigned all-ones word is valid.
        O::Divide | O::Remainder
            if in_conditional
                && arguments[0].variable().is_some()
                && ((!format.format().is_signed() && arguments[1].variable().is_some())
                    || arguments[1]
                        .written_literal()
                        .and_then(|literal| literal.constant_at(format))
                        .and_then(|constant| constant.to_i128())
                        .is_some_and(|divisor| !matches!(divisor, 0 | -1))) =>
        {
            false
        }
        O::ShiftRight | O::ShiftLeft
            if operator == O::ShiftRight || !format.format().is_signed() =>
        {
            let variable_shift = in_conditional
                && arguments
                    .iter()
                    .all(|argument| argument.variable().is_some());
            // Evaluation checks the shift domain before a fact may use it.
            if !variable_shift && super::bounds::constant_shift_count(arguments[1])? >= width {
                return None;
            }
            false
        }
        _ => return None,
    };
    crate::instrumentation::record_deterministic_work(1);
    let format = if normalize_word32 {
        MachineIntegerType::Int32
    } else {
        format
    };
    let [left, right] = arguments;
    // A literal shift count carries its own written format. A variable
    // count has no width in the written operator and inherits its format.
    let right_format = if operator.is_shift() {
        right
            .written_literal_bits()
            .map_or(format, |(written, _)| written)
    } else {
        format
    };
    Some(KernelTerm::machine_binary_shared_as(
        result,
        format,
        operator,
        [
            comparison_atom_root(format, left, normalize_word32)?,
            comparison_atom_root(right_format, right, normalize_word32)?,
        ],
    ))
}

/// Read a fixed-size retained conditional, including an immediate conditional
/// in either arm or as an immediate operand of its machine comparison guard.
/// The inner reader accepts only bounded operands.
fn conditional_atom(root: &crate::kernel::KernelTerm) -> Option<KernelTerm> {
    read_conditional_atom(root, |format, operand| {
        conditional_operand_atom(format, operand)
            .or_else(|| read_conditional_atom(operand, conditional_operand_atom))
    })
}

fn conditional_operand_atom(
    format: MachineIntegerType,
    root: &crate::kernel::KernelTerm,
) -> Option<KernelTerm> {
    let operand = crate::kernel::MachineOperandView::Shared(root);
    comparison_atom_root(format, operand, false)
        .or_else(|| bounded_comparison_operand(format, format, operand, true))
}

fn read_conditional_atom(
    root: &crate::kernel::KernelTerm,
    operand: impl Fn(MachineIntegerType, &crate::kernel::KernelTerm) -> Option<KernelTerm>,
) -> Option<KernelTerm> {
    use crate::kernel::KernelTermNode as N;
    let N::MachineIf { arguments } = root.node() else {
        return None;
    };
    use crate::kernel::{KernelType, ProgramType};
    let result_format = match root.ty() {
        KernelType::Program(ProgramType::Int32) => MachineIntegerType::Int32,
        KernelType::Program(ProgramType::UInt32) => MachineIntegerType::UInt32,
        KernelType::Program(ProgramType::Int64) => MachineIntegerType::Int64,
        KernelType::Program(ProgramType::UInt64) => MachineIntegerType::UInt64,
        _ => return None,
    };
    crate::instrumentation::record_deterministic_work(1);
    let condition = match arguments[0].node() {
        N::Variable(_) | N::BoolEqual { .. } => {
            if let N::BoolEqual { arguments } = arguments[0].node()
                && !arguments
                    .iter()
                    .all(|child| matches!(child.node(), N::Variable(_)))
            {
                return None;
            }
            arguments[0].clone()
        }
        N::BoolCompare {
            format,
            relation,
            arguments: guard,
        } if matches!(format.format().bits(), 32 | 64) => {
            let [Some(left), Some(right)] = guard.each_ref().map(|root| operand(*format, root))
            else {
                return None;
            };
            let normalize = |root: KernelTerm| {
                if format.format().bits() == 32 && matches!(root.node(), N::MachineLiteral(_)) {
                    comparison_leaf_root(*format, MachineOperandView::Shared(&root))
                        .expect("comparison literal")
                } else {
                    root
                }
            };
            KernelTerm::boolean_comparison_raw(*format, *relation, [left, right].map(normalize))
        }
        _ => return None,
    };
    Some(KernelTerm::machine_if_shared(
        result_format,
        [
            condition,
            operand(result_format, &arguments[1])?,
            operand(result_format, &arguments[2])?,
        ],
    ))
}

/// Construct a checking comparison from two borrowed operands. Native inputs
/// and fixed-size atoms keep their written comparison; shared arithmetic stays
/// in exact observations. This never exports a shared arithmetic tree.
pub(crate) fn condition_for_operand_views(
    format: MachineIntegerType,
    relation: crate::kernel::CompareRelation,
    operands: [crate::kernel::MachineOperandView<'_>; 2],
) -> StoredConditionTerm {
    condition_for_operand_views_in(format, relation, operands, false)
}

/// [`condition_for_operand_views`]. Under logical lowering (`structural`)
/// a comparison of two atoms the native constructor would decide because
/// they are the same atom or both literals keeps its comparison:
/// lowering `address(p) + 3u64 == address(p) + 3u64` or `(0 + 1) == 2`
/// does not compute its truth; checking does.
fn condition_for_operand_views_in(
    format: MachineIntegerType,
    relation: crate::kernel::CompareRelation,
    operands: [crate::kernel::MachineOperandView<'_>; 2],
    structural: bool,
) -> StoredConditionTerm {
    use crate::kernel::{CompareRelation as R, MachineOperandView as V};
    if !structural
        && matches!(
            format,
            MachineIntegerType::Int32 | MachineIntegerType::UInt32
        )
        && let [Some(left), Some(right)] = operands.map(V::written_word32)
    {
        return StoredConditionTerm::constant(if format == MachineIntegerType::Int32 {
            relation.holds(left as i32, right as i32)
        } else {
            relation.holds(left, right)
        });
    }
    if format == MachineIntegerType::Int64 && relation != R::Equal {
        let holds = |a, b| match relation {
            R::LessThan => a < b,
            R::LessEqual => a <= b,
            R::GreaterThan => a > b,
            R::GreaterEqual => a >= b,
            R::Equal => unreachable!(),
        };
        if let Some(value) = crate::kernel::primitives::int64_signed_order_by_width_views(
            operands[0],
            operands[1],
            holds,
        ) {
            return StoredConditionTerm::constant(value);
        }
    }
    if format == MachineIntegerType::UInt32
        && let Some(bound) = operands[1].written_word32()
    {
        let upper = operands[0].unsigned32_upper_bound();
        let result = match relation {
            R::LessThan if upper < bound => Some(true),
            R::LessEqual if upper <= bound => Some(true),
            R::GreaterThan if upper <= bound => Some(false),
            R::GreaterEqual if upper < bound => Some(false),
            _ => None,
        };
        if let Some(result) = result {
            return StoredConditionTerm::constant(result);
        }
    }
    let (operands, atoms) = comparison_atoms(operands, false, true, false);
    let operands: [V<'_>; 2] =
        std::array::from_fn(|index| atoms[index].as_ref().map(V::Old).unwrap_or(operands[index]));
    let choices = operands.map(|operand| match operand {
        V::Shared(root) => conditional_atom(root),
        _ => None,
    });
    if choices.iter().any(Option::is_some)
        && (0..2).all(|index| choices[index].is_some() || matches!(operands[index], V::Old(_)))
    {
        let observation = comparison_observation(format, relation);
        let arguments = std::array::from_fn(|index| {
            if let Some(choice) = &choices[index] {
                choice.with_machine_observation_type(observation)
            } else {
                let V::Old(word) = operands[index] else {
                    unreachable!()
                };
                import_comparison_leaf(observation, word.clone())
            }
        });
        let comparison = KernelTerm::boolean_comparison(format, relation, arguments.clone());
        if structural
            && matches!(comparison.node(), KernelTermNode::BoolLiteral(_))
            && crate::kernel::machine_operand_syntax_cmp(
                V::Shared(&arguments[0]),
                V::Shared(&arguments[1]),
            )
            .is_eq()
        {
            return retained_compare(format, relation, arguments);
        }
        return StoredConditionTerm::from_root(comparison).expect("conditional comparison");
    }
    // Variables and literals are compared natively whatever their
    // representation, so a typed pair builds the comparison a written pair
    // builds, from its roots.
    if operands.iter().all(|operand| scalar_operand(*operand))
        && operands
            .iter()
            .any(|operand| matches!(operand, V::Shared(_)))
    {
        let condition = StoredConditionTerm::machine_compare_views(format, relation, operands);
        // As for written operands below: a decided comparison of identical
        // or literal operands stays retained.
        if structural
            && condition.producer_view().constant().is_some()
            && matches!(format.format().bits(), 32 | 64)
            && (crate::kernel::machine_operand_syntax_cmp(operands[0], operands[1]).is_eq()
                || operands
                    .iter()
                    .all(|operand| operand.written_literal_bits().is_some()))
            && let [Some(left), Some(right)] = operands.map(|operand| {
                comparison_leaf_root(comparison_observation(format, relation), operand)
            })
        {
            return retained_compare(format, relation, [left, right]);
        }
        return condition;
    }
    // A promoted variable stays its typed cast root: the native comparison
    // built from the roots is the one its written word would build.
    if !structural
        && operands
            .iter()
            .any(|operand| matches!(operand, V::Shared(root) if is_promotion_atom(root)))
        && operands.iter().all(|operand| match operand {
            V::Old(_) => true,
            V::Shared(root) => is_promotion_atom(root),
        })
    {
        return StoredConditionTerm::machine_compare_views(format, relation, operands);
    }
    if let [V::Old(left), V::Old(right)] = operands {
        let condition =
            StoredConditionTerm::machine_compare(format, relation, left.clone(), right.clone());
        // Only identical or literal operands: a comparison the operands'
        // type range decides, such as `0u64 <= k`, keeps its established
        // decision.
        if structural
            && condition.producer_view().constant().is_some()
            && matches!(format.format().bits(), 32 | 64)
            && (left == right
                || (format.constant_from_term(left).is_some()
                    && format.constant_from_term(right).is_some()))
        {
            let observation = comparison_observation(format, relation);
            return retained_compare(
                format,
                relation,
                [left.clone(), right.clone()].map(|word| import_comparison_leaf(observation, word)),
            );
        }
        return condition;
    }
    // A written comparison of two machine values is that machine comparison
    // whatever terms its operands hold: its kind follows the operands'
    // declared type, never the shape of the value a name or read holds. The
    // comparison of their observations has the same truth at 32 and 64 bits,
    // but it is another term, and no spelling lowers to it.
    if structural && matches!(format.format().bits(), 32 | 64) {
        if relation == R::Equal
            && let [V::Shared(left), V::Shared(right)] = operands
            && left == right
        {
            return retained_compare(format, relation, [left.clone(), right.clone()]);
        }
        return StoredConditionTerm::machine_compare_views(format, relation, operands);
    }
    observation_comparison(format, relation, operands).expect("typed comparison operand")
}

/// The Integer comparison of a native 32- or 64-bit comparison's operand
/// observations, when its operands are not both comparison atoms: the
/// reading the comparison's truth has over Integers (`x + 1u32 < n` reads
/// `to_integer(x + 1u32) < to_integer(n)`), built from the comparison's own
/// operands. Checking a native goal of computed operands reads it.
pub(in crate::kernel) fn observation_reading(
    format: MachineIntegerType,
    relation: crate::kernel::CompareRelation,
    operands: [crate::kernel::MachineOperandView<'_>; 2],
) -> Option<StoredConditionTerm> {
    if !matches!(format.format().bits(), 32 | 64) {
        return None;
    }
    use crate::kernel::MachineOperandView as V;
    let (operands, atoms) = comparison_atoms(operands, true, false, true);
    let operands: [V<'_>; 2] =
        std::array::from_fn(|index| atoms[index].as_ref().map(V::Old).unwrap_or(operands[index]));
    if operands.iter().all(|operand| match operand {
        V::Old(_) => true,
        V::Shared(root) => matches!(root.node(), KernelTermNode::MachineLiteral(_)),
    }) {
        return None;
    }
    observation_comparison(format, relation, operands)
}

/// A variable or literal, typed or written.
fn scalar_operand(operand: crate::kernel::MachineOperandView<'_>) -> bool {
    match operand {
        crate::kernel::MachineOperandView::Shared(root)
            if matches!(root.node(), KernelTermNode::MachineLiteral(_)) =>
        {
            true
        }
        _ => operand.variable().is_some() || operand.written_literal_bits().is_some(),
    }
}

/// Comparison operands with each atom (a variable, read, literal, call,
/// address, or promoted variable) as its retained machine word. With
/// `typed_scalars`, a pair of variables and literals keeps its typed
/// operands: their native comparison is built from the roots.
fn comparison_atoms(
    operands: [crate::kernel::MachineOperandView<'_>; 2],
    retain_literals: bool,
    typed_scalars: bool,
    promotion_words: bool,
) -> (
    [crate::kernel::MachineOperandView<'_>; 2],
    [Option<OldMachineTerm>; 2],
) {
    use crate::kernel::MachineOperandView as V;
    // Calls and pointer addresses remain native comparison atoms. Conversions
    // with an opaque Integer input also have a cached native reading, but
    // cannot be compared as shared machine observations.
    let operands = operands.map(|operand| match operand {
        // Rewriting an indexed guard can leave its load inside a written
        // machine operand. It denotes the same comparison atom as MemoryLoad.
        V::Shared(root)
            if let Some(load @ OldMachineTerm::MemoryLoad(..)) = root
                .retained_machine_input()
                .or_else(|| root.written_machine_input()) =>
        {
            V::Old(load)
        }
        V::Shared(root)
            if matches!(
                root.node(),
                crate::kernel::KernelTermNode::Call { .. }
                    | crate::kernel::KernelTermNode::IntegerAddress { .. }
            ) || (matches!(
                root.node(),
                crate::kernel::KernelTermNode::IntegerToMachine { .. }
            ) && !root.is_shared_machine_operand()) =>
        {
            V::Old(
                root.machine_conversion_leaf()
                    .expect("machine comparison atom"),
            )
        }
        operand => operand,
    });
    let typed_scalars = typed_scalars && operands.iter().all(|operand| scalar_operand(*operand));
    let atoms = operands.map(|operand| match operand {
        V::Shared(root) if matches!(root.node(), KernelTermNode::MachineLiteral(_)) => {
            (!retain_literals && !typed_scalars)
                .then(|| root.retained_machine_leaf())
                .flatten()
        }
        V::Shared(root) => (!typed_scalars)
            .then(|| {
                root.machine_constant_reading()
                    .map(|literal| literal.old_term())
                    .or_else(|| operand.variable().copied().map(OldMachineTerm::var))
            })
            .flatten()
            .or_else(|| root.machine_read_leaf().cloned())
            .or_else(|| {
                // C promotions of narrow variables and signedness casts of
                // words must file the same bound during source replay.
                if !promotion_words || !is_promotion_atom(root) {
                    return None;
                }
                let crate::kernel::KernelTermNode::MachineCast {
                    source,
                    destination,
                    operand,
                    ..
                } = root.node()
                else {
                    return None;
                };
                let sign_cast = crate::kernel::is_sign_cast32(*source, *destination);
                let word = match operand.node() {
                    crate::kernel::KernelTermNode::Variable(variable) => {
                        OldMachineTerm::var(*variable)
                    }
                    crate::kernel::KernelTermNode::MachineCast {
                        encoding: crate::kernel::MachineCastSpelling::UInt32From64,
                        operand,
                        ..
                    } if sign_cast => OldMachineTerm::legacy_cast(
                        crate::kernel::MachineCastSpelling::UInt32From64,
                        Box::new(OldMachineTerm::var(*V::Shared(operand).variable()?)),
                    ),
                    _ => return None,
                };
                Some(OldMachineTerm::machine_integer_cast(
                    *source,
                    *destination,
                    word,
                ))
            }),
        V::Old(_) => None,
    });
    (operands, atoms)
}

/// A C promotion of a narrow variable, or a signedness cast of a word
/// variable: a comparison atom whose bound source replay files.
pub(in crate::kernel) fn is_promotion_atom(root: &KernelTerm) -> bool {
    let KernelTermNode::MachineCast {
        encoding: crate::kernel::MachineCastSpelling::Generic,
        source,
        destination,
        operand,
    } = root.node()
    else {
        return false;
    };
    let sign_cast = crate::kernel::is_sign_cast32(*source, *destination);
    if !sign_cast && !crate::kernel::is_narrow_widening32(*source, *destination) {
        return false;
    }
    match operand.node() {
        KernelTermNode::Variable(_) => true,
        KernelTermNode::MachineCast {
            encoding: crate::kernel::MachineCastSpelling::UInt32From64,
            operand,
            ..
        } => {
            sign_cast
                && crate::kernel::MachineOperandView::Shared(operand)
                    .variable()
                    .is_some()
        }
        _ => false,
    }
}

fn observation_comparison(
    format: MachineIntegerType,
    relation: crate::kernel::CompareRelation,
    operands: [crate::kernel::MachineOperandView<'_>; 2],
) -> Option<StoredConditionTerm> {
    use crate::kernel::{CompareRelation as R, MachineOperandView as V};
    let [left, right] = operands.map(|operand| {
        if let V::Shared(root) = operand
            && let KernelTermNode::MachineLiteral(literal) = root.node()
        {
            let (source, _) = literal.written_bits();
            let constant = if source.format().bits() == format.format().bits() {
                literal
                    .constant_at(source)
                    .map(|value| value.convert_modulo(format.format()))
            } else {
                literal.constant_at(format)
            };
            if let Some(constant) = constant {
                crate::instrumentation::record_deterministic_work(1);
                return Some(IntegerTerm::constant(constant.to_integer()));
            }
        }
        Some(if let Some(literal) = operand.literal() {
            // Native wide equality uses an Int64 word comparison even when
            // its literals were written as UInt64. Retain the word's bits
            // while giving its Integer observation the comparison's sign.
            let literal = if let Some((source, _)) = operand.written_literal_bits()
                && source.format().bits() == format.format().bits()
            {
                OldMachineTerm::machine_integer_cast(source, format, literal)
            } else {
                literal
            };
            IntegerTerm::from_machine(format, literal).expect("typed comparison literal")
        } else {
            IntegerTerm::Machine(match operand {
                V::Old(value) => SharedMachineIntegerTerm::intern(format, value.clone()),
                V::Shared(root) => SharedMachineIntegerTerm::observe_shared_same_width(
                    format, root,
                )
                .or_else(|| {
                    SharedMachineIntegerTerm::observe_shared(
                        format,
                        root.with_machine_observation_type(format),
                    )
                })?,
            })
        })
    });
    let (left, right) = (left?, right?);
    Some(match relation {
        R::Equal => crate::kernel::IntegerComparisonOperator::Equal.condition(left, right),
        R::LessThan => crate::kernel::IntegerComparisonOperator::LessThan.condition(left, right),
        R::LessEqual => crate::kernel::IntegerComparisonOperator::LessEqual.condition(left, right),
        R::GreaterThan => {
            crate::kernel::IntegerComparisonOperator::GreaterThan.condition(left, right)
        }
        R::GreaterEqual => {
            crate::kernel::IntegerComparisonOperator::GreaterEqual.condition(left, right)
        }
    })
}

/// Retain native arithmetic at an explicit checking boundary. This is a
/// syntax-only reading of the selected comparison, not a lowering policy.
#[cfg(test)]
pub(crate) fn retained_arithmetic_comparison(
    condition: BooleanOperandView<'_>,
) -> Option<StoredConditionTerm> {
    let (format, relation, operands) = condition.comparison()?;
    retained_operand_comparison(format, relation, operands)
}

pub(crate) fn retained_operand_comparison(
    format: MachineIntegerType,
    relation: crate::kernel::CompareRelation,
    operands: [crate::kernel::MachineOperandView<'_>; 2],
) -> Option<StoredConditionTerm> {
    if !matches!(
        format,
        MachineIntegerType::Int32
            | MachineIntegerType::UInt32
            | MachineIntegerType::Int64
            | MachineIntegerType::UInt64
    ) {
        return None;
    }
    use crate::kernel::{KernelTerm, MachineBinaryOp as O, MachineOperandView as V};
    let roots = operands.map(|operand| {
        operand
            .binary()
            .filter(|(_, op, _)| {
                matches!(
                    op,
                    O::Add
                        | O::Subtract
                        | O::Multiply
                        | O::Divide
                        | O::Remainder
                        | O::ShiftLeft
                        | O::ShiftRight
                )
            })
            .map(|_| KernelTerm::retained_machine_operand(format, operand))
    });
    if roots.iter().all(Option::is_none) {
        return None;
    }
    Some(condition_for_operand_views(
        format,
        relation,
        std::array::from_fn(|i| roots[i].as_ref().map(V::Shared).unwrap_or(operands[i])),
    ))
}

/// A comparison query retaining its original shared operand identities.
/// Boxed conditions are an explicit compatibility output for unmigrated callers.
#[derive(Clone)]
pub(crate) struct NativeComparisonView<'a> {
    pub(crate) format: MachineIntegerType,
    pub(crate) relation: Relation,
    pub(crate) operands: [ComparisonOperand<'a>; 2],
}

#[derive(Clone)]
pub(crate) enum ComparisonOperand<'a> {
    Observation(SharedMachineIntegerTerm),
    Literal(crate::kernel::StoredMachineTerm),
    Owned(OldMachineTerm),
    Written(&'a OldMachineTerm),
}

impl ComparisonOperand<'_> {
    pub(super) fn literal_at(
        format: MachineIntegerType,
        integer: &num_bigint::BigInt,
    ) -> Option<Self> {
        let value = crate::kernel::MachineIntegerConstant::from_integer(format.format(), integer)?;
        Some(Self::Literal(
            crate::kernel::StoredMachineTerm::from_root(KernelTerm::machine_word(
                format,
                value.bits(),
            ))
            .expect("typed comparison literal"),
        ))
    }

    /// A predicate needs the producer's written operand, even when its
    /// observation identity is shared with a differently written read.
    pub(in crate::kernel) fn written_operand_view(&self) -> MachineOperandView<'_> {
        if let Self::Observation(machine) = self {
            if let Some(word) = machine.supplied_written_operand() {
                return MachineOperandView::Old(word);
            }
            if let Some(root) = machine.written_root() {
                return MachineOperandView::Shared(root);
            }
        }
        self.operand_view()
    }

    pub(crate) fn operand_view(&self) -> crate::kernel::MachineOperandView<'_> {
        match self {
            Self::Observation(machine) => machine.operand_view(),
            Self::Literal(value) => value.operand_view(),
            Self::Owned(value) => crate::kernel::MachineOperandView::Old(value),
            Self::Written(value) => crate::kernel::MachineOperandView::Old(value),
        }
    }

    /// The operand's written word, owned. A literal's word is its own leaf,
    /// built from its root without exporting the stored value.
    pub(crate) fn written_word(&self) -> OldMachineTerm {
        if let Self::Literal(value) = self
            && let Some(literal) = value.operand_view().literal()
        {
            return literal;
        }
        self.boxed_value().clone()
    }

    pub(crate) fn boxed_value(&self) -> &OldMachineTerm {
        match self {
            Self::Observation(machine) => machine
                .unexported_read_leaf()
                .unwrap_or_else(|| machine.value()),
            Self::Literal(value) => value.old_form(),
            Self::Owned(value) => value,
            Self::Written(value) => value,
        }
    }
}

impl NativeComparisonView<'_> {
    /// A shared reading of the existing 32-bit additive cancellation rule.
    /// Only the selected roots and at most four child identities are inspected.
    pub(crate) fn cancelled_equality(&self) -> Option<NativeComparisonView<'static>> {
        use crate::kernel::{KernelTermImport, MachineBinaryOp, MachineOperandView as V};
        if self.format.format().bits() != 32
            || !matches!(self.relation, Relation::Equal | Relation::NotEqual)
        {
            return None;
        }
        let [left, right] = self
            .operands
            .each_ref()
            .map(|operand| operand.operand_view());
        fn sum(view: V<'_>) -> Option<(MachineIntegerType, MachineBinaryOp, [V<'_>; 2])> {
            view.binary().filter(|(format, operation, _)| {
                format.format().bits() == 32 && *operation == MachineBinaryOp::Add
            })
        }
        let same = |format, a: V<'_>, b: V<'_>| match (a, b) {
            (V::Shared(a), V::Shared(b)) => a == b,
            (V::Old(a), V::Old(b)) => a == b,
            (V::Shared(a), V::Old(b)) | (V::Old(b), V::Shared(a)) => {
                KernelTermImport::default()
                    .machine_arithmetic(format, b)
                    .as_ref()
                    == Some(a)
            }
        };
        let owned = |view: V<'_>| match view {
            V::Shared(_) => ComparisonOperand::Observation(view.retain(self.format)),
            V::Old(term) => ComparisonOperand::Owned(term.clone()),
        };
        let result = |a, b| NativeComparisonView {
            format: self.format,
            relation: self.relation,
            operands: [a, b],
        };
        if let (Some((lf, _, [a, b])), Some((rf, _, [c, d]))) = (sum(left), sum(right))
            && lf == rf
        {
            for ((kept, other), (matched, remainder)) in [
                ((a, b), (c, d)),
                ((a, b), (d, c)),
                ((b, a), (c, d)),
                ((b, a), (d, c)),
            ] {
                if same(lf, kept, matched) {
                    return Some(result(owned(other), owned(remainder)));
                }
            }
        }
        for (side, partner, reverse) in [(left, right, false), (right, left, true)] {
            if let Some((format, _, [a, b])) = sum(side) {
                for (kept, other) in [(a, b), (b, a)] {
                    if same(format, kept, partner) {
                        let zero = ComparisonOperand::literal_at(format, &0.into())
                            .expect("zero fits the operand format");
                        return Some(if reverse {
                            result(zero, owned(other))
                        } else {
                            result(owned(other), zero)
                        });
                    }
                }
            }
        }
        None
    }

    pub(crate) fn cancelled_form(mut self) -> Self {
        while let Some(next) = self.cancelled_equality() {
            self = next;
        }
        self
    }

    /// The value-preserving 32-bit reading of a narrow comparison, retaining
    /// shared operands. Checking folds only the two cast roots.
    pub(crate) fn widened(&self) -> Option<NativeComparisonView<'static>> {
        if self.format.format().bits() >= 32 {
            return None;
        }
        let destination = MachineIntegerType::Int32;
        let operands = self.operands.each_ref().map(|operand| {
            if let ComparisonOperand::Literal(_) = operand {
                let literal = operand
                    .operand_view()
                    .written_literal()
                    .expect("literal operand");
                let integer = literal
                    .constant_at(self.format)
                    .expect("operand format")
                    .to_integer();
                return ComparisonOperand::literal_at(destination, &integer)
                    .expect("narrow literal widens to int32");
            }
            match operand.operand_view() {
                crate::kernel::MachineOperandView::Shared(term) => ComparisonOperand::Observation(
                    SharedMachineIntegerTerm::from_shared(
                        destination,
                        term.checking_machine_cast(self.format, destination),
                    )
                    .expect("shared widening"),
                ),
                crate::kernel::MachineOperandView::Old(term) => ComparisonOperand::Owned(
                    super::conversion::convert_term(self.format, destination, term.clone()),
                ),
            }
        });
        Some(NativeComparisonView {
            format: destination,
            relation: self.relation,
            operands,
        })
    }

    /// An exact Integer reading retaining the carrier's shared operands.
    /// This is a checking consequence; the original lowered term is untouched.
    pub(crate) fn integer_condition(&self) -> StoredConditionTerm {
        let operator = match self.relation {
            Relation::Equal => IntegerComparisonOperator::Equal,
            Relation::NotEqual => IntegerComparisonOperator::NotEqual,
            Relation::Less => IntegerComparisonOperator::LessThan,
            Relation::LessEqual => IntegerComparisonOperator::LessEqual,
        };
        let [left, right] = self.integer_operands();
        operator.written(left, right)
    }

    fn integer_operands(&self) -> [SharedIntegerTerm; 2] {
        self.operands.each_ref().map(|operand| match operand {
            ComparisonOperand::Observation(value) => IntegerTerm::Machine(value.clone()).into(),
            ComparisonOperand::Literal(literal) => literal
                .operand_view()
                .observe(self.format)
                .expect("comparison literal has its declared format")
                .into(),
            other => IntegerTerm::from_machine(self.format, other.boxed_value().clone())
                .expect("comparison carrier has its declared format")
                .into(),
        })
    }

    /// Match the native comparison representation's polarity for exact
    /// quantified-body identity: disequality is a false equality.
    pub(crate) fn integer_proposition(&self) -> Proposition {
        if self.relation == Relation::NotEqual {
            let [left, right] = self.integer_operands();
            Proposition::condition_is(IntegerComparisonOperator::Equal.written(left, right), false)
        } else {
            Proposition::condition_is(self.integer_condition(), true)
        }
    }

    /// A checking reading that retains arithmetic in the shared arena.
    /// Only fixed-size leaves and already-written native operands use Compare.
    pub(crate) fn retained_condition(&self) -> (StoredConditionTerm, bool) {
        (
            condition_for_operand_views(
                self.format,
                self.machine_relation(),
                self.operands
                    .each_ref()
                    .map(|operand| operand.operand_view()),
            ),
            self.relation != Relation::NotEqual,
        )
    }

    /// Fold a comparison of plain written atoms without opening either observation.
    /// Compound operands also have legacy folds that may change their spelling.
    fn canonical_atom_condition(&self) -> Option<(StoredConditionTerm, bool)> {
        let relation = self.machine_relation();
        let observation = comparison_observation(self.format, relation);
        let atoms = self.operands.each_ref().map(|operand| {
            let view = match operand {
                ComparisonOperand::Observation(machine) => {
                    let root = machine.written_root()?;
                    if !matches!(
                        root.node(),
                        KernelTermNode::Variable(_) | KernelTermNode::MachineLiteral(_)
                    ) {
                        return None;
                    }
                    MachineOperandView::Shared(root)
                }
                other => other.operand_view(),
            };
            if view.variable().is_none() {
                let (written, bits) = view.written_literal_bits()?;
                if bits > written.format().mask()
                    || (written != self.format
                        && !(written.format().bits() == self.format.format().bits()
                            && (self.format.format().bits() == 32
                                || (self.format.format().bits() == 64
                                    && relation == CompareRelation::Equal))))
                {
                    return None;
                }
            }
            comparison_atom_root(observation, view, true)
        });
        let [left, right] = atoms;
        let condition = KernelTerm::boolean_comparison(self.format, relation, [left?, right?]);
        Some((
            StoredConditionTerm::from_root(condition).expect("machine comparison"),
            self.relation != Relation::NotEqual,
        ))
    }

    fn machine_relation(&self) -> CompareRelation {
        match self.relation {
            Relation::Equal | Relation::NotEqual => CompareRelation::Equal,
            Relation::Less => CompareRelation::LessThan,
            Relation::LessEqual => CompareRelation::LessEqual,
        }
    }

    pub(crate) fn canonical_condition(&self) -> Option<(StoredConditionTerm, bool)> {
        self.canonical_atom_condition().or_else(|| {
            Some((
                StoredConditionTerm::machine_compare_views(
                    self.format,
                    self.machine_relation(),
                    [
                        self.operands[0].operand_view(),
                        self.operands[1].operand_view(),
                    ],
                ),
                self.relation != Relation::NotEqual,
            ))
        })
    }
}

/// Normalize a comparison's polarity while retaining its producer's operands.
pub(crate) fn comparison_field_view(
    condition: BooleanOperandView<'_>,
    value: bool,
) -> Option<NativeComparisonView<'_>> {
    if condition.is_integer_comparison() {
        return native_comparison_view(condition, value).map(NativeComparisonView::cancelled_form);
    }
    let view = structural_boolean_comparison_view(condition)?;
    Some(machine_comparison_view(
        view.format,
        view.relation,
        view.operands,
        value,
    ))
}

/// Read either producer at its written machine format, preserving casts in Integer observations.
pub(crate) fn structural_comparison_field_view(
    condition: BooleanOperandView<'_>,
    value: bool,
) -> Option<NativeComparisonView<'_>> {
    if condition.is_integer_comparison() {
        structural_native_comparison_view(condition, value)
    } else {
        comparison_field_view(condition, value)
    }
}

pub(in crate::kernel) fn machine_comparison_view(
    format: MachineIntegerType,
    relation: crate::kernel::CompareRelation,
    [left, right]: [ComparisonOperand<'_>; 2],
    value: bool,
) -> NativeComparisonView<'_> {
    let (relation, operands) = directed_machine_comparison(relation, [left, right], value);
    NativeComparisonView {
        format,
        relation,
        operands,
    }
}

pub(crate) fn directed_machine_comparison<T>(
    relation: crate::kernel::CompareRelation,
    [left, right]: [T; 2],
    value: bool,
) -> (Relation, [T; 2]) {
    use crate::kernel::CompareRelation as R;
    let (relation, left, right) = match (relation, value) {
        (R::Equal, true) => (Relation::Equal, left, right),
        (R::Equal, false) => (Relation::NotEqual, left, right),
        (R::LessThan, true) | (R::GreaterEqual, false) => (Relation::Less, left, right),
        (R::LessEqual, true) | (R::GreaterThan, false) => (Relation::LessEqual, left, right),
        (R::GreaterThan, true) | (R::LessEqual, false) => (Relation::Less, right, left),
        (R::GreaterEqual, true) | (R::LessThan, false) => (Relation::LessEqual, right, left),
    };
    (relation, [left, right])
}

pub(crate) fn native_comparison_view(
    condition: BooleanOperandView<'_>,
    value: bool,
) -> Option<NativeComparisonView<'static>> {
    let (operator, operands) = written_integer_comparison(condition)?;
    native_comparison_from_integer_operands(operator, operands.each_ref(), value)
}

/// Read a shared Integer comparison for the memory-erased fact index.
/// The outer option is absent if a compatibility operand is still needed.
/// The inner option is absent when this comparison has only an exact key.
pub(crate) fn retained_integer_observation_comparison(
    operator: IntegerComparisonOperator,
    arguments: &[KernelTerm; 2],
    value: bool,
) -> Option<Option<NativeComparisonView<'static>>> {
    use KernelTermNode as Node;
    if !arguments
        .iter()
        .any(|argument| matches!(argument.node(), Node::MachineObservation { .. }))
        || arguments.iter().any(|argument| {
            matches!(
                argument.node(),
                Node::Variable(_)
                    | Node::Call { .. }
                    | Node::Fold(_)
                    | Node::IntegerIf { .. }
                    | Node::Match(_)
            ) || matches!(argument.node(), Node::IntegerLiteral(value) if value.bits() > 128)
        })
    {
        // Only a machine observation or literal arithmetic can change its
        // outer form. A literal wider than any machine format has no bridge.
        return Some(None);
    }
    let operand = |argument: &KernelTerm| -> Option<SharedIntegerTerm> {
        match argument.node() {
            Node::MachineObservation { format, operand } => Some(
                IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(
                    *format,
                    operand.clone(),
                )?)
                .into(),
            ),
            Node::IntegerLiteral(value) => Some(IntegerTerm::Constant(value.clone()).into()),
            _ => None,
        }
    };
    let [left, right] = arguments.each_ref().map(operand);
    Some(native_comparison_from_integer_operands(
        operator,
        [&left?, &right?],
        value,
    ))
}

pub(crate) fn native_comparison_from_integer_operands(
    operator: IntegerComparisonOperator,
    written: [&SharedIntegerTerm; 2],
    value: bool,
) -> Option<NativeComparisonView<'static>> {
    // Numeric evaluation belongs in the checking comparison form. Surface
    // lowering uses the structural reading below, retaining arithmetic.
    // An observation is read through its value relations (rule W):
    // `to_integer(d as int128) != 0` is `d != 0`.
    let operand = |term: &SharedIntegerTerm| -> Option<SharedIntegerTerm> {
        if let Some(read) = term.observation_value_reading() {
            return Some(read);
        }
        if !term.is_literal_arithmetic()
            || matches!(term.root().node(), KernelTermNode::IntegerLiteral(_))
        {
            return Some(term.clone());
        }
        crate::kernel::proof::integer_arithmetic::literal_integer_value(term)
            .map(|value| IntegerTerm::constant(value).into())
    };
    let [left, right] = written;
    let (read_left, read_right) = (operand(left)?, operand(right)?);
    let (relation, left, right) =
        order_integer_operands(operator, [&read_left, &read_right], value);
    // Exact extensions can expose different formats. Retry at the written
    // formats when the value readings no longer share a machine format.
    structural_native_comparison_from_roots(relation, left.root(), right.root()).or_else(|| {
        let (relation, left, right) = order_integer_operands(operator, written, value);
        structural_native_comparison_from_roots(relation, left.root(), right.root())
    })
}

pub(crate) fn structural_native_comparison_of_integer_observation(
    condition: BooleanOperandView<'_>,
    value: bool,
) -> Option<(StoredConditionTerm, bool)> {
    let (operator, operands) = written_integer_comparison(condition)?;
    structural_comparison_from_integer_operands(operator, operands.each_ref(), value)?
        .canonical_condition()
        .map(|spelling| in_written_orientation(operator, spelling))
}

/// The machine spelling of a specification comparison, when its immediate
/// Integer operands observe one machine format and the comparison stays
/// nonconstant. It keeps the written orientation: `to_integer(u) > 126`
/// spells `u > 126`, as the native comparison written directly does.
pub(in crate::kernel) fn stored_machine_spelling(
    operator: IntegerComparisonOperator,
    operands: [&KernelTerm; 2],
) -> Option<(crate::kernel::StoredConditionTerm, bool)> {
    ordered_machine_spelling(operator, operands)
        .map(|spelling| in_written_orientation(operator, spelling))
}

/// A machine spelling of the written `operator` built over the operands
/// `order_integer_operands` put in `<` order (the written right first), with
/// the written order restored: `b < a` for a written `a > b` becomes `a > b`.
pub(in crate::kernel) fn in_written_orientation(
    operator: IntegerComparisonOperator,
    (condition, truth): (StoredConditionTerm, bool),
) -> (StoredConditionTerm, bool) {
    let converse = match operator {
        IntegerComparisonOperator::GreaterThan => CompareRelation::GreaterThan,
        IntegerComparisonOperator::GreaterEqual => CompareRelation::GreaterEqual,
        _ => return (condition, truth),
    };
    let Some(root) = condition.root() else {
        return (condition, truth);
    };
    let KernelTermNode::BoolCompare {
        format,
        relation,
        arguments: [right, left],
    } = root.node()
    else {
        return (condition, truth);
    };
    let relation = match (relation, converse) {
        (CompareRelation::LessThan, CompareRelation::GreaterThan)
        | (CompareRelation::LessEqual, CompareRelation::GreaterEqual) => converse,
        _ => return (condition, truth),
    };
    let root = KernelTerm::boolean_comparison_raw(*format, relation, [left.clone(), right.clone()]);
    (
        StoredConditionTerm::from_root(root).expect("machine comparison"),
        truth,
    )
}

/// [`stored_machine_spelling`] in the `<` order of [`order_integer_operands`].
fn ordered_machine_spelling(
    operator: IntegerComparisonOperator,
    operands: [&KernelTerm; 2],
) -> Option<(crate::kernel::StoredConditionTerm, bool)> {
    match operands.map(KernelTerm::node) {
        [
            KernelTermNode::MachineObservation { .. },
            KernelTermNode::MachineObservation { .. },
        ]
        | [
            KernelTermNode::MachineObservation { .. },
            KernelTermNode::IntegerLiteral(_),
        ]
        | [
            KernelTermNode::IntegerLiteral(_),
            KernelTermNode::MachineObservation { .. },
        ] => {}
        _ => return None,
    }
    let (relation, left, right) = order_integer_operands(operator, operands, true);
    let view = structural_native_comparison_from_roots(relation, left, right)?;
    if let Some((condition, truth)) = view.canonical_atom_condition() {
        return condition
            .producer_view()
            .constant()
            .is_none()
            .then_some((condition, truth));
    }
    if view.operands.iter().any(|operand| {
        matches!(operand, ComparisonOperand::Observation(machine)
            if machine.shared_operand().is_some_and(KernelTerm::has_machine_folds))
    }) {
        let words = view
            .operands
            .each_ref()
            .map(ComparisonOperand::operand_view);
        let comparison = match relation {
            Relation::Equal | Relation::NotEqual => CompareRelation::Equal,
            Relation::Less => CompareRelation::LessThan,
            Relation::LessEqual => CompareRelation::LessEqual,
        };
        // Wide word equality shares one signed predicate carrier.
        let format = match (view.format, comparison) {
            (MachineIntegerType::UInt64, CompareRelation::Equal) => MachineIntegerType::Int64,
            (format, _) => format,
        };
        let condition = StoredConditionTerm::machine_compare_views(format, comparison, words);
        return condition
            .producer_view()
            .constant()
            .is_none()
            .then_some((condition, relation != Relation::NotEqual));
    }
    // The canonical constructor still takes written words. A typed variable
    // can supply its exact leaf without populating its observation's output.
    let [left_word, right_word] = view.operands.each_ref().map(|operand| {
        if let ComparisonOperand::Observation(machine) = operand
            && let Some(root) = machine.shared_operand()
            && root.is_machine_variable()
            && machine.retained_written_operand().is_none()
        {
            return root.retained_machine_leaf().expect("machine variable");
        }
        operand.written_word()
    });
    let (native, truth) =
        representation::comparison(view.format, view.relation, left_word, right_word)?;
    if native.producer_view().constant().is_some() {
        return None;
    }
    if let Some((format, relation, [written_left, written_right])) =
        native.producer_view().comparison()
    {
        // Canonical comparison construction preserves a variable observation
        // and converts a literal to the selected machine format. More complex
        // operands can be rewritten and must come from the canonical output.
        let operand = |root: &KernelTerm, written: MachineOperandView<'_>| match root.node() {
            KernelTermNode::MachineObservation { operand, .. }
                if matches!(operand.node(), KernelTermNode::Variable(_)) =>
            {
                Some(operand.with_machine_observation_type(format))
            }
            KernelTermNode::IntegerLiteral(_) => {
                KernelTerm::from_written_leaf(format, written.written_leaf()?)
            }
            _ => None,
        };
        if let (Some(a), Some(b)) = (operand(left, written_left), operand(right, written_right)) {
            let root = KernelTerm::boolean_comparison_raw(format, relation, [a, b]);
            return Some((
                StoredConditionTerm::from_root(root).expect("machine comparison"),
                truth,
            ));
        }
    }
    Some((native, truth))
}

pub(crate) fn structural_native_comparison_view(
    condition: BooleanOperandView<'_>,
    value: bool,
) -> Option<NativeComparisonView<'static>> {
    let (operator, operands) = written_integer_comparison(condition)?;
    structural_comparison_from_integer_operands(operator, operands.each_ref(), value)
}

pub(crate) fn structural_comparison_from_integer_operands(
    operator: IntegerComparisonOperator,
    operands: [&SharedIntegerTerm; 2],
    value: bool,
) -> Option<NativeComparisonView<'static>> {
    let (relation, left, right) = order_integer_operands(operator, operands, value);
    structural_native_comparison_from_roots(relation, left.root(), right.root())
}

/// One side of an Integer comparison that has a native reading: a machine
/// observation or a constant. Read from a native term or, without building
/// its Integer output, from a shared root.
enum ComparisonSide<'a> {
    Observation(SharedMachineIntegerTerm),
    Constant(&'a num_bigint::BigInt),
}

impl<'a> ComparisonSide<'a> {
    fn of_native(term: &'a IntegerTerm) -> Option<Self> {
        match term {
            IntegerTerm::Machine(machine) => Some(Self::Observation(machine.clone())),
            IntegerTerm::Constant(constant) => Some(Self::Constant(constant)),
            _ => None,
        }
    }

    /// The side a root's Integer output would spell: a literal is its
    /// constant and an observation node is its exact observation.
    fn of_root(root: &'a KernelTerm) -> Option<Self> {
        match root.node() {
            KernelTermNode::IntegerLiteral(constant) => Some(Self::Constant(constant)),
            KernelTermNode::MachineObservation { .. } => root
                .exact_shared_integer_observation()
                .map(Self::Observation),
            _ => None,
        }
    }
}

fn structural_native_comparison_from_roots(
    relation: Relation,
    left: &KernelTerm,
    right: &KernelTerm,
) -> Option<NativeComparisonView<'static>> {
    let (left, right) = (
        ComparisonSide::of_root(left)?,
        ComparisonSide::of_root(right)?,
    );
    // A 128-bit comparison has a native node, but the kernel's order
    // reasoning (the difference graph, interval bounds) works on its
    // Integer form, so an Integer comparison of 128-bit observations keeps
    // that spelling (`representation::spells_comparison_natively`).
    let spelled_natively = |side: &ComparisonSide<'_>| match side {
        ComparisonSide::Observation(machine) => {
            representation::spells_comparison_natively(machine.ty())
        }
        ComparisonSide::Constant(_) => true,
    };
    if !spelled_natively(&left) || !spelled_natively(&right) {
        return None;
    }
    comparison_view_at_format_from_sides(relation, left, right)
}

/// Whether `proposition` is an Integer comparison of exact observations of
/// a 128-bit format (or of one and a constant it represents): the reading
/// of that format's native comparison, which keeps its Integer spelling
/// ([`representation::spells_comparison_natively`]). One match on the root
/// and the two sides.
pub(crate) fn reads_wide_integer_observations(proposition: &Proposition) -> bool {
    let Some((operator, operands, value)) = proposition.written_integer_comparison() else {
        return false;
    };
    let (relation, left, right) = order_integer_operands(operator, operands.each_ref(), value);
    comparison_view_at_format_from_handles(relation, left, right)
        .is_some_and(|view| !representation::spells_comparison_natively(view.format))
}

fn comparison_view_at_format_from_handles(
    relation: Relation,
    left: &SharedIntegerTerm,
    right: &SharedIntegerTerm,
) -> Option<NativeComparisonView<'static>> {
    comparison_view_at_format_from_sides(
        relation,
        ComparisonSide::of_root(left.root())?,
        ComparisonSide::of_root(right.root())?,
    )
}

fn comparison_view_at_format_from_operands(
    relation: Relation,
    left: &IntegerTerm,
    right: &IntegerTerm,
) -> Option<NativeComparisonView<'static>> {
    comparison_view_at_format_from_sides(
        relation,
        ComparisonSide::of_native(left)?,
        ComparisonSide::of_native(right)?,
    )
}

fn comparison_view_at_format_from_sides(
    relation: Relation,
    left: ComparisonSide<'_>,
    right: ComparisonSide<'_>,
) -> Option<NativeComparisonView<'static>> {
    let ty = match (&left, &right) {
        (ComparisonSide::Observation(left), ComparisonSide::Observation(right))
            if left.ty() == right.ty() =>
        {
            left.ty()
        }
        (ComparisonSide::Observation(machine), ComparisonSide::Constant(_))
        | (ComparisonSide::Constant(_), ComparisonSide::Observation(machine)) => machine.ty(),
        _ => return None,
    };
    // An 8- or 16-bit observation is a native value of its format, compared
    // natively at it; a constant is that format's constant. An observation
    // whose operand is a word of another width (the byte of a 32-bit sum)
    // has no native comparison: its root width, read in O(1), decides.
    let narrow = ty.format().bits() < 32;
    let carrier = |side: ComparisonSide<'_>| -> Option<ComparisonOperand<'static>> {
        match side {
            ComparisonSide::Observation(machine)
                if narrow
                    && machine
                        .operand_view_preserving_casts()
                        .root_width()
                        .is_some_and(|width| {
                            width != crate::kernel::CarrierWidth::of_machine_type(ty)
                        }) =>
            {
                None
            }
            ComparisonSide::Observation(machine) => Some(ComparisonOperand::Observation(machine)),
            ComparisonSide::Constant(constant) => ComparisonOperand::literal_at(ty, constant),
        }
    };
    let left = carrier(left)?;
    let right = carrier(right)?;
    Some(NativeComparisonView {
        format: ty,
        relation,
        operands: [left, right],
    })
}

/// The native comparison an Integer comparison holds exactly when, read
/// through in-range machine operations: each side that is the exact value
/// of a machine `+` or `-` of observations of one format is replaced by
/// that operation's observation
/// (`identity::machine_operation_of_integer_value`), and the result is read
/// as [`native_comparison_of_integer_observation`] reads it.
/// `to_integer(a) <= 4294967295 - to_integer(b)` on `uint32` reads as
/// `a <= 4294967295u32 - b`. The returned bounds are what each replaced
/// operation needs to equal its exact value; the reading holds only with
/// them. A comparison with no operation side, or whose native form folds
/// to a constant, has no such reading. At most one candidate format per
/// observation the two sides name is tried; nothing else is visited.
#[cfg(test)]
pub(crate) fn native_comparison_through_integer_operations(
    condition: BooleanOperandView<'_>,
    value: bool,
) -> Option<(
    StoredConditionTerm,
    bool,
    Vec<identity::IntegerOperationRangeBound>,
)> {
    let (view, bounds) = comparison_view_through_integer_operations(condition, value)?;
    let (native, truth) = view.canonical_condition()?;
    native.producer_view().comparison()?;
    Some((native, truth, bounds))
}

/// The operation bridge before any legacy condition is exported. Range
/// premises are explicit outputs, so callers retain the same authority checks.
pub(crate) fn comparison_view_through_integer_operations(
    condition: BooleanOperandView<'_>,
    value: bool,
) -> Option<(
    NativeComparisonView<'static>,
    Vec<identity::IntegerOperationRangeBound>,
)> {
    let (operator, operands) = written_integer_comparison(condition)?;
    // Read through value-preserving observations before choosing an operation format.
    let [left, right] = operands
        .each_ref()
        .map(|operand| operand.read_through_ref());
    let ring_operands = |side: &SharedIntegerTerm| match side.node() {
        IntegerNode::Binary(KernelIntegerOperator::Add | KernelIntegerOperator::Subtract, a, b) => {
            Some([a, b])
        }
        _ => None,
    };
    let [left_operands, right_operands] = [left, right].map(ring_operands);
    if left_operands.is_none() && right_operands.is_none() {
        return None;
    }
    // An operation side is read back only when each of its operands is an
    // observation or a constant (`machine_operation_of_integer_value`).
    let leaf = |operand: &SharedIntegerTerm| {
        matches!(
            operand.node(),
            IntegerNode::Machine(_) | IntegerNode::Constant(_)
        )
    };
    if [&left_operands, &right_operands]
        .into_iter()
        .flatten()
        .any(|operands| !operands.iter().all(leaf))
    {
        return None;
    }
    // The machine formats the sides observe, directly or as operands.
    let mut types = Vec::new();
    for (side, operands) in [(left, left_operands), (right, right_operands)] {
        let operands = operands.map_or_else(|| vec![side.clone()], Vec::from);
        for operand in operands {
            if let IntegerNode::Machine(machine) = operand.node()
                && !types.contains(&machine.ty())
            {
                types.push(machine.ty());
            }
        }
    }
    let operation = |side: &SharedIntegerTerm| ring_operands(side).is_some();
    types.into_iter().find_map(|ty| {
        let mut bounds = Vec::new();
        let mut read = |side: &SharedIntegerTerm| -> Option<SharedIntegerTerm> {
            if !operation(side) {
                return Some(side.clone());
            }
            // TODO((B)): read the operation through the observation-only
            // identity form once `machine_integer/identity.rs` has one.
            let (observed, needed) =
                identity::machine_operation_of_integer_value(side.as_ref(), ty)?;
            bounds.extend(needed);
            Some(observed.into())
        };
        let (left, right) = (read(left)?, read(right)?);
        Some((
            native_comparison_from_integer_operands(operator, [&left, &right], value)?,
            bounds,
        ))
    })
}

/// The Integer readings of a native comparison fact
/// ([`integer_observations_of_native_comparison`]), and of a promoted
/// comparison of widenings ([`integer_comparisons_of_widenings`]). A native
/// 8- or 16-bit comparison is the same fact as the `int32` comparison of
/// its operands' widenings (rule K8, [`narrow_comparison_as_int32`]), so it
/// has that comparison's readings.
pub(crate) fn integer_readings_with_promotions(proposition: &Proposition) -> Vec<Proposition> {
    if let Proposition::ConditionIs(condition, value) = proposition {
        let view = condition.producer_view();
        let Some((format, relation, operands)) = view.comparison() else {
            return Vec::new();
        };
        // A comparison of computed operands has one Integer reading, the one
        // its admission files ([`observation_reading`]): a goal is checked
        // through that form first, then through its atoms' spellings.
        if let Some(reading) = observation_reading(format, relation, operands) {
            let mut readings = vec![Proposition::condition_is(reading, *value)];
            readings.extend(integer_observations_of_native_comparison(proposition));
            return readings;
        }
        let promoted = if format.format().bits() < 32 {
            narrow_comparison_as_int32(condition.producer_view())
        } else {
            None
        };
        let view = promoted
            .as_ref()
            .map_or(view, StoredConditionTerm::producer_view);
        let widened = integer_comparisons_of_widenings(view, *value);
        if !widened.is_empty() {
            return widened;
        }
    }
    integer_observations_of_native_comparison(proposition)
}

/// The base whose positivity proves `x - 1 >= 0`, `0 <= x - 1`, or
/// `x - 1 < x`. These signed 32-bit orders require a literal decrement.
pub(in crate::kernel) fn positive_decrement_base(
    condition: BooleanOperandView<'_>,
) -> Option<crate::kernel::MachineOperandView<'_>> {
    let (MachineIntegerType::Int32, relation, operands) = condition.comparison()? else {
        return None;
    };
    positive_decrement_base_of_operands(relation, operands)
}

pub(in crate::kernel) fn positive_decrement_base_of_operands(
    relation: CompareRelation,
    [left, right]: [crate::kernel::MachineOperandView<'_>; 2],
) -> Option<crate::kernel::MachineOperandView<'_>> {
    use crate::kernel::CompareRelation as R;
    let (decrement, other) = match relation {
        R::GreaterEqual | R::LessThan => (left, right),
        R::LessEqual => (right, left),
        _ => return None,
    };
    let (base, 1) = decrement.int32_subtract_const_parts()? else {
        return None;
    };
    if relation == R::LessThan {
        crate::kernel::machine_operand_syntax_cmp(base, other)
            .is_eq()
            .then_some(base)
    } else {
        (other.written_literal_bits() == Some((MachineIntegerType::Int32, 0))).then_some(base)
    }
}

/// A native 8- or 16-bit comparison as the signed `int32` comparison of its
/// operands' widenings, which hold the same values (rule K8): `a <=_u8 b`
/// holds exactly when `widen(a) <= widen(b)` does. Order and interval
/// reasoning keeps its facts on 32-bit terms; this is its one bridge to a
/// native narrow fact, filed beside it and consulted for a native goal. The
/// comparison is built by the folding constructor, so it is the same term a
/// promoted comparison of the widenings is. `None` for any other condition.
/// One match on the root and two widenings.
pub(crate) fn narrow_comparison_as_int32(
    condition: BooleanOperandView<'_>,
) -> Option<StoredConditionTerm> {
    use crate::kernel::{KernelTermExport, MachineOperandView as V};
    let (format, relation, operands) = condition.comparison()?;
    if format.format().bits() >= 32 {
        return None;
    }
    let destination = MachineIntegerType::Int32;
    let widen =
        |term: &OldMachineTerm| super::conversion::convert_term(format, destination, term.clone());
    if let [V::Old(left), V::Old(right)] = operands {
        return Some(widen_written_narrow_comparison(
            format,
            relation,
            [left, right],
        ));
    }
    let [left, right] = operands.map(|operand| {
        Some(match operand {
            V::Shared(root) if root.is_shared_machine_operand() => {
                root.checking_machine_cast(format, destination)
            }
            V::Shared(root)
                if matches!(root.node(), KernelTermNode::IntegerToMachine { destination, .. }
                    if *destination == format)
                    && root.ty() == &crate::kernel::KernelType::Program(format.program_type()) =>
            {
                // The conversion already owns its exact Integer producer.
                root.clone().promote_narrow_to_int32(format)
            }
            V::Shared(root) => {
                let value = KernelTermExport::condition_machine_operand(root).ok()?;
                KernelTerm::retained_machine_operand(destination, V::Old(&widen(&value)))
            }
            V::Old(value) => {
                KernelTerm::retained_machine_operand(destination, V::Old(&widen(value)))
            }
        })
    });
    StoredConditionTerm::from_root(KernelTerm::boolean_comparison(
        destination,
        relation,
        [left?, right?],
    ))
}

pub(in crate::kernel) fn widen_written_narrow_comparison(
    format: MachineIntegerType,
    relation: CompareRelation,
    operands: [&OldMachineTerm; 2],
) -> StoredConditionTerm {
    let destination = MachineIntegerType::Int32;
    let [left, right] =
        operands.map(|term| super::conversion::convert_term(format, destination, term.clone()));
    StoredConditionTerm::machine_compare(destination, relation, left, right)
}

#[test]
fn narrow_promotion_keeps_the_shared_operand_below_its_widening() {
    use crate::kernel::{
        CompareRelation, KernelTermExport, KernelType, MachineBinaryOp, MachineOperandView,
        Variable,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let format = MachineIntegerType::UInt16;
    let [left, right] = [994750, 994751]
        .map(|id| KernelTerm::variable(KernelType::Program(format.program_type()), Variable(id)));
    let sum =
        KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [left, right.clone()]);
    let premise = KernelTerm::boolean_comparison_raw(
        format,
        CompareRelation::GreaterEqual,
        [sum.clone(), right],
    );
    let exports = KernelTermExport::machine_export_count();
    let promoted = narrow_comparison_as_int32(BooleanOperandView::Shared(&premise)).unwrap();
    let (format, relation, [left, _]) = promoted.producer_view().comparison().unwrap();
    assert_eq!(format, MachineIntegerType::Int32);
    assert_eq!(relation, CompareRelation::GreaterEqual);
    let (source, operand) = left.narrow_widening32_operand().unwrap();
    assert_eq!(source, MachineIntegerType::UInt16);
    assert!(matches!(operand, MachineOperandView::Shared(root) if root == &sum));

    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn narrow_promotion_preserves_literal_signedness() {
    use crate::kernel::{CompareRelation, KernelTermImport, MachineIntegerConstant};
    let _session = crate::kernel::VerificationSession::enter();
    for (format, expected) in [
        (MachineIntegerType::Int8, true),
        (MachineIntegerType::UInt8, false),
    ] {
        let literal = |bits| {
            OldMachineTerm::machine_constant(MachineIntegerConstant::from_term_bits(
                format.format(),
                bits,
            ))
        };
        let [left, right] = [literal(255), literal(0)];
        let mut import = KernelTermImport::default();
        let root = KernelTerm::boolean_comparison_raw(
            format,
            CompareRelation::LessThan,
            [&left, &right].map(|term| import.machine(format, term)),
        );
        let written = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
            format,
            CompareRelation::LessThan,
            [&left, &right],
        );
        for input in [written.producer_view(), BooleanOperandView::Shared(&root)] {
            let promoted = narrow_comparison_as_int32(input).unwrap();
            assert_eq!(promoted.producer_view().constant(), Some(expected));
        }
    }
}

#[test]
fn narrow_promotion_keeps_the_opaque_integer_conversion_producer() {
    use crate::kernel::{
        Address, KernelTermExport, LoadKind, ProgramPoint, SymbolicMemory, Variable,
    };

    let _session = crate::kernel::VerificationSession::enter();
    let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
    let cell = Address::symbolic(Variable(994_752));
    let format = MachineIntegerType::Int32;
    let read = KernelTerm::scalar_read_descriptor(format, &point, &cell, LoadKind::Int32).unwrap();
    let integer = SharedIntegerTerm::from(IntegerTerm::Machine(
        SharedMachineIntegerTerm::from_shared(format, read.clone()).unwrap(),
    ));
    for (source, bits, promoted_bits) in [
        (MachineIntegerType::Int8, 0xff, u32::MAX),
        (MachineIntegerType::UInt16, 0xffff, 0xffff),
    ] {
        let conversion = KernelTerm::integer_to_machine(source, integer.root().clone()).unwrap();
        assert!(!conversion.is_shared_machine_operand());
        let literal = KernelTerm::machine_word(source, bits);
        let relation = CompareRelation::LessEqual;
        let comparison = KernelTerm::boolean_comparison_raw(
            source,
            relation,
            [conversion.clone(), literal.clone()],
        );
        let exports = KernelTermExport::machine_export_count();
        let widened = narrow_comparison_as_int32(BooleanOperandView::Shared(&comparison)).unwrap();
        let (carrier, written_relation, [left, bound]) =
            widened.producer_view().comparison().unwrap();
        assert_eq!((carrier, written_relation), (format, relation));
        let (written_source, operand) = left.narrow_widening32_operand().unwrap();
        assert_eq!(written_source, source);
        assert!(matches!(operand, MachineOperandView::Shared(root) if root == &conversion));
        assert_eq!(bound.written_word32(), Some(promoted_bits));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!read.has_cached_native_argument());
        assert!(narrow_comparison_as_int32(widened.producer_view()).is_none());

        let [written_conversion, written_literal] =
            [&conversion, &literal].map(|root| KernelTermExport::machine(root).unwrap());
        let expected = widen_written_narrow_comparison(
            source,
            relation,
            [&written_conversion, &written_literal],
        );
        assert!(widened.matches_written_field(&expected));
    }
}

/// The `int32` spelling a native 8- or 16-bit comparison fact is also filed
/// under by the 32-bit indexes (order bounds, the `int32` equality graph,
/// scalar evidence, exact constants, truth nodes), which read that
/// spelling: [`narrow_comparison_as_int32`], unless it folds to a constant.
/// Each index files it inside its own adjuster, so assuming, forgetting and
/// rebuilding a fact agree.
pub(crate) fn narrow_fact_widening(
    condition: BooleanOperandView<'_>,
) -> Option<StoredConditionTerm> {
    narrow_comparison_as_int32(condition)
        .filter(|widened| widened.producer_view().comparison().is_some())
}

/// [`narrow_comparison_as_int32`] of a condition fact, with its truth.
pub(crate) fn narrow_proposition_as_int32(proposition: &Proposition) -> Option<Proposition> {
    let Proposition::ConditionIs(condition, value) = proposition else {
        return None;
    };
    narrow_comparison_as_int32(condition.producer_view())
        .map(|widened| Proposition::condition_is(widened, *value))
}

/// C compares an 8- or 16-bit value through its widening to `int32`
/// (rule C2): a signed 32-bit comparison whose sides are each such a
/// widening or a constant, at least one a widening, is the Integer
/// comparison of the sides' values, which a widening preserves (K8):
/// `0 <= widen(x)` is `0 <= to_integer(x as int32)`, which the Integer
/// engines read as `0 <= to_integer(x)` (rule W: a widening's observation is
/// built as written and read through to its operand's), so there is one
/// reading. One match on the two sides.
fn integer_comparisons_of_widenings(
    condition: BooleanOperandView<'_>,
    value: bool,
) -> Vec<Proposition> {
    use crate::kernel::{CompareRelation as R, MachineOperandView};
    let Some((MachineIntegerType::Int32, relation, [left, right])) = condition.comparison() else {
        return Vec::new();
    };
    let widening = |side: MachineOperandView<'_>| side.narrow_widening32_operand().is_some();
    if !widening(left) && !widening(right) {
        return Vec::new();
    }
    let side = |term: MachineOperandView<'_>| -> Option<SharedIntegerTerm> {
        if !widening(term) && term.written_word32().is_none() {
            return None;
        }
        term.observe(MachineIntegerType::Int32).map(Into::into)
    };
    let (Some(l), Some(r)) = (side(left), side(right)) else {
        return Vec::new();
    };
    let (condition, truth) = match (relation, value) {
        (R::Equal, truth) => (IntegerComparisonOperator::Equal.written(l, r), truth),
        (R::LessThan, true) | (R::GreaterEqual, false) => {
            (IntegerComparisonOperator::LessThan.written(l, r), true)
        }
        (R::LessEqual, true) | (R::GreaterThan, false) => {
            (IntegerComparisonOperator::LessEqual.written(l, r), true)
        }
        (R::GreaterThan, true) | (R::LessEqual, false) => {
            (IntegerComparisonOperator::LessThan.written(r, l), true)
        }
        (R::GreaterEqual, true) | (R::LessThan, false) => {
            (IntegerComparisonOperator::LessEqual.written(r, l), true)
        }
    };
    vec![Proposition::condition_is(condition, truth)]
}

/// The Integer comparisons of exact observations whose native comparison
/// ([`native_comparison_from_integer_operands`]) is exactly `proposition`,
/// a native comparison fact: `1u32 <= x` gives `1 <= to_integer(x)`. Each
/// candidate is recomputed through the forward map, so only exact
/// converses, up to the fact's equivalent order spellings, are returned. A
/// 32-bit word equality may read as `int32` or as `uint32`
/// (`representation::comparison_readings`).
pub(crate) fn integer_observations_of_native_comparison(
    proposition: &Proposition,
) -> Vec<Proposition> {
    let Proposition::ConditionIs(condition, value) = proposition else {
        return Vec::new();
    };
    let Some((format, written_relation, [left, right])) = condition.producer_view().comparison()
    else {
        return Vec::new();
    };
    // A native order has four spellings (`a >= 1` is `1 <= a`, and a false
    // `0 < x` is `x <= 0`) in every order family; the forward map produces
    // one, so compare against all of them.
    let spellings = std::cell::OnceCell::new();
    let mut lifted = Vec::new();
    for &ty in representation::comparison_readings(format, written_relation) {
        let (Some(left), Some(right)) = (left.observe(ty), right.observe(ty)) else {
            continue;
        };
        // All five candidate spellings use the same two native carriers.
        // Use the observations just read at their actual format and retain
        // the Integer operands only after the converse check succeeds.
        let Some(view) =
            comparison_view_at_format_from_operands(Relation::LessEqual, &left, &right)
        else {
            continue;
        };
        let [a, b] = &view.operands;
        use IntegerComparisonOperator as Op;
        for (operator, first, second, native_operands) in [
            (Op::LessEqual, &left, &right, [a, b]),
            (Op::LessThan, &left, &right, [a, b]),
            (Op::LessEqual, &right, &left, [b, a]),
            (Op::LessThan, &right, &left, [b, a]),
            (Op::Equal, &left, &right, [a, b]),
        ] {
            // Both orientations of a machine equality are equalities. Building
            // candidate orders cannot match either spelling of that premise.
            if written_relation == crate::kernel::CompareRelation::Equal && operator != Op::Equal {
                continue;
            }
            let truth = operator != Op::Equal || *value;
            let (relation, a, b) = order_integer_operands(operator, native_operands, truth);
            let comparison = NativeComparisonView {
                format: view.format,
                relation,
                operands: [a.clone(), b.clone()],
            };
            if comparison
                .canonical_condition()
                .is_some_and(|(native, native_truth)| {
                    (native_truth == *value && native.matches_written_field(condition))
                        || spellings
                            .get_or_init(|| {
                                crate::kernel::proof::fact_reasoning::order_claim_forms(proposition)
                            })
                            .contains(&Proposition::condition_is(native, native_truth))
                })
            {
                let candidate = operator.written(first.clone().into(), second.clone().into());
                lifted.push(Proposition::condition_is(candidate, truth));
                break;
            }
        }
    }
    lifted
}

#[cfg(test)]
mod borrowed_comparison_tests {
    use super::*;

    mod scaling_tests {
        include!(
            "../../scaling_tests/kernel/machine_integer/comparison/borrowed_comparison_tests.rs"
        );
    }

    use crate::kernel::{CompareRelation as R, MachineOperandView, Variable};

    #[test]
    fn narrow_comparison_admission_reads_the_cast_destination_without_export() {
        use crate::kernel::{KernelTerm, KernelType, SharedMachineIntegerTerm, Variable};
        let _session = crate::kernel::VerificationSession::enter();
        let observed = MachineIntegerType::Int8;
        for destination in [MachineIntegerType::UInt8, MachineIntegerType::UInt16] {
            let var = Variable(1_008_352);
            for cast in [
                KernelTerm::integer_to_machine(
                    destination,
                    KernelTerm::variable(KernelType::Integer, var),
                )
                .unwrap(),
                KernelTerm::bool_cast(destination, KernelTerm::variable(KernelType::Bool, var))
                    .unwrap(),
            ] {
                let root = cast.with_machine_observation_type(observed);
                let term = IntegerTerm::Machine(
                    SharedMachineIntegerTerm::from_shared(observed, root.clone()).unwrap(),
                );
                assert_eq!(
                    comparison_view_at_format_from_operands(
                        Relation::Less,
                        &term,
                        &IntegerTerm::constant_i64(2)
                    )
                    .is_some(),
                    destination.format().bits() == observed.format().bits()
                );
                assert!(!root.has_cached_machine_leaf());
            }
        }
    }

    #[test]
    fn promoted_variable_bounds_replay_at_the_written_machine_format() {
        use MachineIntegerType as M;
        use MachineOperandView as V;
        let word = OldMachineTerm::var(Variable(982414));
        for source in [M::Int8, M::UInt8, M::Int16, M::UInt16] {
            let variable = KernelTerm::from_written_machine_leaf(source, &word).unwrap();
            for destination in [M::Int32, M::UInt32] {
                let promoted = variable.checking_machine_cast(source, destination);
                let native =
                    OldMachineTerm::machine_integer_cast(source, destination, word.clone());
                let bound = range::constant_word(destination, &4.into()).unwrap();
                for in_conditional in [false, true] {
                    let compare = |variable| {
                        stored_logical_comparison(
                            destination,
                            R::LessThan,
                            [variable, V::Old(&bound)],
                            in_conditional,
                        )
                    };
                    assert_eq!(
                        compare(V::Shared(&promoted)),
                        compare(V::Old(&native)),
                        "{source:?} to {destination:?}, conditional={in_conditional}"
                    );
                }
            }
        }
    }

    #[test]
    fn literal_native_orders_are_builtin_truths_without_ambient_facts() {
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
            let signed = format.format().is_signed();
            let value = if signed {
                (-1).into()
            } else {
                format.format().bounds().1
            };
            let left = range::constant_word(format, &value).unwrap();
            let right = range::constant_word(format, &0.into()).unwrap();
            for (relation, expected) in [
                (R::Equal, false),
                (R::LessThan, signed),
                (R::LessEqual, signed),
                (R::GreaterThan, !signed),
                (R::GreaterEqual, !signed),
            ] {
                let condition = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    format,
                    relation,
                    [&left, &right],
                );
                assert_eq!(
                    literal_native_comparison_value(condition.producer_view()),
                    Some(expected)
                );
                let shared =
                    crate::kernel::KernelTermImport::default().stored_condition(&condition);
                assert_eq!(
                    closed_condition_value(BooleanOperandView::Shared(&shared)),
                    Some(expected)
                );
                assert!(!shared.has_cached_native_argument());
                for truth in [true, false] {
                    let proposition = Proposition::condition_is(condition.clone(), truth);
                    assert_eq!(
                        crate::kernel::reasoning::path_facts::solve_builtin_prop(&proposition),
                        expected == truth
                    );
                    assert_eq!(
                        crate::kernel::reasoning::path_facts::disprove_builtin_prop(&proposition),
                        expected != truth
                    );
                }
                let symbolic = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    format,
                    relation,
                    [&OldMachineTerm::var(Variable(992597)), &right],
                );
                assert_eq!(
                    literal_native_comparison_value(symbolic.producer_view()),
                    None
                );
            }
        }
    }

    #[test]
    fn integer_operand_comparisons_read_shared_roots_without_integer_output() {
        use crate::kernel::{
            Address, LoadKind, MachineCastSpelling, ProgramPoint, SharedIntegerTerm,
            SharedMachineIntegerTerm, SymbolicMemory,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let read = |format: MachineIntegerType, kind, id| {
            KernelTerm::scalar_read_descriptor(
                format,
                &point,
                &Address::symbolic(Variable(id)),
                kind,
            )
            .unwrap()
        };
        let observe = |format, root: KernelTerm| {
            SharedIntegerTerm::from(IntegerTerm::Machine(
                SharedMachineIntegerTerm::from_shared(format, root).unwrap(),
            ))
        };
        let byte = read(MachineIntegerType::Int8, LoadKind::Int8, 1_008_410);
        // `(int32) b` reads through its widening as the byte's observation.
        let widened = KernelTerm::machine_cast_shared(
            MachineCastSpelling::Generic,
            MachineIntegerType::Int8,
            MachineIntegerType::Int32,
            byte.clone(),
        );
        let word = read(MachineIntegerType::Int32, LoadKind::Int32, 1_008_411);
        let cases = [
            (
                observe(MachineIntegerType::Int32, word.clone()),
                IntegerTerm::constant_i64(5).into(),
            ),
            (
                observe(MachineIntegerType::Int32, widened),
                IntegerTerm::constant_i64(-3).into(),
            ),
            (
                observe(
                    MachineIntegerType::Int32,
                    read(MachineIntegerType::Int32, LoadKind::Int32, 1_008_413),
                ),
                observe(
                    MachineIntegerType::Int32,
                    read(MachineIntegerType::Int32, LoadKind::Int32, 1_008_412),
                ),
            ),
        ];
        assert!(cases[0].0.observation_value_reading().is_none());
        assert!(cases[1].0.observation_value_reading().is_some());
        let questions = [
            IntegerComparisonOperator::LessThan,
            IntegerComparisonOperator::Equal,
        ]
        .into_iter()
        .flat_map(|operator| [(operator, true), (operator, false)]);
        for (left, right) in cases {
            let operands: [&SharedIntegerTerm; 2] = [&left, &right];
            let shared = questions
                .clone()
                .map(|(operator, value)| {
                    native_comparison_from_integer_operands(operator, operands, value)
                        .and_then(|view| view.canonical_condition())
                })
                .collect::<Vec<_>>();
            assert!(shared.iter().all(Option::is_some));
            for operand in operands {
                assert!(!operand.root().has_cached_native_argument());
            }
            // The native reading of the same operands agrees.
            let read = |term: &SharedIntegerTerm| -> SharedIntegerTerm {
                let native = term.as_ref();
                let read = native.value_read();
                if std::ptr::eq(read, native) {
                    term.clone()
                } else {
                    read.clone().into()
                }
            };
            let (read_left, read_right) = (read(&left), read(&right));
            for ((operator, value), shared) in questions.clone().zip(shared) {
                let (relation, a, b) =
                    order_integer_operands(operator, [&read_left, &read_right], value);
                let native = comparison_view_at_format_from_operands(relation, a, b)
                    .and_then(|view| view.canonical_condition());
                assert_eq!(shared, native);
            }
        }
    }

    #[test]
    fn shared_wide_equality_keeps_constant_arithmetic_over_null_addresses() {
        use crate::kernel::{Address, AddressObjectClass, KernelTermImport, MachineBinaryOp};
        let sum = OldMachineTerm::written_binary(
            MachineIntegerType::UInt64,
            MachineBinaryOp::Add,
            OldMachineTerm::IntegerAddress(Box::new(Address::null()), AddressObjectClass::NONE),
            OldMachineTerm::uint64_constant(u64::MAX),
        );
        let condition = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
            MachineIntegerType::Int64,
            R::Equal,
            [&sum, &OldMachineTerm::int64_constant(-1)],
        );
        let root = KernelTermImport::default().stored_condition(&condition);
        assert_eq!(
            closed_condition_value(BooleanOperandView::Shared(&root)),
            Some(true)
        );
        assert!(!root.has_cached_native_argument());
    }

    #[test]
    fn written_comparison_views_borrow_and_normalize_every_relation() {
        for format in super::super::FORMATS {
            for (relation, truth, expected, swapped) in [
                (R::Equal, true, Relation::Equal, false),
                (R::Equal, false, Relation::NotEqual, false),
                (R::LessThan, true, Relation::Less, false),
                (R::LessThan, false, Relation::LessEqual, true),
                (R::LessEqual, true, Relation::LessEqual, false),
                (R::LessEqual, false, Relation::Less, true),
                (R::GreaterThan, true, Relation::Less, true),
                (R::GreaterThan, false, Relation::LessEqual, false),
                (R::GreaterEqual, true, Relation::LessEqual, true),
                (R::GreaterEqual, false, Relation::Less, false),
            ] {
                let condition = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    format,
                    relation,
                    [
                        &OldMachineTerm::var(Variable(982412)),
                        &OldMachineTerm::var(Variable(982413)),
                    ],
                );
                let (_, _, [left, right]) = condition.producer_view().comparison().unwrap();
                let view = comparison_field_view(condition.producer_view(), truth).unwrap();
                assert_eq!(view.format, format);
                assert_eq!(view.relation, expected);
                let written = if swapped {
                    [right, left]
                } else {
                    [left, right]
                };
                for (operand, expected) in view.operands.iter().zip(written) {
                    match (operand, expected) {
                        (ComparisonOperand::Owned(atom), MachineOperandView::Shared(root)) => {
                            assert_eq!(format.format().bits(), 32);
                            assert_eq!(Some(atom.clone()), root.written_machine_atom());
                        }
                        (ComparisonOperand::Written(a), MachineOperandView::Old(b)) => {
                            assert!(std::ptr::eq(*a, b));
                        }
                        (_, MachineOperandView::Shared(expected)) => {
                            let MachineOperandView::Shared(actual) = operand.operand_view() else {
                                panic!("expected the original retained operand");
                            };
                            assert_eq!(actual.id(), expected.id());
                        }
                        _ => panic!("expected the original written operand"),
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod stored_spelling_tests {
    use super::*;
    use crate::kernel::{
        KernelFold, KernelFoldIndex, KernelType, MachineBinaryOp, ProgramType, Variable,
        VerificationSession,
    };

    #[test]
    fn stored_machine_spelling_borrows_the_selected_narrow_read() {
        use crate::kernel::{Address, KernelTermExport, LoadKind, ProgramPoint, SymbolicMemory};

        let _session = VerificationSession::enter();
        let format = MachineIntegerType::UInt16;
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let cell = Address::symbolic(Variable(1_021_805));
        let read = KernelTerm::scalar_read_descriptor(format, &point, &cell, LoadKind::UInt16)
            .expect("UInt16 read");
        let observation = SharedMachineIntegerTerm::from_shared(format, read.clone()).unwrap();
        let integer = SharedIntegerTerm::from(IntegerTerm::Machine(observation.clone()));
        let bound = KernelTerm::integer_literal(0.into());
        let exports = KernelTermExport::machine_export_count();

        let (condition, truth) = stored_machine_spelling(
            IntegerComparisonOperator::NotEqual,
            [integer.root(), &bound],
        )
        .expect("narrow machine comparison");
        assert!(!truth);
        let (written_format, relation, words) = condition
            .producer_view()
            .comparison()
            .expect("comparison words");
        assert_eq!((written_format, relation), (format, CompareRelation::Equal));
        let (selected, selected_cell, kind) = words
            .into_iter()
            .find_map(MachineOperandView::written_read_point)
            .expect("comparison read");
        assert!(selected.written_read_key() == point.written_read_key());
        assert!(selected.is_exact_read());
        assert_eq!(selected_cell, cell);
        assert_eq!(kind, LoadKind::UInt16);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(
            condition
                .root()
                .unwrap()
                .cached_predicate_operands()
                .is_none()
        );
        assert!(!observation.has_boxed_operand());
        assert!(!read.has_cached_native_argument());
    }

    #[test]
    fn retained_comparison_atoms_keep_written_and_observed_literal_signs() {
        use MachineIntegerType::{Int32, Int64, UInt32, UInt64};

        let _session = VerificationSession::enter();
        for (source, reading, bits) in [
            (UInt32, Int32, u32::MAX as u128),
            (Int32, UInt32, u32::MAX as u128),
            (UInt64, Int64, u64::MAX as u128),
            (Int64, UInt64, u64::MAX as u128),
        ] {
            let literal = KernelTerm::machine_word(source, bits);
            let native = OldMachineTerm::literal_word(source, bits);
            let variable = KernelTerm::variable(
                KernelType::Program(reading.program_type()),
                Variable(3_110_405),
            );
            let exports = crate::kernel::KernelTermExport::machine_export_count();
            let (written, reference) = (
                comparison_leaf_root(reading, MachineOperandView::Shared(&literal)).unwrap(),
                import_comparison_leaf(reading, native.clone()),
            );
            assert_eq!(written, reference);
            assert_eq!(
                retained_comparison_operands(
                    reading,
                    CompareRelation::LessThan,
                    [MachineOperandView::Shared(&literal); 2],
                    true,
                ),
                Some([reference.clone(), reference])
            );
            let compared = |right| {
                observation_comparison(
                    reading,
                    CompareRelation::LessThan,
                    [MachineOperandView::Shared(&variable), right],
                )
                .unwrap()
            };
            assert_eq!(
                compared(MachineOperandView::Shared(&literal)),
                compared(MachineOperandView::Old(&native))
            );
            let [first, second] = retained_comparison_operands(
                reading,
                CompareRelation::Equal,
                [MachineOperandView::Shared(&variable); 2],
                true,
            )
            .unwrap();
            assert_eq!(first, second);
            assert_eq!(
                first,
                variable.with_machine_observation_type(comparison_observation(
                    reading,
                    CompareRelation::Equal,
                ))
            );
            assert_eq!(
                crate::kernel::KernelTermExport::machine_export_count(),
                exports
            );
        }
    }

    #[test]
    fn bounded_comparison_operators_preserve_written_children_and_refusals() {
        use crate::kernel::{KernelTermExport, MachineBinaryOp as Op, MachineUnaryOp};
        use MachineIntegerType::{Int32, Int64, UInt32, UInt64};

        let _session = VerificationSession::enter();
        let name = Variable(crate::kernel::eval::LOAD_VARIABLE_RANGE.start);
        let variable = |format: MachineIntegerType| {
            KernelTerm::variable(KernelType::Program(format.program_type()), name)
        };
        let check = |format, operator, source, bits, written_format, written_source| {
            let result = if format == UInt64 { Int64 } else { format };
            let root = KernelTerm::machine_binary_shared(
                format,
                operator,
                [variable(format), KernelTerm::machine_word(source, bits)],
            );
            let expected = OldMachineTerm::written_binary(
                written_format,
                operator,
                OldMachineTerm::var(name),
                OldMachineTerm::literal_word(written_source, bits),
            );
            let expected = KernelTermImport::for_exact_field_inputs().machine(result, &expected);
            let actual =
                bounded_comparison_operand(format, result, MachineOperandView::Shared(&root), true);
            assert_eq!(actual, Some(expected));
            root
        };

        let exports = KernelTermExport::machine_export_count();
        check(UInt32, Op::Subtract, UInt32, 7, Int32, Int32);
        check(UInt32, Op::BitwiseAnd, UInt32, 7, UInt32, UInt32);
        check(UInt64, Op::ShiftRight, Int32, 31, UInt64, Int32);
        check(UInt64, Op::Divide, UInt64, u64::MAX as u128, UInt64, UInt64);

        let complement =
            KernelTerm::machine_unary_shared(UInt64, MachineUnaryOp::BitwiseNot, variable(UInt64));
        let expected = OldMachineTerm::written_unary(
            UInt64,
            MachineUnaryOp::BitwiseNot,
            OldMachineTerm::var(name),
        );
        assert_eq!(
            bounded_comparison_operand(
                UInt64,
                Int64,
                MachineOperandView::Shared(&complement),
                false,
            ),
            Some(KernelTermImport::for_exact_field_inputs().machine(Int64, &expected))
        );

        for (format, operator, count, bits) in [
            (Int32, Op::ShiftRight, Int32, 32),
            (UInt64, Op::ShiftRight, Int32, u32::MAX as u128),
            (UInt64, Op::Divide, UInt64, 0),
            (Int64, Op::Remainder, Int64, u64::MAX as u128),
        ] {
            let root = KernelTerm::machine_binary_shared(
                format,
                operator,
                [variable(format), KernelTerm::machine_word(count, bits)],
            );
            assert!(
                bounded_comparison_operand(format, format, MachineOperandView::Shared(&root), true)
                    .is_none()
            );
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn canonical_comparison_atoms_match_legacy_without_opening_observations() {
        use crate::kernel::{KernelTermExport, MachineIntegerType as M};

        let _session = VerificationSession::enter();
        for format in [M::Int8, M::UInt16, M::Int32, M::UInt32, M::Int64, M::UInt64] {
            let name = Variable(3_112_046);
            let mut operands = [
                (
                    KernelTerm::variable(KernelType::Program(format.program_type()), name),
                    OldMachineTerm::var(name),
                ),
                (
                    KernelTerm::machine_word(format, 0),
                    OldMachineTerm::literal_word(format, 0),
                ),
                (
                    KernelTerm::machine_word(format, format.format().mask()),
                    OldMachineTerm::literal_word(format, format.format().mask()),
                ),
            ]
            .to_vec();
            if format == M::UInt32 {
                operands.push((
                    KernelTerm::machine_word(M::Int32, 1),
                    OldMachineTerm::literal_word(M::Int32, 1),
                ));
            }
            let observe = |root: &KernelTerm| {
                SharedMachineIntegerTerm::from_shared(
                    format,
                    root.with_machine_observation_type(format),
                )
                .unwrap()
            };
            for (left, old_left) in &operands {
                for (right, old_right) in &operands {
                    let (left, right) = (observe(left), observe(right));
                    let exports = KernelTermExport::machine_export_count();
                    for relation in [
                        Relation::Less,
                        Relation::LessEqual,
                        Relation::Equal,
                        Relation::NotEqual,
                    ] {
                        let expected = representation::comparison(
                            format,
                            relation,
                            old_left.clone(),
                            old_right.clone(),
                        );
                        let view = NativeComparisonView {
                            format,
                            relation,
                            operands: [
                                ComparisonOperand::Observation(left.clone()),
                                ComparisonOperand::Observation(right.clone()),
                            ],
                        };
                        assert_eq!(
                            view.canonical_atom_condition(),
                            expected,
                            "{format:?} {relation:?} {old_left:?} {old_right:?}",
                        );
                    }
                    assert!(!left.has_boxed_operand());
                    assert!(!right.has_boxed_operand());
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                }
            }
        }
    }

    #[test]
    fn stored_machine_spelling_keeps_the_variable_and_typed_literal() {
        use crate::kernel::KernelTermExport;

        let _session = VerificationSession::enter();
        for (format, bound, out_of_range) in [
            (MachineIntegerType::Int8, -1, 128),
            (MachineIntegerType::UInt16, 65_535, -1),
        ] {
            let variable = KernelTerm::variable(
                KernelType::Program(format.program_type()),
                Variable(1_021_806),
            );
            let observation =
                SharedMachineIntegerTerm::from_shared(format, variable.clone()).unwrap();
            let integer = SharedIntegerTerm::from(IntegerTerm::Machine(observation));
            let literal = KernelTerm::integer_literal(bound.into());
            let exports = KernelTermExport::machine_export_count();
            let (condition, truth) = stored_machine_spelling(
                IntegerComparisonOperator::NotEqual,
                [integer.root(), &literal],
            )
            .expect("a variable and an in-range literal");
            assert!(!truth);
            let (carrier, relation, operands) = condition.producer_view().comparison().unwrap();
            assert_eq!((carrier, relation), (format, CompareRelation::Equal));
            assert!(matches!(operands[0], MachineOperandView::Shared(root) if root == &variable));
            assert_eq!(
                operands[1].written_literal_bits(),
                Some((format, (bound as u128) & format.format().mask()))
            );
            let unrepresentable = KernelTerm::integer_literal(out_of_range.into());
            assert!(
                stored_machine_spelling(
                    IntegerComparisonOperator::NotEqual,
                    [integer.root(), &unrepresentable],
                )
                .is_none()
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn stored_machine_spelling_keeps_the_written_orientation() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::UInt8;
        let variable = KernelTerm::variable(
            KernelType::Program(format.program_type()),
            Variable(1_021_807),
        );
        let observation = SharedMachineIntegerTerm::from_shared(format, variable.clone()).unwrap();
        let integer = SharedIntegerTerm::from(IntegerTerm::Machine(observation));
        let literal = KernelTerm::integer_literal(126.into());
        // `to_integer(u) > 126` spells `u > 126`, and `126 < to_integer(u)`
        // spells `126 < u`: each as written.
        for (operator, operands, relation, variable_first) in [
            (
                IntegerComparisonOperator::GreaterThan,
                [integer.root(), &literal],
                CompareRelation::GreaterThan,
                true,
            ),
            (
                IntegerComparisonOperator::GreaterEqual,
                [integer.root(), &literal],
                CompareRelation::GreaterEqual,
                true,
            ),
            (
                IntegerComparisonOperator::LessThan,
                [&literal, integer.root()],
                CompareRelation::LessThan,
                false,
            ),
        ] {
            let (condition, truth) =
                stored_machine_spelling(operator, operands).expect("narrow machine comparison");
            assert!(truth);
            let (carrier, written, words) = condition.producer_view().comparison().unwrap();
            assert_eq!((carrier, written), (format, relation));
            let variable_at = if variable_first { 0 } else { 1 };
            assert!(
                matches!(words[variable_at], MachineOperandView::Shared(root) if root == &variable)
            );
        }
    }

    #[test]
    fn stored_machine_spelling_retains_a_fold_under_arithmetic() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let accumulator = Variable(1_021_801);
        let item = Variable(1_021_802);
        let variable = |id| KernelTerm::variable(KernelType::Program(ProgramType::Int32), id);
        let seed = variable(Variable(1_021_803));
        let body = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Add,
            [variable(accumulator), variable(item)],
        );
        let children = [
            KernelTerm::int32_literal(1),
            KernelTerm::int32_literal(2),
            seed,
            body,
        ];
        let fold = KernelFold::new(KernelFoldIndex::Int32, accumulator, item, children.clone())
            .unwrap()
            .into_term();
        let sum = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Add,
            [fold.clone(), KernelTerm::int32_literal(1)],
        );
        let observation = SharedMachineIntegerTerm::from_shared(format, sum.clone()).unwrap();
        let integer = SharedIntegerTerm::from(IntegerTerm::Machine(observation));
        let bound = KernelTerm::integer_literal(9.into());
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        for (operator, expected_relation, expected_truth, fold_side) in [
            (
                IntegerComparisonOperator::Equal,
                CompareRelation::Equal,
                true,
                0,
            ),
            (
                IntegerComparisonOperator::NotEqual,
                CompareRelation::Equal,
                false,
                0,
            ),
            (
                IntegerComparisonOperator::GreaterThan,
                CompareRelation::GreaterThan,
                true,
                0,
            ),
        ] {
            let (condition, truth) =
                stored_machine_spelling(operator, [integer.root(), &bound]).unwrap();
            let KernelTermNode::BoolCompare {
                format: written_format,
                relation,
                arguments,
            } = condition.root().unwrap().node()
            else {
                panic!("expected a written machine comparison");
            };
            assert_eq!(
                (*written_format, *relation, truth),
                (format, expected_relation, expected_truth)
            );
            assert_eq!(arguments[fold_side], sum);
            assert_eq!(
                MachineOperandView::Shared(&arguments[1 - fold_side]).written_word32(),
                Some(9)
            );
            let KernelTermNode::Fold(retained) = arguments[fold_side].children()[0].node() else {
                panic!("expected the original fold");
            };
            assert_eq!((retained.accumulator, retained.item), (accumulator, item));
            assert_eq!(retained.arguments, children);
        }
        let widened = KernelTerm::machine_cast_shared(
            crate::kernel::MachineCastSpelling::Generic,
            format,
            MachineIntegerType::UInt64,
            fold,
        );
        let unsigned = SharedMachineIntegerTerm::from_shared(MachineIntegerType::UInt64, widened)
            .expect("retained UInt64 fold observation");
        let integer = SharedIntegerTerm::from(IntegerTerm::Machine(unsigned));
        let zero = KernelTerm::integer_literal(0.into());
        assert!(
            stored_machine_spelling(
                IntegerComparisonOperator::LessEqual,
                [&zero, integer.root()]
            )
            .is_none()
        );
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
    }
}

#[cfg(test)]
mod scalar_atom_comparison_tests {
    use super::*;
    use crate::kernel::{KernelTermExport, KernelType, Variable, VerificationSession};

    /// A typed variable and literal build the comparison their written words
    /// build, at every 32- and 64-bit format, without exporting a word.
    #[test]
    fn typed_scalar_operands_build_the_written_comparison() {
        use CompareRelation as R;
        let _session = VerificationSession::enter();
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let variable = Variable(1_032_001);
            let typed_variable =
                KernelTerm::variable(KernelType::Program(format.program_type()), variable);
            let typed_literal = KernelTerm::written_machine_literal(format, 3);
            let written_variable = OldMachineTerm::var(variable);
            let written_literal = typed_literal.retained_machine_leaf().expect("literal word");
            for relation in [R::LessThan, R::LessEqual, R::Equal] {
                let typed = [&typed_variable, &typed_literal].map(MachineOperandView::Shared);
                let written = [&written_variable, &written_literal].map(MachineOperandView::Old);
                let mixed = [
                    MachineOperandView::Shared(&typed_variable),
                    MachineOperandView::Old(&written_literal),
                ];
                let exports = KernelTermExport::machine_export_count();
                let native = condition_for_operand_views(format, relation, typed);
                let logical = stored_logical_comparison(format, relation, typed, false);
                assert_eq!(
                    KernelTermExport::machine_export_count(),
                    exports,
                    "{format:?} {relation:?}"
                );
                assert_eq!(
                    native,
                    condition_for_operand_views(format, relation, written),
                    "{format:?} {relation:?}"
                );
                assert_eq!(
                    native,
                    condition_for_operand_views(format, relation, mixed),
                    "{format:?} {relation:?}"
                );
                // A written compound beside a typed literal keeps its
                // written comparison.
                let compound = OldMachineTerm::written_binary(
                    format,
                    crate::kernel::MachineBinaryOp::Add,
                    written_variable.clone(),
                    written_literal.clone(),
                );
                let beside = [
                    MachineOperandView::Old(&compound),
                    MachineOperandView::Shared(&typed_literal),
                ];
                let written_beside = [&compound, &written_literal].map(MachineOperandView::Old);
                assert_eq!(
                    condition_for_operand_views(format, relation, beside),
                    condition_for_operand_views(format, relation, written_beside),
                    "{format:?} {relation:?}"
                );
                assert_eq!(
                    stored_logical_comparison(format, relation, beside, false),
                    stored_logical_comparison(format, relation, written_beside, false),
                    "{format:?} {relation:?}"
                );
                assert_eq!(
                    logical,
                    stored_logical_comparison(format, relation, written, false),
                    "{format:?} {relation:?}"
                );
            }
        }
    }
}

#[cfg(test)]
mod canonical_condition_tests {
    use super::*;
    use crate::kernel::{
        KernelTermExport, KernelTermImport, MachineBinaryOp, Variable, VerificationSession,
    };

    /// A native comparison of a typed operation builds the condition its
    /// written word builds, from the roots, without exporting the word.
    #[test]
    fn a_typed_operation_builds_its_written_native_comparison() {
        let _session = VerificationSession::enter();
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let one = KernelTerm::written_machine_literal(format, 1)
                .retained_machine_leaf()
                .expect("literal word");
            let sum = OldMachineTerm::written_binary(
                format,
                MachineBinaryOp::Add,
                OldMachineTerm::var(Variable(1_033_001)),
                one,
            );
            let root = KernelTermImport::for_exact_field_inputs().machine(format, &sum);
            let observation =
                SharedMachineIntegerTerm::arithmetic_observation(format, root).expect("typed sum");
            for relation in [
                Relation::Less,
                Relation::LessEqual,
                Relation::Equal,
                Relation::NotEqual,
            ] {
                let seven = || {
                    ComparisonOperand::literal_at(format, &num_bigint::BigInt::from(7))
                        .expect("literal")
                };
                let typed = NativeComparisonView {
                    format,
                    relation,
                    operands: [ComparisonOperand::Observation(observation.clone()), seven()],
                };
                let written = NativeComparisonView {
                    format,
                    relation,
                    operands: [ComparisonOperand::Owned(sum.clone()), seven()],
                };
                let exports = KernelTermExport::machine_export_count();
                let condition = typed.canonical_condition();
                assert_eq!(
                    KernelTermExport::machine_export_count(),
                    exports,
                    "{format:?} {relation:?}"
                );
                assert_eq!(
                    condition,
                    written.canonical_condition(),
                    "{format:?} {relation:?}"
                );
            }
        }
    }
}

#[cfg(test)]
mod address_word_identity_tests {
    use super::*;
    use crate::kernel::{
        Address, AddressObjectClass, KernelTermImport, MachineBinaryOp, Variable,
        VerificationSession,
    };

    /// An address word imported from its Old form and the same word retained
    /// as a written operand are one node, so `addr(w) + 1 == addr(w) + 1`
    /// built from the two producers stays retained, as lowering retains
    /// identical operands, instead of folding because the roots differ.
    #[test]
    fn both_producers_of_an_address_word_build_one_node() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let word = OldMachineTerm::IntegerAddress(
            Box::new(Address::symbolic(Variable(1_031_002))),
            AddressObjectClass::NONE,
        );
        let imported = KernelTermImport::for_exact_field_inputs().machine(format, &word);
        let written = KernelTerm::written_machine_operand(format, &word);
        assert_eq!(imported, written);
        let one = KernelTerm::written_machine_operand(format, &OldMachineTerm::uint64_constant(1));
        let [left, right] = [imported, written].map(|address| {
            KernelTerm::machine_binary_shared_as(
                format,
                format,
                MachineBinaryOp::Add,
                [address, one.clone()],
            )
        });
        assert_eq!(left, right);
        assert_eq!(
            logical_comparison_decision(
                format,
                CompareRelation::Equal,
                [&left, &right].map(MachineOperandView::Shared),
            ),
            None
        );
    }
}

#[cfg(test)]
mod promotion_atom_tests {
    use super::*;
    use crate::kernel::{
        KernelType, MachineCastSpelling, MachineIntegerType as Ty, Variable, VerificationSession,
    };

    /// A promoted variable kept as its typed cast root builds the native
    /// comparison its written cast word builds, so lowering need not
    /// construct the written word.
    #[test]
    fn a_typed_promotion_compares_as_its_written_word() {
        let _session = VerificationSession::enter();
        for (index, (source, destination)) in [
            (Ty::Int32, Ty::UInt32),
            (Ty::UInt32, Ty::Int32),
            (Ty::Int8, Ty::Int32),
            (Ty::UInt16, Ty::UInt32),
        ]
        .into_iter()
        .enumerate()
        {
            let variable = Variable(1_032_000 + index as u64);
            let root = KernelTerm::machine_cast_shared(
                MachineCastSpelling::Generic,
                source,
                destination,
                KernelTerm::variable(KernelType::Program(source.program_type()), variable),
            );
            assert!(is_promotion_atom(&root));
            let word = OldMachineTerm::machine_integer_cast(
                source,
                destination,
                OldMachineTerm::var(variable),
            );
            let bound = OldMachineTerm::constant(7);
            for relation in [
                CompareRelation::LessThan,
                CompareRelation::GreaterThan,
                CompareRelation::Equal,
            ] {
                assert_eq!(
                    condition_for_operand_views(
                        destination,
                        relation,
                        [
                            MachineOperandView::Shared(&root),
                            MachineOperandView::Old(&bound)
                        ],
                    ),
                    condition_for_operand_views(
                        destination,
                        relation,
                        [
                            MachineOperandView::Old(&word),
                            MachineOperandView::Old(&bound)
                        ],
                    ),
                    "{source:?} to {destination:?} {relation:?}"
                );
            }
        }
    }
}
