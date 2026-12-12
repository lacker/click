//! Goal-local computation for a simple proof leaf.
//!
//! The `computes_leaf` entry point uses only the goal, including exact
//! stored scalar and union cell values. Legacy normalization shares arithmetic
//! below but supplies its own atom key.
use crate::kernel::execution_value::storage_keys::ScalarStorageKey;
use crate::kernel::machine_integer::bounds::positive_literal_remainder_divisor;
use crate::kernel::machine_integer::comparison::written_integer_comparison;
use crate::kernel::*;
use crate::kernel::{constant_i64, constant_u32, constant_u64};

/// Whether this leaf is true by direct computation alone. A negated
/// connective can be checked here as a leaf of the caller's structural walk.
/// Implications and quantifiers still require their ordinary proof steps.
pub(crate) fn computes_leaf(goal: &Proposition) -> bool {
    let negated = matches!(goal, Proposition::Not(_));
    let mut goal = goal;
    let mut expected = true;
    while let Proposition::Not(body) = goal {
        crate::instrumentation::record_deterministic_work(1);
        expected = !expected;
        goal = body;
    }
    if negated && matches!(goal, Proposition::And(..) | Proposition::Or(..)) {
        return computes_connective(goal, expected);
    }
    computes_atom(goal, expected)
}

/// Check the requested polarity of the explicit connective tree. Each
/// connective either needs both sides or can stop at the first decisive
/// side. An atom with unknown truth supplies neither polarity.
fn computes_connective(root: &Proposition, expected: bool) -> bool {
    enum Task<'a> {
        Visit(&'a Proposition, bool),
        VisitRightIf(&'a Proposition, bool, bool),
    }
    let mut tasks = vec![Task::Visit(root, expected)];
    let mut proved = false;
    while let Some(task) = tasks.pop() {
        crate::instrumentation::record_deterministic_work(1);
        match task {
            Task::Visit(Proposition::Not(body), expected) => {
                tasks.push(Task::Visit(body, !expected));
            }
            Task::Visit(
                side @ (Proposition::And(left, right) | Proposition::Or(left, right)),
                expected,
            ) => {
                let needs_both = matches!(side, Proposition::And(..)) == expected;
                tasks.push(Task::VisitRightIf(right, expected, needs_both));
                tasks.push(Task::Visit(left, expected));
            }
            Task::Visit(atom, expected) => proved = computes_atom(atom, expected),
            Task::VisitRightIf(right, expected, needs_both) => {
                if proved == needs_both {
                    tasks.push(Task::Visit(right, expected));
                }
            }
        }
    }
    proved
}

fn computes_atom(goal: &Proposition, expected: bool) -> bool {
    crate::instrumentation::record_deterministic_work(1);
    if let Some(holds) = crate::kernel::spec::checks_retained_sequence_comparison(
        goal,
        expected,
        |condition, value| {
            condition
                .producer_view()
                .constant()
                .or_else(|| condition_value(condition))
                == Some(value)
        },
    ) {
        return holds;
    }
    let value = match goal {
        Proposition::ConditionIs(condition, truth)
            if condition.producer_view().is_bool_value_form() =>
        {
            condition
                .producer_view()
                .equality()
                .and_then(|[left, right]| left.syntax_equal(right).then_some(*truth))
        }
        Proposition::ConditionIs(condition, truth) => condition
            .producer_view()
            .constant()
            .or_else(|| condition.operand_view().closed_float_predicate_value())
            .or_else(|| {
                condition_value(condition)
                    .or_else(|| super::machine_ranges::comparison_value(condition.producer_view()))
            })
            .map(|value| value == *truth),
        Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) => {
            let left_root = left.root().map(select_closed_algebraic_root);
            let right_root = right.root().map(select_closed_algebraic_root);
            if let (Some(left), Some(right)) = (left_root, right_root)
                && left == right
            {
                Some(true)
            } else {
                let left = left_root
                    .and_then(KernelTerm::algebraic_native_term)
                    .unwrap_or_else(|| left.old_form());
                let right = right_root
                    .and_then(KernelTerm::algebraic_native_term)
                    .unwrap_or_else(|| right.old_form());
                algebraic_equality(left, right)
            }
        }
        Proposition::Equal(Term::Integer(left), Term::Integer(right)) => {
            let operands = [&left.clone().into_shared(), &right.clone().into_shared()];
            if unchanged_integer_folds_equal(operands[0], operands[1]) {
                Some(true)
            } else {
                integer_affine_comparison(IntegerComparisonOperator::Equal, operands).or_else(
                    || integer_linear_comparison(IntegerComparisonOperator::Equal, operands),
                )
            }
        }
        // Empty spans have no accesses to check. Other concrete spans
        // use one bounds lookup in the exact memory of the goal.
        Proposition::MemoryLoadable {
            memory,
            base,
            bytes,
            wide,
            ..
        } => {
            let size = if *wide {
                bytes
                    .old_form()
                    .uint64_as_const()
                    .and_then(|size| u32::try_from(size).ok())
            } else {
                bytes.as_const()
            };
            size.is_some_and(|size| size == 0 || memory.access_in_bounds(base, size))
                .then_some(true)
        }
        Proposition::MemoryReadDefined {
            memory,
            pointer,
            value_type,
            ..
        } => memory
            .indexed_read_is_defined(pointer, *value_type)
            .then_some(true),
        Proposition::ResourceContains { parent, child }
            if let (Resource::Memory(parent), Resource::Memory(child)) =
                (parent.as_ref(), child.as_ref())
                && !parent.has_holes()
                && !child.has_holes()
                && let Some((parent_base, parent_start, parent_end)) =
                    crate::kernel::primitives::constant_memory_coordinates(parent)
                && let Some((child_base, child_start, child_end)) =
                    crate::kernel::primitives::constant_memory_coordinates(child) =>
        {
            // Compare complete physical intervals on the same written base,
            // even when their element widths differ.
            (parent_base == child_base
                && parent_start <= parent_end
                && child_start <= child_end
                && parent_start <= child_start
                && child_end <= parent_end)
                .then_some(true)
        }
        Proposition::ResourceSeparate { left, right }
            if let (Resource::Memory(left), Resource::Memory(right)) =
                (left.as_ref(), right.as_ref()) =>
        {
            (declared_object_ranges_separate(left, right)
                || crate::kernel::primitives::constant_memory_overlap(left, right) == Some(false))
            .then_some(true)
        }
        Proposition::Equal(left, right)
            if matches!(
                left,
                Term::Condition(_)
                    | Term::Bitvector32(_)
                    | Term::PointerOffset(_)
                    | Term::ProgramValue(_)
                    | Term::Sequence(_)
            ) && left == right =>
        {
            Some(true)
        }
        _ => None,
    };
    value == Some(expected)
        || (expected && super::super::arithmetic_special::intrinsic_pointer_alignment(goal))
}

/// A machine fold whose body is its own accumulator retains the initial
/// value for every range. Neither the endpoints nor any facts are inspected.
fn unchanged_fold_initial(operand: MachineOperandView<'_>) -> Option<MachineOperandView<'_>> {
    let (accumulator, _, [_, _, initial, body]) = operand.fold()?;
    (body.variable() == Some(&accumulator)).then_some(initial)
}

/// The observation of an int32 machine fold that leaves its initial value
/// unchanged, read from the term's root without its native reading.
fn unchanged_fold_observation(value: &SharedIntegerTerm) -> Option<SharedIntegerTerm> {
    let value = value.root().exact_shared_integer_observation()?;
    if value.ty() != MachineIntegerType::Int32 {
        return None;
    }
    unchanged_fold_initial(value.operand_view())?
        .observe(value.ty())
        .map(SharedIntegerTerm::from)
}

fn unchanged_integer_folds_equal(left: &SharedIntegerTerm, right: &SharedIntegerTerm) -> bool {
    let a = unchanged_fold_observation(left);
    let b = unchanged_fold_observation(right);
    // TODO(M5): same_node stands in for native node equality; use identity once an observation has one Integer root.
    (a.is_some() || b.is_some())
        && a.as_ref()
            .unwrap_or(left)
            .same_node(b.as_ref().unwrap_or(right))
}

/// An observed machine fold retains the identities of its free variables.
/// Its accumulator and item can be renamed within the fold body.
fn observed_machine_folds_alpha_equal(left: &SharedIntegerTerm, right: &SharedIntegerTerm) -> bool {
    let (Some(a), Some(b)) = (
        left.root().exact_shared_integer_observation(),
        right.root().exact_shared_integer_observation(),
    ) else {
        return false;
    };
    a.operand_view().fold().is_some()
        && b.operand_view().fold().is_some()
        && super::super::fact_keys::integer_terms_alpha_equivalent(left, right) == Some(true)
}

fn unchanged_machine_folds_equal(left: &OldMachineTerm, right: &OldMachineTerm) -> bool {
    let left = MachineOperandView::Old(left);
    let right = MachineOperandView::Old(right);
    let a = unchanged_fold_initial(left);
    let b = unchanged_fold_initial(right);
    if a.is_none() && b.is_none() {
        return false;
    }
    a.unwrap_or(left)
        .observe(MachineIntegerType::Int32)
        .zip(b.unwrap_or(right).observe(MachineIntegerType::Int32))
        .is_some_and(|(left, right)| left == right)
}

/// These exact block kinds use the structural separation rule without
/// asking about pointer loads or resolving aliases. Range formation has
/// its own checked obligations before the separation goal is opened.
fn declared_object_ranges_separate(left: &MemoryRange, right: &MemoryRange) -> bool {
    use AddressBase::{AutomaticLocal, ExternalArgument, ExternalObject};
    let left = left.base();
    let right = right.base();
    (matches!(
        (&left.base, &right.base),
        (
            AutomaticLocal { .. },
            AutomaticLocal { .. } | ExternalArgument | ExternalObject(_),
        ) | (ExternalArgument | ExternalObject(_), AutomaticLocal { .. })
    ) || left.base.is_static_storage_block() && right.base.is_static_storage_block())
        && left.blocks_proven_distinct(right)
}

/// Constant operands and reflexivity only: a bounded structural check, with
/// no facts, affine normalization, memory walk, or equality-graph query.
/// Unit propagation uses this intrinsic truth beside exact admitted literals.
pub(crate) fn trivial_condition_value(field: &StoredConditionTerm) -> Option<bool> {
    let condition = field.producer_view();
    if let Some((operator, [left, right])) = written_integer_comparison(condition) {
        return if left == right {
            Some(operator.accepts_order(std::cmp::Ordering::Equal))
        } else {
            literal_integer_order(operator, &left, &right)
        };
    }
    let (format, relation, operands) = condition.comparison()?;
    if let [MachineOperandView::Shared(a), MachineOperandView::Shared(b)] = operands
        && a == b
    {
        return Some(relation.holds(0, 0));
    }
    let choice_or_conversion = |operand: MachineOperandView<'_>| {
        operand.cast().is_some()
            || operand.integer_conversion_destination().is_some()
            || operand.boolean_conversion().is_some()
            || operand.conditional_view().is_some()
    };
    if operands
        .iter()
        .any(|operand| matches!(operand, MachineOperandView::Shared(_)))
        && operands.into_iter().all(choice_or_conversion)
    {
        // These written forms can only decide this intrinsic query by
        // reflexivity. The existing written syntax comparison preserves
        // the guard, arms, cast spelling, and selected read descriptors.
        let [left, right] = operands;
        return machine_operand_syntax_cmp(left, right)
            .is_eq()
            .then_some(relation.holds(0, 0));
    }
    let [left, right] = operands;
    if left.same_predicate_operand(right) {
        return Some(relation.holds(0, 0));
    }
    literal_machine_comparison(format, relation, operands)
}

fn literal_machine_comparison(
    format: MachineIntegerType,
    relation: CompareRelation,
    [left, right]: [MachineOperandView<'_>; 2],
) -> Option<bool> {
    let (left, right) = (left.written_literal()?, right.written_literal()?);
    let (a, x) = left.written_bits();
    let (b, y) = right.written_bits();
    if (a, x) == (b, y) {
        return Some(relation.holds(0, 0));
    }
    if relation == CompareRelation::Equal
        && a.format().width() == format.format().width()
        && b.format().width() == format.format().width()
    {
        return Some(x == y);
    }
    left.compare_at(format, relation, &right)
}

fn literal_integer_order(
    operator: IntegerComparisonOperator,
    left: &SharedIntegerTerm,
    right: &SharedIntegerTerm,
) -> Option<bool> {
    let (Some(a), Some(b)) = (left.as_constant(), right.as_constant()) else {
        return None;
    };
    if left == right {
        return Some(operator.accepts_order(std::cmp::Ordering::Equal));
    }
    crate::instrumentation::record_deterministic_work(a.bits() as usize + b.bits() as usize + 1);
    Some(operator.accepts_order(a.cmp(b)))
}

/// Guards whose truth is determined by their literal operands.
pub(in crate::kernel) fn literal_value_if_guard(guard: BooleanOperandView<'_>) -> Option<bool> {
    if let Some(value) = guard.constant() {
        return Some(value);
    }
    if let BooleanOperandView::Shared(root) = guard
        && !is_literal_value_if_guard_root(root)
    {
        return None;
    }
    if let Some((operator, [left, right])) = written_integer_comparison(guard) {
        return literal_integer_order(operator, &left, &right);
    }
    let (format, relation, [left, right]) = guard.comparison()?;
    literal_machine_comparison(format, relation, [left, right])
}

pub(in crate::kernel) fn is_literal_value_if_guard_root(guard: &KernelTerm) -> bool {
    match guard.node() {
        KernelTermNode::BoolLiteral(_) => true,
        KernelTermNode::BoolCompare { arguments, .. } => arguments
            .iter()
            .all(|operand| matches!(operand.node(), KernelTermNode::MachineLiteral(_))),
        KernelTermNode::IntegerCompare { arguments, .. } => arguments
            .iter()
            .all(|operand| matches!(operand.node(), KernelTermNode::IntegerLiteral(_))),
        _ => false,
    }
}

/// A by-value copy can hold the source member as its exact typed view.
/// Read that immutable entry without resolving aliases or earlier writes.
fn stored_int32_union_member(read: &OldMachineTerm) -> Option<OldMachineTerm> {
    let OldMachineTerm::MemoryLoad(point, pointer, LoadKind::Int32) = read else {
        return None;
    };
    crate::instrumentation::record_deterministic_work(1);
    let seen_memory = point.seen_memory();
    let ProgramValue::Int32(value) = seen_memory
        .memory()
        .indexed_union_value(pointer, ProgramType::Int32)?
    else {
        return None;
    };
    value.export_written_word()
}

/// A native comparison can read a literal already stored at its exact
/// typed cell. Run slots, aliases, and earlier memory states stay opaque.
fn stored_int32_literal(term: &OldMachineTerm) -> Option<MachineIntegerConstant> {
    let OldMachineTerm::MemoryLoad(point, pointer, LoadKind::Int32) = term else {
        return None;
    };
    crate::instrumentation::record_deterministic_work(1);
    let seen_memory = point.seen_memory();
    seen_memory
        .memory()
        .indexed_integer_constant(pointer, MachineIntegerType::Int32, false)
}

/// An unsigned byte promotion preserves the value of the exact selected
/// cell. The value can be compared as a byte or promoted to C's int.
fn stored_uint8_literal(
    format: MachineIntegerType,
    operand: MachineOperandView<'_>,
) -> Option<MachineIntegerConstant> {
    let byte = match format {
        MachineIntegerType::UInt8 => operand,
        MachineIntegerType::Int32 => {
            let (
                MachineCastSpelling::Generic,
                MachineIntegerType::UInt8,
                MachineIntegerType::Int32,
                byte,
            ) = operand.cast()?
            else {
                return None;
            };
            byte
        }
        _ => return None,
    };
    let (point, pointer, LoadKind::UInt8) = byte.read_point()? else {
        return None;
    };
    crate::instrumentation::record_deterministic_work(1);
    let seen_memory = point.seen_memory();
    let value =
        seen_memory
            .memory()
            .indexed_integer_constant(pointer, MachineIntegerType::UInt8, true)?;
    MachineIntegerConstant::from_unsigned(format.format(), value.bits())
}

/// Retained native comparisons may read the operands as exact Integers.
fn stored_uint8_observation(term: &SharedIntegerTerm) -> Option<num_bigint::BigInt> {
    let Some(value) = term.root().exact_shared_integer_observation() else {
        return None;
    };
    stored_uint8_literal(value.ty(), value.operand_view()).map(|byte| byte.to_integer())
}

fn literal_word_bits(operand: MachineOperandView<'_>, width: u32) -> Option<u128> {
    let (format, bits) = operand.written_literal()?.written_bits();
    (format.format().bits() == width).then_some(bits)
}

/// A same-width OR preserves every set bit of either operand. Only the root
/// and its immediate operands matter; the other operand can remain opaque.
fn bitwise_or_has_set_bit(value: MachineOperandView<'_>, width: u32) -> bool {
    let Some((format, MachineBinaryOp::BitwiseOr, operands)) = value.binary() else {
        return false;
    };
    format.format().bits() == width
        && operands
            .into_iter()
            .any(|operand| literal_word_bits(operand, width).is_some_and(|bits| bits != 0))
}

fn observed_bitwise_or_has_set_bit(value: &SharedIntegerTerm) -> bool {
    let Some(value) = value.root().exact_shared_integer_observation() else {
        return false;
    };
    bitwise_or_has_set_bit(value.operand_view(), value.ty().format().bits())
}

/// A literal peer can be compared directly with the selected literal arm or
/// with the byte at the exact read point of a written promotion.
fn retained_int32_literal_comparison(
    relation: CompareRelation,
    operands: [MachineOperandView<'_>; 2],
) -> Option<bool> {
    let literal = |operand: MachineOperandView<'_>| {
        operand
            .written_literal()?
            .constant_at(MachineIntegerType::Int32)
    };
    let read = |operand: MachineOperandView<'_>| {
        let MachineOperandView::Shared(root) = operand else {
            return None;
        };
        match root.node() {
            KernelTermNode::MachineIf { .. } if relation == CompareRelation::Equal => {
                let (guard, arms) = operand.conditional_view()?;
                if crate::instrumentation::deadline_exceeded_with_work(1) {
                    return None;
                }
                literal(arms[usize::from(!int32_conditional_guard(guard)?)])
            }
            KernelTermNode::MachineCast { .. } => {
                stored_uint8_literal(MachineIntegerType::Int32, operand)
            }
            _ => None,
        }
    };
    let [left, right] = operands;
    let (left, right) = match [left, right].map(literal) {
        [Some(left), None] => (left, read(right)?),
        [None, Some(right)] => (read(left)?, right),
        _ => return None,
    };
    Some(relation.holds(left.to_integer(), right.to_integer()))
}

/// Wide equality has a written word reader in addition to its literal rule.
/// Admit only root-local shapes whose constant reading agrees with that reader.
fn retained_integer_conversion_comparison(
    format: MachineIntegerType,
    relation: CompareRelation,
    operands: [MachineOperandView<'_>; 2],
) -> Option<bool> {
    let wide_equality = format == MachineIntegerType::Int64 && relation == CompareRelation::Equal;
    if !operands
        .iter()
        .any(|operand| operand.integer_conversion_destination().is_some())
        || !operands.iter().all(|operand| {
            operand.written_literal().is_some()
                || operand.integer_conversion_destination().is_some()
                || (wide_equality && written_wide_peer(*operand))
        })
    {
        return None;
    }
    crate::kernel::machine_integer::comparison::literal_machine_comparison_value(
        format, relation, operands,
    )
}

fn written_wide_peer(operand: MachineOperandView<'_>) -> bool {
    if let Some((encoding, _, _, child)) = operand.cast() {
        return encoding
            .legacy_formats()
            .is_some_and(|(_, destination)| destination.format().bits() == 64)
            && child.written_literal().is_some();
    }
    if let Some((guard, arms)) = operand.conditional_view() {
        return guard
            .constant()
            .is_some_and(|truth| arms[usize::from(!truth)].written_literal().is_some());
    }
    false
}

fn condition_value(condition: &StoredConditionTerm) -> Option<bool> {
    use IntegerComparisonOperator as Op;
    if let Some((operator, operands)) = written_integer_comparison(condition.operand_view()) {
        let [left, right] = &operands;
        if matches!(operator, Op::Equal | Op::NotEqual)
            && ((left.as_constant().is_some_and(num_traits::Zero::is_zero)
                && observed_bitwise_or_has_set_bit(right))
                || (right.as_constant().is_some_and(num_traits::Zero::is_zero)
                    && observed_bitwise_or_has_set_bit(left)))
        {
            return Some(operator == Op::NotEqual);
        }
        if left == right {
            return Some(operator.accepts_order(std::cmp::Ordering::Equal));
        }
        if matches!(operator, Op::Equal | Op::NotEqual)
            && (unchanged_integer_folds_equal(left, right)
                || observed_machine_folds_alpha_equal(left, right)
                || conditional_matches_alpha_equal(left, right))
        {
            return Some(operator == Op::Equal);
        }
        if matches!(operator, Op::Equal | Op::NotEqual)
            && let Some(equal) = conditional_int32_equality(left, right)
        {
            return Some(equal == (operator == Op::Equal));
        }
        let left_byte = stored_uint8_observation(left);
        let right_byte = stored_uint8_observation(right);
        if (left_byte.is_some() || right_byte.is_some())
            && let (Some(a), Some(b)) = (
                left_byte.as_ref().or_else(|| left.as_constant()),
                right_byte.as_ref().or_else(|| right.as_constant()),
            )
        {
            return Some(operator.accepts_order(a.cmp(b)));
        }
        return super::super::integer_arithmetic::literal_integer_comparison_value(
            condition.operand_view(),
        )
        .or_else(|| integer_affine_comparison(operator, [left, right]))
        .or_else(|| integer_linear_comparison(operator, [left, right]))
        .or_else(|| integer_operation_bound_comparison(operator, [left, right]));
    }
    let view = condition.operand_view();
    if let Some([left, right]) = view.written_algebraic_equality() {
        return algebraic_equality(left, right);
    }
    if view.float_predicate().is_some() {
        // This rule has no float reflexivity case: a NaN is unequal to itself.
        return None;
    }
    if let Some(answer) = known_int32_match_comparison_value(condition.producer_view()) {
        return Some(answer);
    }
    if let Some((format, relation, operands)) = view.comparison() {
        if format == MachineIntegerType::Int32
            && let Some(value) =
                retained_int32_literal_comparison(relation, operands).or_else(|| {
                    (relation == CompareRelation::Equal)
                        .then(|| retained_int32_choice_equality(operands))
                        .flatten()
                })
        {
            return Some(value);
        }
        if let Some(value) = retained_integer_conversion_comparison(format, relation, operands) {
            return Some(value);
        }
        if let Some(value) =
            machine_affine_equality(format, relation, operands, retained_affine_atom_key)
        {
            return Some(value);
        }
    }
    if let Some((format, relation, [left, right])) = condition.written_comparison_operands() {
        let a = MachineOperandView::Old(left);
        let b = MachineOperandView::Old(right);
        let width = format.format().bits();
        if relation == CompareRelation::Equal
            && ((literal_word_bits(a, width) == Some(0) && bitwise_or_has_set_bit(b, width))
                || (literal_word_bits(b, width) == Some(0) && bitwise_or_has_set_bit(a, width)))
        {
            return Some(false);
        }
        if format == MachineIntegerType::Int32
            && relation == CompareRelation::Equal
            && (unchanged_machine_folds_equal(left, right)
                || stored_int32_union_member(left).as_ref() == Some(right)
                || stored_int32_union_member(right).as_ref() == Some(left))
        {
            return Some(true);
        }
        if format == MachineIntegerType::Int32
            && relation == CompareRelation::Equal
            && (a.conditional_view().is_some() || b.conditional_view().is_some())
            && let (Some(a), Some(b)) = (a.observe(format), b.observe(format))
            && let Some(equal) =
                conditional_int32_equality(&SharedIntegerTerm::from(a), &SharedIntegerTerm::from(b))
        {
            return Some(equal);
        }
        if left == right {
            return Some(matches!(
                relation,
                CompareRelation::Equal | CompareRelation::LessEqual | CompareRelation::GreaterEqual
            ));
        }
        if [a, b]
            .iter()
            .any(|operand| operand.integer_conversion_destination().is_some())
            && let Some(value) =
                crate::kernel::machine_integer::comparison::literal_machine_comparison_value(
                    format,
                    relation,
                    [a, b],
                )
        {
            return Some(value);
        }
        let literals = (
            format.constant_from_term(left),
            format.constant_from_term(right),
        );
        let literals = if format == MachineIntegerType::Int32 {
            match literals {
                (Some(value), None) => (Some(value), stored_int32_literal(right)),
                (None, Some(value)) => (stored_int32_literal(left), Some(value)),
                both => both,
            }
        } else {
            literals
        };
        let (left_literal, right_literal) = literals;
        if let (Some(left), Some(right)) = (
            left_literal.or_else(|| stored_uint8_literal(format, a)),
            right_literal.or_else(|| stored_uint8_literal(format, b)),
        ) {
            let (left, right) = (left.to_integer(), right.to_integer());
            return Some(relation.holds(left, right));
        }
        let strict_upper_bound = match relation {
            CompareRelation::LessThan => Some((left, right)),
            CompareRelation::GreaterThan => Some((right, left)),
            _ => None,
        };
        if let Some((value, bound)) = strict_upper_bound
            && let Some(divisor) =
                positive_literal_remainder_divisor(format, MachineOperandView::Old(value))
            && format
                .constant_from_term(bound)
                .is_some_and(|bound| bound.to_integer() == divisor)
        {
            return Some(true);
        }
        if matches!(
            relation,
            CompareRelation::LessEqual | CompareRelation::GreaterEqual
        ) {
            // Native comparisons retain their format rather than changing
            // lowering to an Integer condition. Its exact extrema are local.
            let (min, max) = format.format().bounds();
            let a = format.constant_from_term(left).map(|n| n.to_integer());
            let b = format.constant_from_term(right).map(|n| n.to_integer());
            if matches!(relation, CompareRelation::LessEqual)
                && (a.as_ref() == Some(&min) || b.as_ref() == Some(&max))
                || matches!(relation, CompareRelation::GreaterEqual)
                    && (a.as_ref() == Some(&max) || b.as_ref() == Some(&min))
            {
                return Some(true);
            }
            // A promoted narrow operand retains its smaller intrinsic range.
            for reading in
                crate::kernel::machine_integer::comparison::integer_readings_with_promotions(
                    &Proposition::condition_is(condition.clone(), true),
                )
            {
                if let Proposition::ConditionIs(reading, true) = reading
                    && let Some((op, operands)) = written_integer_comparison(reading.operand_view())
                    && integer_operation_bound_comparison(op, operands.each_ref()) == Some(true)
                {
                    return Some(true);
                }
            }
        }
        // Raw goal atoms retain their exact typed state identities.
        // In particular, this key must never canonicalize a memory read.
        return machine_affine_equality(format, relation, [a, b], |operand| {
            Some(ScalarStorageKey::native(
                &operand.written_predicate_operand(),
            ))
        });
    }
    condition.reflexive_value()
}

pub(in crate::kernel) fn reduce_known_int32_match_comparison(
    relation: CompareRelation,
    operands: [MachineOperandView<'_>; 2],
) -> Option<StoredConditionTerm> {
    use crate::kernel::proof::term_rewrite::TermRewrite;
    let reduced = operands.map(TermRewrite::reduce_known_int32_match);
    if reduced.iter().all(Option::is_none) {
        return None;
    }
    let operands = std::array::from_fn(|i| {
        reduced[i]
            .as_ref()
            .map_or(operands[i], MachineOperandView::Shared)
    });
    Some(
        StoredConditionTerm::written_machine_comparison_with_raw_reads(
            MachineIntegerType::Int32,
            relation,
            operands,
        ),
    )
}

pub(super) fn known_int32_match_comparison_value(
    condition: BooleanOperandView<'_>,
) -> Option<bool> {
    let (MachineIntegerType::Int32, relation, operands) = condition.comparison()? else {
        return None;
    };
    let reduced = reduce_known_int32_match_comparison(relation, operands)?;
    let (_, _, [left, right]) = reduced.producer_view().comparison()?;
    let ordering = if machine_operand_syntax_cmp(left, right).is_eq() {
        std::cmp::Ordering::Equal
    } else {
        (left.word32_constant()? as i32).cmp(&(right.word32_constant()? as i32))
    };
    Some(match relation {
        CompareRelation::Equal => ordering.is_eq(),
        CompareRelation::LessThan => ordering.is_lt(),
        CompareRelation::LessEqual => !ordering.is_gt(),
        CompareRelation::GreaterThan => ordering.is_gt(),
        CompareRelation::GreaterEqual => !ordering.is_lt(),
    })
}

/// Evaluate only a chain of selected machine arms. Constructor rewriting
/// already substitutes the fields, so each guard is checked in its written
/// form without resolving reads, variable aliases, or calls.
fn conditional_int32_observation(value: &SharedIntegerTerm) -> Option<SharedIntegerTerm> {
    let value = value.root().exact_shared_integer_observation()?;
    if value.ty() != MachineIntegerType::Int32 {
        return None;
    }
    selected_int32_arm(value.operand_view())?
        .observe(MachineIntegerType::Int32)
        .map(SharedIntegerTerm::from)
}

fn selected_int32_arm(mut operand: MachineOperandView<'_>) -> Option<MachineOperandView<'_>> {
    let (mut guard, mut arms) = operand.conditional_view()?;
    loop {
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return None;
        }
        operand = arms[usize::from(!int32_conditional_guard(guard)?)];
        let Some(next) = operand.conditional_view() else {
            return Some(operand);
        };
        (guard, arms) = next;
    }
}

fn retained_int32_choice_equality(operands: [MachineOperandView<'_>; 2]) -> Option<bool> {
    if !operands.iter().any(|operand| {
        matches!(operand, MachineOperandView::Shared(root)
            if matches!(root.node(), KernelTermNode::MachineIf { .. }))
    }) {
        return None;
    }
    let read = |operand: MachineOperandView<'_>| {
        let selected = if operand.conditional_view().is_some() {
            selected_int32_arm(operand)?
        } else {
            operand
        };
        selected.observe(MachineIntegerType::Int32)
    };
    let [left, right] = operands.map(read);
    int32_observations_equal(&left?, &right?)
}

fn int32_conditional_guard(guard: BooleanOperandView<'_>) -> Option<bool> {
    if let Some(value) = guard.constant() {
        return Some(value);
    }
    let (MachineIntegerType::Int32, CompareRelation::Equal, [left, right]) = guard.comparison()?
    else {
        return None;
    };
    match (left, right) {
        (MachineOperandView::Shared(a), MachineOperandView::Shared(b)) if a == b => Some(true),
        (MachineOperandView::Old(a), MachineOperandView::Old(b)) if std::ptr::eq(a, b) => {
            Some(true)
        }
        _ if left
            .variable()
            .is_some_and(|var| right.variable() == Some(var)) =>
        {
            Some(true)
        }
        _ => Some(left.written_word32()? == right.written_word32()?),
    }
}

/// Compare explicit Int32 conditional observations up to the local binders
/// of their match arms. Unequal keys carry no disequality evidence.
fn conditional_matches_alpha_equal(left: &SharedIntegerTerm, right: &SharedIntegerTerm) -> bool {
    let has_match_arm = |term: &SharedIntegerTerm| {
        let Some(machine) = term.root().exact_shared_integer_observation() else {
            return false;
        };
        machine.ty() == MachineIntegerType::Int32
            && machine
                .operand_view()
                .conditional_view()
                .is_some_and(|(_, arms)| {
                    arms.into_iter().any(|arm| match arm {
                        MachineOperandView::Shared(root) => {
                            matches!(root.node(), KernelTermNode::Match(_))
                        }
                        MachineOperandView::Old(term) => {
                            matches!(term, OldMachineTerm::AlgebraicMatch { .. })
                        }
                    })
                })
    };
    has_match_arm(left)
        && has_match_arm(right)
        && super::super::fact_keys::integer_terms_alpha_equivalent(left, right) == Some(true)
}

fn conditional_int32_equality(left: &SharedIntegerTerm, right: &SharedIntegerTerm) -> Option<bool> {
    let a = conditional_int32_observation(left);
    let b = conditional_int32_observation(right);
    if a.is_none() && b.is_none() {
        return None;
    }
    let (a, b) = (a.as_ref().unwrap_or(left), b.as_ref().unwrap_or(right));
    // TODO(M5): same_node stands in for native node equality; use identity once an observation has one Integer root.
    if a.same_node(b) {
        Some(true)
    } else {
        Some(a.as_constant()? == b.as_constant()?)
    }
}

fn int32_observations_equal(a: &IntegerTerm, b: &IntegerTerm) -> Option<bool> {
    if a == b {
        Some(true)
    } else {
        Some(a.as_const()? == b.as_const()?)
    }
}

// Read the selected branch before crossing the native compatibility
// boundary. A dormant branch may refer to a large shared constructor.
fn select_closed_algebraic_root(mut root: &KernelTerm) -> &KernelTerm {
    while let KernelTermNode::AlgebraicIf {
        arguments: [guard, then_term, else_term],
    } = root.node()
    {
        let Some(truth) = literal_value_if_guard(BooleanOperandView::Shared(guard)) else {
            break;
        };
        crate::instrumentation::record_deterministic_work(1);
        root = if truth { then_term } else { else_term };
    }
    root
}

/// Read a direct algebraic equation or disequation through its closed arms.
pub(in crate::kernel) fn closed_algebraic_if_comparison(goal: &Proposition) -> Option<Proposition> {
    let (equality, equal) = match goal {
        Proposition::Not(body) => (body.as_ref(), false),
        proposition => (proposition, true),
    };
    let Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) = equality else {
        return None;
    };
    let reduced = |term: &StoredAlgebraicTerm| {
        if let Some(root) = term.root() {
            let selected = select_closed_algebraic_root(root);
            return (selected != root).then(|| {
                StoredAlgebraicTerm::from_root(selected.clone()).expect("typed algebraic arm")
            });
        }
        let input = term.old_form();
        let selected = select_closed_algebraic_arm(input);
        (!std::ptr::eq(input, selected)).then(|| selected.clone().into())
    };
    let (a, b) = (reduced(left), reduced(right));
    if a.is_none() && b.is_none() {
        return None;
    }
    let proposition = Proposition::Equal(
        Term::Algebraic(a.unwrap_or_else(|| left.clone())),
        Term::Algebraic(b.unwrap_or_else(|| right.clone())),
    );
    Some(if equal {
        proposition
    } else {
        Proposition::Not(Box::new(proposition))
    })
}

fn selected_closed_integer_arm(term: &KernelTerm) -> Option<&KernelTerm> {
    let KernelTermNode::IntegerIf {
        arguments: [guard, then_term, else_term],
    } = term.node()
    else {
        return None;
    };
    let truth = literal_value_if_guard(BooleanOperandView::Shared(guard))?;
    Some(if truth { then_term } else { else_term })
}

pub(in crate::kernel) fn closed_integer_if_comparison(
    condition: BooleanOperandView<'_>,
) -> Option<StoredConditionTerm> {
    map_integer_comparison(condition, |term| {
        let mut arm = selected_closed_integer_arm(term.root())?;
        while let Some(selected) = selected_closed_integer_arm(arm) {
            crate::instrumentation::record_deterministic_work(1);
            arm = selected;
        }
        Some(SharedIntegerTerm::from_root(arm.clone()))
    })
}

pub(super) fn map_integer_comparison(
    condition: BooleanOperandView<'_>,
    reduce: impl Fn(&SharedIntegerTerm) -> Option<SharedIntegerTerm>,
) -> Option<StoredConditionTerm> {
    let (operator, [left, right]) = written_integer_comparison(condition)?;
    let (left_result, right_result) = (reduce(&left), reduce(&right));
    if left_result.is_none() && right_result.is_none() {
        return None;
    }
    Some(operator.written(left_result.unwrap_or(left), right_result.unwrap_or(right)))
}

fn select_closed_algebraic_arm(mut term: &AlgebraicTerm) -> &AlgebraicTerm {
    while let AlgebraicTermNode::If {
        condition,
        then_term,
        else_term,
    } = &term.node
    {
        let Some(truth) = literal_value_if_guard(condition.producer_view()) else {
            break;
        };
        crate::instrumentation::record_deterministic_work(1);
        term = if truth { then_term } else { else_term };
    }
    term
}

fn algebraic_equality(left: &AlgebraicTerm, right: &AlgebraicTerm) -> Option<bool> {
    let left = select_closed_algebraic_arm(left);
    let right = select_closed_algebraic_arm(right);
    if left.algebraic_type != right.algebraic_type {
        return None;
    }
    if left == right {
        return Some(true);
    }
    use crate::kernel::reasoning::path_facts::algebraic_match_rebuilds_scrutinee;
    if (algebraic_match_rebuilds_scrutinee(left, right)
        || algebraic_match_rebuilds_scrutinee(right, left))
        && left.is_well_formed()
        && right.is_well_formed()
    {
        return Some(true);
    }
    if scoped_constructor_matches_equal(left, right) {
        return Some(true);
    }
    let projected_left = constructor_match_projection(left);
    let projected_right = constructor_match_projection(right);
    let left = projected_left.unwrap_or(left);
    let right = projected_right.unwrap_or(right);
    if (projected_left.is_some() || projected_right.is_some()) && left == right {
        return Some(true);
    }
    match (&left.node, &right.node) {
        (
            AlgebraicTermNode::Constructor { variant: left, .. },
            AlgebraicTermNode::Constructor { variant: right, .. },
        ) if left != right => Some(false),
        (
            AlgebraicTermNode::Constructor { fields: left, .. },
            AlgebraicTermNode::Constructor { fields: right, .. },
        ) if left.len() == right.len() => left
            .iter()
            .zip(right)
            .any(|(left, right)| {
                crate::instrumentation::record_deterministic_work(1);
                match (left, right) {
                    (AlgebraicValue::Program(left), AlgebraicValue::Program(right)) => {
                        crate::kernel::reasoning::path_facts::program_values_definitely_distinct(
                            left, right,
                        )
                    }
                    _ => false,
                }
            })
            .then_some(false),
        _ => None,
    }
}

fn is_constructor_payload_literal(field: &AlgebraicValue) -> bool {
    match field {
        AlgebraicValue::Integer(IntegerTerm::Constant(_)) => true,
        AlgebraicValue::Program(ProgramValue::Bool(word)) => word.bool_constant_value().is_some(),
        AlgebraicValue::Program(value) => {
            written_constructor_machine_payload(value).is_some_and(|(format, operand)| {
                operand
                    .written_literal_bits()
                    .is_some_and(|(written, _)| written == format)
            })
        }
        _ => false,
    }
}

fn is_constructor_payload(field: &AlgebraicValue) -> bool {
    let AlgebraicValue::Algebraic(AlgebraicTerm {
        node: AlgebraicTermNode::Constructor { fields, .. },
        ..
    }) = field
    else {
        return constructor_payload_variable(field).is_some()
            || is_constructor_payload_literal(field);
    };
    let mut pending = vec![fields.as_slice()];
    while let Some(fields) = pending.pop() {
        crate::instrumentation::record_deterministic_work(fields.len());
        for field in fields {
            if let AlgebraicValue::Algebraic(AlgebraicTerm {
                node: AlgebraicTermNode::Constructor { fields, .. },
                ..
            }) = field
            {
                pending.push(fields);
            } else if constructor_payload_variable(field).is_none()
                && !is_constructor_payload_literal(field)
            {
                return false;
            }
        }
    }
    true
}

fn constructor_payload_variable(field: &AlgebraicValue) -> Option<Variable> {
    match field {
        AlgebraicValue::Integer(IntegerTerm::Variable(variable))
        | AlgebraicValue::Algebraic(AlgebraicTerm {
            node: AlgebraicTermNode::Variable(variable),
            ..
        }) => Some(*variable),
        AlgebraicValue::Program(ProgramValue::Bool(word))
            if let Some((MachineIntegerType::UInt8, condition)) = word.cast_operand() =>
        {
            BooleanOperandView::Shared(condition).variable().copied()
        }
        AlgebraicValue::Program(value) => written_constructor_machine_payload(value)?
            .1
            .variable()
            .copied(),
        _ => None,
    }
}

fn written_constructor_machine_payload(
    value: &ProgramValue,
) -> Option<(MachineIntegerType, MachineOperandView<'_>)> {
    // The numeric projection of a pointer record is not a scalar binder.
    if matches!(value, ProgramValue::PointerInteger(_)) {
        return None;
    }
    let format = MachineIntegerType::from_program_type(value.program_type())?;
    let word = crate::kernel::spec::program_value_bitvector_input(value)?;
    Some((format, word))
}

fn same_constructor_payload_type(left: &AlgebraicValue, right: &AlgebraicValue) -> bool {
    match (left, right) {
        (AlgebraicValue::Algebraic(left), AlgebraicValue::Algebraic(right)) => {
            left.algebraic_type == right.algebraic_type
        }
        _ => left.value_type() == right.value_type(),
    }
}

#[derive(Clone, Copy)]
struct ConstructorPayload<'a> {
    value: &'a AlgebraicValue,
    scope: usize,
}

// Each binder is installed once. A payload sees only bindings already in
// scope where the payload was written.
type ConstructorBindings<'a> = std::collections::HashMap<Variable, (usize, ConstructorPayload<'a>)>;

impl<'a> ConstructorPayload<'a> {
    fn resolve(self, bindings: &ConstructorBindings<'a>) -> Self {
        constructor_payload_variable(self.value)
            .and_then(|variable| bindings.get(&variable))
            .filter(|(scope, _)| *scope <= self.scope)
            .map_or(self, |(_, payload)| *payload)
    }
}

fn constructor_result_fields_match(
    result: &[AlgebraicValue],
    expected: &[AlgebraicValue],
    left: &ConstructorResult<'_>,
    right: &ConstructorResult<'_>,
) -> bool {
    let mut pending = vec![(result, expected, left.scope, right.scope)];
    while let Some((result, expected, left_scope, right_scope)) = pending.pop() {
        if result.len() != expected.len() {
            return false;
        }
        crate::instrumentation::record_deterministic_work(result.len());
        for (field, expected) in result.iter().zip(expected) {
            let resolved = ConstructorPayload {
                value: field,
                scope: left_scope,
            }
            .resolve(&left.bindings);
            let expected_resolved = ConstructorPayload {
                value: expected,
                scope: right_scope,
            }
            .resolve(&right.bindings);
            let payload = resolved.value;
            if !same_constructor_payload_type(payload, field)
                || !same_constructor_payload_type(expected_resolved.value, expected)
            {
                return false;
            }
            let expected = expected_resolved.value;
            if let (
                AlgebraicValue::Algebraic(AlgebraicTerm {
                    node: AlgebraicTermNode::Constructor { variant, fields },
                    ..
                }),
                AlgebraicValue::Algebraic(AlgebraicTerm {
                    node:
                        AlgebraicTermNode::Constructor {
                            variant: expected_variant,
                            fields: expected_fields,
                        },
                    ..
                }),
            ) = (payload, expected)
            {
                if variant != expected_variant || !same_constructor_payload_type(payload, expected)
                {
                    return false;
                }
                pending.push((
                    fields,
                    expected_fields,
                    resolved.scope,
                    expected_resolved.scope,
                ));
            } else if !(constructor_payload_variable(payload).is_some()
                || is_constructor_payload_literal(payload))
                || payload != expected
            {
                return false;
            }
        }
    }
    true
}

struct ConstructorResult<'a> {
    term: &'a AlgebraicTerm,
    scope: usize,
    bindings: ConstructorBindings<'a>,
}

/// Resolve each selected binding in its scrutinee's scope, keeping the
/// bindings for this side of the equality together with the result.
fn scoped_constructor_result(term: &AlgebraicTerm) -> Option<ConstructorResult<'_>> {
    let mut payloads = ConstructorBindings::new();
    let mut scope = 0;
    let mut bindings = Vec::new();
    let mut selected = term;
    loop {
        if let AlgebraicTermNode::If {
            condition,
            then_term,
            else_term,
        } = &selected.node
        {
            crate::instrumentation::record_deterministic_work(1);
            let truth = if let Some(variable) = condition.producer_view().variable() {
                let (_, payload) = payloads.get(variable)?;
                let AlgebraicValue::Program(ProgramValue::Bool(word)) = payload.value else {
                    return None;
                };
                word.bool_constant_value()?
            } else {
                literal_value_if_guard(condition.producer_view())?
            };
            selected = if truth { then_term } else { else_term };
            continue;
        }
        let AlgebraicTermNode::Match { scrutinee, arms } = &selected.node else {
            break;
        };
        let (scrutinee, scrutinee_scope, already_checked) =
            if let AlgebraicTermNode::Variable(variable) = &scrutinee.node {
                let (_, payload) = payloads.get(variable)?;
                let AlgebraicValue::Algebraic(value) = payload.value else {
                    return None;
                };
                if value.algebraic_type != scrutinee.algebraic_type {
                    return None;
                }
                (value, payload.scope, true)
            } else {
                (scrutinee.as_ref(), scope, false)
            };
        let AlgebraicTermNode::Constructor { variant, fields } = &scrutinee.node else {
            return None;
        };
        crate::instrumentation::record_deterministic_work(arms.len() + fields.len());
        let arm = arms.iter().find(|arm| arm.variant == *variant)?;
        if arm.bindings.len() != fields.len() {
            return None;
        }
        // The new bindings are in scope in the arm body, but not in its scrutinee.
        for (binder, field) in arm.bindings.iter().zip(fields) {
            let variable = constructor_payload_variable(binder)?;
            // Previously bound constructors already passed the shape check.
            if !already_checked && !is_constructor_payload(field) {
                return None;
            }
            let payload = ConstructorPayload {
                value: field,
                scope: scrutinee_scope,
            }
            .resolve(&payloads);
            if !same_constructor_payload_type(binder, field)
                || !same_constructor_payload_type(payload.value, field)
            {
                return None;
            }
            bindings.push((variable, payload));
        }
        scope += 1;
        for (variable, payload) in bindings.drain(..) {
            if payloads.insert(variable, (scope, payload)).is_some() {
                return None;
            }
        }
        selected = &arm.body;
    }

    let result = if let AlgebraicTermNode::Variable(variable) = &selected.node
        && let Some((_, payload)) = payloads.get(variable)
    {
        let AlgebraicValue::Algebraic(value) = payload.value else {
            return None;
        };
        if value.algebraic_type != selected.algebraic_type {
            return None;
        }
        scope = payload.scope;
        value
    } else {
        selected
    };
    Some(ConstructorResult {
        term: result,
        scope,
        bindings: payloads,
    })
}

fn scoped_constructor_matches_equal(left: &AlgebraicTerm, right: &AlgebraicTerm) -> bool {
    if !matches!(left.node, AlgebraicTermNode::Match { .. })
        && !matches!(right.node, AlgebraicTermNode::Match { .. })
    {
        return false;
    }
    if ![left, right].iter().all(|term| {
        matches!(
            term.node,
            AlgebraicTermNode::Match { .. }
                | AlgebraicTermNode::Constructor { .. }
                | AlgebraicTermNode::Variable(_)
        )
    }) {
        return false;
    }
    let (Some(a), Some(b)) = (
        scoped_constructor_result(left),
        scoped_constructor_result(right),
    ) else {
        return false;
    };
    let equal = match (&a.term.node, &b.term.node) {
        (
            AlgebraicTermNode::Constructor { variant, fields },
            AlgebraicTermNode::Constructor {
                variant: expected_variant,
                fields: expected_fields,
            },
        ) => {
            variant == expected_variant
                && constructor_result_fields_match(fields, expected_fields, &a, &b)
        }
        (AlgebraicTermNode::Variable(variable), AlgebraicTermNode::Variable(expected)) => {
            variable == expected
        }
        _ => false,
    };
    equal && left.is_well_formed() && right.is_well_formed()
}

/// Select an algebraic field when the match names its constructor and
/// the selected arm returns that field's binder directly.
fn constructor_match_projection(term: &AlgebraicTerm) -> Option<&AlgebraicTerm> {
    let AlgebraicTermNode::Match { scrutinee, arms } = &term.node else {
        return None;
    };
    let AlgebraicTermNode::Constructor { variant, fields } = &scrutinee.node else {
        return None;
    };
    crate::instrumentation::record_deterministic_work(arms.len());
    let arm = arms.iter().find(|arm| arm.variant == *variant)?;
    let AlgebraicTermNode::Variable(variable) = arm.body.node else {
        return None;
    };
    crate::instrumentation::record_deterministic_work(arm.bindings.len());
    let mut selected = None;
    use crate::kernel::proof::term_rewrite::{BindingCarrier, typed_declaration_variable};
    let mut binders = std::collections::HashSet::with_capacity(arm.bindings.len());
    for (binding, field) in arm.bindings.iter().zip(fields) {
        let (carrier, binder) = typed_declaration_variable(binding)?;
        if !binders.insert(binder) {
            return None;
        }
        if matches!(carrier, BindingCarrier::Algebraic) && binder == variable {
            let AlgebraicValue::Algebraic(field) = field else {
                return None;
            };
            selected = Some(field);
        }
    }
    selected.filter(|_| term.is_well_formed())
}

fn retained_affine_atom_key(operand: MachineOperandView<'_>) -> Option<ScalarStorageKey> {
    let MachineOperandView::Shared(root) = operand else {
        return None;
    };
    (root.plain_word_depth().is_some() || root.held_written_machine_read().is_some())
        .then(|| root.scalar_storage_key())
}

pub(super) fn canonical_affine_atom_key(
    operand: MachineOperandView<'_>,
) -> Option<ScalarStorageKey> {
    if let MachineOperandView::Shared(root) = operand {
        if root.plain_word_depth().is_some() {
            return Some(root.scalar_storage_key());
        }
        if let Some(read) = root.held_written_machine_read()
            && read.is_registered()
            && let Some(canonical) = crate::kernel::eval::canonical_selected_read_value(&read)
        {
            use crate::kernel::execution_value::storage_keys::ScalarAtom;
            use crate::kernel::memory_history::CanonicalReadValue;
            return Some(match canonical {
                CanonicalReadValue::RetainedRead(_, read) => {
                    let (load, kind) = read.identity();
                    ScalarStorageKey::from_atom(ScalarAtom::Read(load, kind))
                }
                CanonicalReadValue::RetainedOperand(operand) => operand.storage_key().clone(),
                CanonicalReadValue::Written(word) => ScalarStorageKey::native(&word),
            });
        }
    }
    let written = operand.written_predicate_operand();
    Some(ScalarStorageKey::native(
        &crate::kernel::eval::canonical_term(&written),
    ))
}

/// Decide a machine equality by flattening sums and differences modulo the
/// observed width. Propagate coefficients through shared operands before
/// visiting their atoms, so repeated subexpressions need only one visit.
pub(super) fn machine_affine_equality<'a>(
    format: MachineIntegerType,
    relation: CompareRelation,
    [left, right]: [MachineOperandView<'a>; 2],
    atom_key: impl Fn(MachineOperandView<'a>) -> Option<ScalarStorageKey>,
) -> Option<bool> {
    use std::collections::{BTreeMap, HashMap, HashSet};

    if relation != CompareRelation::Equal {
        return None;
    }
    let wide = match format {
        MachineIntegerType::Int32 | MachineIntegerType::UInt32 => false,
        MachineIntegerType::Int64 => true,
        _ => return None,
    };
    let mask = if wide { u64::MAX } else { u64::from(u32::MAX) };

    #[derive(Clone, Copy, Eq, Hash, PartialEq)]
    enum OperandId {
        Shared(u64),
        Written(*const OldMachineTerm),
    }
    let identity = |operand| match operand {
        MachineOperandView::Shared(root) => OperandId::Shared(root.id()),
        MachineOperandView::Old(word) => OperandId::Written(std::ptr::from_ref(word)),
    };
    enum Step<'a> {
        Visit(MachineOperandView<'a>),
        Finish(MachineOperandView<'a>, [MachineOperandView<'a>; 2], bool),
    }
    let mut pending = vec![Step::Visit(right), Step::Visit(left)];
    let mut seen = HashSet::new();
    let mut ordered = Vec::new();
    while let Some(step) = pending.pop() {
        match step {
            Step::Visit(operand) if seen.insert(identity(operand)) => {
                crate::instrumentation::record_deterministic_work(1);
                if let Some((
                    format,
                    op @ (MachineBinaryOp::Add | MachineBinaryOp::Subtract),
                    children,
                )) = operand.binary()
                    && if wide {
                        matches!(
                            format,
                            MachineIntegerType::Int64 | MachineIntegerType::UInt64
                        )
                    } else {
                        format == MachineIntegerType::Int32
                    }
                {
                    pending.push(Step::Finish(
                        operand,
                        children,
                        op == MachineBinaryOp::Subtract,
                    ));
                    pending.extend(children.into_iter().rev().map(Step::Visit));
                } else {
                    ordered.push((operand, None));
                }
            }
            Step::Visit(_) => {}
            Step::Finish(operand, children, subtract) => {
                ordered.push((operand, Some((children, subtract))));
            }
        }
    }

    let mut weights = HashMap::new();
    weights.insert(identity(left), 1u64);
    let right_weight = weights.entry(identity(right)).or_insert(0);
    *right_weight = right_weight.wrapping_sub(1);
    let mut atoms: BTreeMap<ScalarStorageKey, u64> = BTreeMap::new();
    let mut constant = 0u64;
    for (operand, children) in ordered.into_iter().rev() {
        let weight = weights.remove(&identity(operand)).unwrap_or(0);
        if let Some(([left, right], subtract)) = children {
            let left = weights.entry(identity(left)).or_insert(0);
            *left = left.wrapping_add(weight);
            let right = weights.entry(identity(right)).or_insert(0);
            *right = right.wrapping_add(if subtract {
                weight.wrapping_neg()
            } else {
                weight
            });
            continue;
        }
        let literal = match (operand.written_literal_bits(), wide) {
            (Some((MachineIntegerType::Int32, bits)), false) => Some(u64::from(constant_u32(bits))),
            (Some((MachineIntegerType::Int64, bits)), true) => Some(constant_i64(bits) as u64),
            (Some((MachineIntegerType::UInt64, bits)), true) => Some(constant_u64(bits)),
            _ => None,
        };
        if let Some(bits) = literal {
            constant = constant.wrapping_add(weight.wrapping_mul(bits));
        } else {
            let coefficient = atoms.entry(atom_key(operand)?).or_insert(0);
            *coefficient = coefficient.wrapping_add(weight);
        }
    }
    atoms
        .values()
        .all(|coefficient| coefficient & mask == 0)
        .then_some(constant & mask == 0)
}

/// The exact `Integer` counterpart of [`machine_affine_equality`]: sums,
/// differences, and negations flatten into signed atoms and a constant over
/// the integers, with no modulus. When every atom cancels, the sides differ
/// by that constant, which decides equality and, because `Integer` has no
/// overflow, order as well. Atoms are interned terms, keyed by their shared
/// identity. The walk visits each node of the goal once.
pub(super) fn integer_affine_comparison(
    operator: IntegerComparisonOperator,
    operands: [&SharedIntegerTerm; 2],
) -> Option<bool> {
    use num_traits::Zero;
    let [left, right] = operands;
    let (atoms, difference) = integer_affine_difference(left, right);
    if atoms.values().any(|coefficient| !coefficient.is_zero()) {
        return None;
    }
    let zero = num_bigint::BigInt::zero();
    Some(operator.accepts_order(difference.cmp(&zero)))
}

fn integer_product_identity(term: &SharedIntegerTerm) -> Option<SharedIntegerTerm> {
    use num_traits::{One, Zero};
    let IntegerNode::Binary(KernelIntegerOperator::Multiply, a, b) = term.node() else {
        return None;
    };
    if a.as_constant().is_some_and(Zero::is_zero) || b.as_constant().is_some_and(One::is_one) {
        Some(a)
    } else if b.as_constant().is_some_and(Zero::is_zero) || a.as_constant().is_some_and(One::is_one)
    {
        Some(b)
    } else {
        None
    }
}

/// One written distributivity step, with opaque operands. This never
/// expands a polynomial or chooses a rewrite location.
pub(super) fn integer_distribution_step([left, right]: [&SharedIntegerTerm; 2]) -> bool {
    fn product(a: &SharedIntegerTerm, b: &SharedIntegerTerm) -> SharedIntegerTerm {
        IntegerTerm::Multiply(a.clone(), b.clone()).into()
    }
    fn direction(a: &SharedIntegerTerm, b: &SharedIntegerTerm) -> bool {
        let IntegerNode::Binary(KernelIntegerOperator::Multiply, x, y) = a.node() else {
            return false;
        };
        let IntegerNode::Binary(
            written @ (KernelIntegerOperator::Add | KernelIntegerOperator::Subtract),
            bu,
            bv,
        ) = b.node()
        else {
            return false;
        };
        for (sum, factor, left) in [(&x, &y, true), (&y, &x, false)] {
            let IntegerNode::Binary(operator, p, q) = sum.node() else {
                continue;
            };
            if operator != written {
                continue;
            }
            let (u, v) = if left {
                (product(&p, factor), product(&q, factor))
            } else {
                (product(factor, &p), product(factor, &q))
            };
            // TODO(M5): same_node stands in for native node equality; use identity once an observation has one Integer root.
            if u.same_node(&bu) && v.same_node(&bv) {
                return true;
            }
        }
        false
    }
    direction(left, right) || direction(right, left)
}

/// Explicit `normalize` also distributes constant Integer coefficients.
/// `close()` continues to use `integer_affine_comparison`: adding this rule to
/// explicit normalization does not expand its computational leaf. Calls,
/// reads, folds, and products of two symbolic values remain opaque.
pub(super) fn integer_linear_comparison(
    operator: IntegerComparisonOperator,
    [left, right]: [&SharedIntegerTerm; 2],
) -> Option<bool> {
    use num_bigint::BigInt;
    use num_traits::Zero;
    use std::collections::{BTreeMap, HashMap, HashSet};
    // Intrinsic widening and literal observations have cached value readings.
    // Use the same fact-independent atoms as affine planning; no surrounding
    // context or machine operation identity is imported by this computation.
    let left = left.read_through_ref();
    let right = right.read_through_ref();
    let mut seen = HashSet::new();
    let mut order = Vec::new();
    let mut pending = vec![(left.clone(), false), (right.clone(), false)];
    while let Some((term, expanded)) = pending.pop() {
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return None;
        }
        if expanded {
            order.push(term);
        } else if seen.insert(term.id()) {
            pending.push((term.clone(), true));
            match term.node() {
                IntegerNode::Binary(
                    KernelIntegerOperator::Add
                    | KernelIntegerOperator::Subtract
                    | KernelIntegerOperator::Multiply,
                    a,
                    b,
                ) => {
                    pending.push((b, false));
                    pending.push((a, false));
                }
                IntegerNode::Negate(a) => pending.push((a, false)),
                _ => {}
            }
        }
    }
    // Evaluate constant coefficient DAGs once, independently of facts.
    let mut constants: HashMap<u64, BigInt> = HashMap::new();
    for term in &order {
        let value = match term.node() {
            IntegerNode::Constant(value) => Some(value.clone()),
            IntegerNode::Binary(
                op @ (KernelIntegerOperator::Add
                | KernelIntegerOperator::Subtract
                | KernelIntegerOperator::Multiply),
                a,
                b,
            ) => match (constants.get(&a.id()), constants.get(&b.id())) {
                (Some(a), Some(b)) => {
                    let bits = if op == KernelIntegerOperator::Multiply {
                        (a.bits() as usize + 1).saturating_mul(b.bits() as usize + 1)
                    } else {
                        a.bits().max(b.bits()) as usize + 1
                    };
                    if crate::instrumentation::deadline_exceeded_with_work(bits) {
                        return None;
                    }
                    Some(match op {
                        KernelIntegerOperator::Add => a + b,
                        KernelIntegerOperator::Subtract => a - b,
                        _ => a * b,
                    })
                }
                _ => None,
            },
            IntegerNode::Negate(a) => constants.get(&a.id()).map(|value| -value),
            _ => None,
        };
        if let Some(value) = value {
            constants.insert(term.id(), value);
        }
    }
    let mut weights: HashMap<u64, BigInt> = HashMap::new();
    *weights.entry(left.id()).or_default() += 1;
    *weights.entry(right.id()).or_default() -= 1;
    let mut atoms: BTreeMap<Vec<(u64, BigInt)>, BigInt> = BTreeMap::new();
    let mut constant = BigInt::zero();
    for term in order.iter().rev() {
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return None;
        }
        let Some(weight) = weights
            .remove(&term.id())
            .filter(|weight| !weight.is_zero())
        else {
            continue;
        };
        if let Some(value) = constants.get(&term.id()) {
            if crate::instrumentation::deadline_exceeded_with_work(
                (value.bits() as usize + 1).saturating_mul(weight.bits() as usize + 1),
            ) {
                return None;
            }
            constant += value * weight;
            continue;
        }
        match term.node() {
            IntegerNode::Binary(KernelIntegerOperator::Add, a, b) => {
                *weights.entry(a.id()).or_default() += &weight;
                *weights.entry(b.id()).or_default() += weight;
            }
            IntegerNode::Binary(KernelIntegerOperator::Subtract, a, b) => {
                *weights.entry(a.id()).or_default() += &weight;
                *weights.entry(b.id()).or_default() -= weight;
            }
            IntegerNode::Negate(a) => *weights.entry(a.id()).or_default() -= weight,
            IntegerNode::Binary(KernelIntegerOperator::Multiply, a, b) => {
                let scale = constants
                    .get(&a.id())
                    .map(|value| (value, &b))
                    .or_else(|| constants.get(&b.id()).map(|value| (value, &a)));
                if let Some((scale, value)) = scale {
                    if crate::instrumentation::deadline_exceeded_with_work(
                        (scale.bits() as usize + 1).saturating_mul(weight.bits() as usize + 1),
                    ) {
                        return None;
                    }
                    *weights.entry(value.id()).or_default() += weight * scale;
                } else {
                    // Collect one monomial without distributing any sum.
                    // Its factors are opaque shared roots with multiplicities.
                    // Work follows the written product, never the
                    // surrounding fact context.
                    let (coefficient, factors) = integer_monomial(term, &constants)?;
                    *atoms.entry(factors).or_default() += weight * coefficient;
                }
            }
            _ => *atoms.entry(vec![(term.id(), BigInt::from(1))]).or_default() += weight,
        }
    }
    if atoms.values().any(|weight| !weight.is_zero()) {
        return None;
    }
    let zero = BigInt::zero();
    Some(operator.accepts_order(constant.cmp(&zero)))
}

/// The coefficient and factor multiplicities of the product rooted at `root`,
/// whose factors are the opaque non-product, non-constant terms below it.
/// Each node of the product's shared DAG is visited once and passes its
/// multiplicity to its operands in topological order, so a factor shared by
/// repeated squaring is counted, not walked once per occurrence.
fn integer_monomial(
    root: &SharedIntegerTerm,
    constants: &std::collections::HashMap<u64, num_bigint::BigInt>,
) -> Option<(num_bigint::BigInt, Vec<(u64, num_bigint::BigInt)>)> {
    use num_bigint::BigInt;
    use num_traits::{One, ToPrimitive};
    let mut seen = std::collections::HashSet::new();
    let mut order = Vec::new();
    let mut pending = vec![(root.clone(), false)];
    while let Some((term, expanded)) = pending.pop() {
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return None;
        }
        if expanded {
            order.push(term);
            continue;
        }
        if !seen.insert(term.id()) {
            continue;
        }
        pending.push((term.clone(), true));
        if !constants.contains_key(&term.id()) {
            match term.node() {
                IntegerNode::Binary(KernelIntegerOperator::Multiply, a, b) => {
                    pending.push((b, false));
                    pending.push((a, false));
                }
                IntegerNode::Negate(a) => pending.push((a, false)),
                _ => {}
            }
        }
    }
    let mut multiplicity = std::collections::HashMap::from([(root.id(), BigInt::one())]);
    let mut coefficient = BigInt::one();
    let mut factors = Vec::new();
    // Reverse post-order visits every product before its operands.
    for term in order.iter().rev() {
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return None;
        }
        let Some(count) = multiplicity.remove(&term.id()) else {
            continue;
        };
        if let Some(value) = constants.get(&term.id()) {
            let exponent = count.to_u32()?;
            if crate::instrumentation::deadline_exceeded_with_work(
                (value.bits() as usize + 1).saturating_mul(exponent as usize + 1)
                    + coefficient.bits() as usize,
            ) {
                return None;
            }
            coefficient *= value.pow(exponent);
            continue;
        }
        match term.node() {
            IntegerNode::Binary(KernelIntegerOperator::Multiply, a, b) => {
                *multiplicity.entry(a.id()).or_default() += &count;
                *multiplicity.entry(b.id()).or_default() += count;
            }
            IntegerNode::Negate(a) => {
                if count.bit(0) {
                    coefficient = -coefficient;
                }
                *multiplicity.entry(a.id()).or_default() += count;
            }
            _ => factors.push((term.id(), count)),
        }
    }
    factors.sort_unstable();
    Some((coefficient, factors))
}

/// Check an exact type range or one intrinsic quotient/shift/remainder bound.
/// Only the two operands' fixed bound shapes select observations; no facts,
/// operand history, or nested operations are searched.
pub(super) fn integer_operation_bound_comparison(
    operator: IntegerComparisonOperator,
    operands: [&SharedIntegerTerm; 2],
) -> Option<bool> {
    fn scaled(term: &SharedIntegerTerm) -> Option<SharedMachineIntegerTerm> {
        match term.node() {
            IntegerNode::Machine(value) => Some(value),
            IntegerNode::Binary(KernelIntegerOperator::Multiply, a, b) => {
                match (a.node(), b.node()) {
                    (IntegerNode::Constant(_), IntegerNode::Machine(value))
                    | (IntegerNode::Machine(value), IntegerNode::Constant(_)) => Some(value),
                    _ => None,
                }
            }
            _ => None,
        }
    }
    fn observation(term: &SharedIntegerTerm) -> Option<SharedMachineIntegerTerm> {
        scaled(term).or_else(|| match term.node() {
            IntegerNode::Binary(KernelIntegerOperator::Add, a, b) if a.as_constant().is_some() => {
                scaled(&b)
            }
            IntegerNode::Binary(KernelIntegerOperator::Add, a, b) if b.as_constant().is_some() => {
                scaled(&a)
            }
            IntegerNode::Binary(KernelIntegerOperator::Subtract, a, b)
                if b.as_constant().is_some() =>
            {
                scaled(&a)
            }
            _ => None,
        })
    }
    use IntegerComparisonOperator as Op;
    let (left, right) = match (operator, operands) {
        (Op::LessThan, [value, bound]) | (Op::GreaterThan, [bound, value]) => {
            if let (IntegerNode::Machine(value), IntegerNode::Constant(bound)) =
                (value.node(), bound.node())
                && positive_literal_remainder_divisor(value.ty(), value.operand_view()).as_ref()
                    == Some(bound)
            {
                return Some(true);
            }
            return None;
        }
        (Op::LessEqual, [left, right]) | (Op::GreaterEqual, [right, left]) => (left, right),
        _ => return None,
    };
    // A rewrite may leave the old count's zero addend in a retained sum.
    // Its observation has the same type range as the written machine value.
    fn unshifted_observation(term: &SharedIntegerTerm) -> Option<SharedMachineIntegerTerm> {
        let term = match term.node() {
            IntegerNode::Binary(KernelIntegerOperator::Add, a, b)
                if a.as_constant().is_some_and(num_traits::Zero::is_zero) =>
            {
                b
            }
            IntegerNode::Binary(
                KernelIntegerOperator::Add | KernelIntegerOperator::Subtract,
                a,
                b,
            ) if b.as_constant().is_some_and(num_traits::Zero::is_zero) => a,
            _ => term.clone(),
        };
        let IntegerNode::Machine(value) = term.node() else {
            return None;
        };
        Some(value)
    }
    if let (Some(endpoint), Some(value)) = (left.as_constant(), unshifted_observation(right))
        && endpoint == &crate::kernel::machine_integer::range::observation_range(&value).0
    {
        return Some(true);
    }
    if let (Some(value), Some(endpoint)) = (unshifted_observation(left), right.as_constant())
        && endpoint == &crate::kernel::machine_integer::range::observation_range(&value).1
    {
        return Some(true);
    }
    let mut expected = None;
    for value in [observation(left), observation(right)]
        .into_iter()
        .flatten()
    {
        for upper in [false, true] {
            crate::instrumentation::record_deterministic_work(1);
            let Some(bound) =
                crate::kernel::machine_integer::bounds::operation_bound(&value, upper)
            else {
                continue;
            };
            if expected.is_none() {
                expected = Some(super::super::integer_arithmetic::integer_affine_claim(
                    &Proposition::condition_is(
                        operator.written(operands[0].clone(), operands[1].clone()),
                        true,
                    ),
                )?);
            }
            if super::super::integer_arithmetic::integer_affine_claim(&bound).as_ref()
                == expected.as_ref()
            {
                return Some(true);
            }
        }
    }
    None
}

/// The affine form of `left - right`: each atom's coefficient and the
/// constant. Interned terms share subterms, so a sum such as
/// `a + a` over `a = b + b` reaches one node along many paths; coefficients
/// are propagated over the term DAG in topological order, visiting each node
/// once, rather than walking every path.
/// One opaque leaf of an affine difference. A range fold is keyed by its
/// checked alpha identity, so two separately lowered copies of one fold
/// (each with its own binders) cancel; any other leaf is keyed by its shared
/// term identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum AffineLeaf {
    Term(u64),
    Fold(u64),
}

/// Read the value of a trivial machine fold without enumerating its range.
pub(super) fn observe_trivial_int32_fold(
    value: &SharedMachineIntegerTerm,
) -> Option<SharedIntegerTerm> {
    if value.ty() != MachineIntegerType::Int32 {
        return None;
    }
    let KernelTermNode::Fold(fold) = value.shared_operand()?.node() else {
        return None;
    };
    observe_machine_fold_result(value.ty(), &fold.trivial_int32_result()?)
}

fn observe_machine_fold_result(
    format: MachineIntegerType,
    result: &KernelTerm,
) -> Option<SharedIntegerTerm> {
    Some(MachineOperandView::Shared(result).observe(format)?.into())
}

fn integer_affine_difference(
    left: &SharedIntegerTerm,
    right: &SharedIntegerTerm,
) -> (
    std::collections::BTreeMap<AffineLeaf, num_bigint::BigInt>,
    num_bigint::BigInt,
) {
    use num_traits::Zero;
    // Postorder over the arithmetic nodes, so reversing it puts every node
    // before the operands it passes its coefficient to.
    let mut order = Vec::new();
    let mut seen = std::collections::HashSet::new();
    let mut stack = vec![(left.clone(), false), (right.clone(), false)];
    let mut reduced_operands = std::collections::HashMap::new();
    let mut fold_reads = std::collections::HashMap::new();
    while let Some((term, expanded)) = stack.pop() {
        crate::instrumentation::record_deterministic_work(1);
        if expanded {
            order.push(term);
            continue;
        }
        if !seen.insert(term.id()) {
            continue;
        }
        stack.push((term.clone(), true));
        match term.node() {
            IntegerNode::Binary(
                KernelIntegerOperator::Add | KernelIntegerOperator::Subtract,
                left,
                right,
            ) => {
                stack.push((right, false));
                stack.push((left, false));
            }
            IntegerNode::Negate(value) => stack.push((value, false)),
            IntegerNode::Machine(value) => {
                if let Some(result) = KernelFold::reduce_bounded_int32_in(&value, &mut fold_reads)
                    && let Some(value) = observe_machine_fold_result(value.ty(), &result)
                {
                    stack.push((value.clone(), false));
                    reduced_operands.insert(term.id(), value);
                }
            }
            IntegerNode::If { .. } => {
                if let Some(arm) = selected_closed_integer_arm(term.root()) {
                    let arm = SharedIntegerTerm::from_root(arm.clone());
                    stack.push((arm.clone(), false));
                    reduced_operands.insert(term.id(), arm);
                }
            }
            IntegerNode::Match(_) => {
                if let Some(value) =
                    crate::kernel::proof::term_rewrite::TermRewrite::reduce_known_integer_match(
                        &term,
                    )
                {
                    stack.push((value.clone(), false));
                    reduced_operands.insert(term.id(), value);
                }
            }
            _ => {
                if let Some(value) = integer_product_identity(&term) {
                    stack.push((value, false));
                }
            }
        }
    }
    let mut coefficients = std::collections::HashMap::<u64, num_bigint::BigInt>::new();
    *coefficients.entry(left.id()).or_default() += 1;
    *coefficients.entry(right.id()).or_default() -= 1;
    let mut atoms = std::collections::BTreeMap::new();
    let mut fold_records = Vec::new();
    let mut constant = num_bigint::BigInt::zero();
    for term in order.iter().rev() {
        crate::instrumentation::record_deterministic_work(1);
        let Some(coefficient) = coefficients.remove(&term.id()) else {
            continue;
        };
        if coefficient.is_zero() {
            continue;
        }
        if let Some(value) = reduced_operands.get(&term.id()) {
            *coefficients.entry(value.id()).or_default() += coefficient;
            continue;
        }
        let node = term.node();
        if let IntegerNode::Machine(value) = &node
            && let Some(value) = value.literal_conversion_value()
        {
            constant += value.to_integer() * coefficient;
            continue;
        }
        if let Some(value) = integer_product_identity(term) {
            *coefficients.entry(value.id()).or_default() += coefficient;
            continue;
        }
        match node {
            IntegerNode::Binary(KernelIntegerOperator::Add, left, right) => {
                *coefficients.entry(left.id()).or_default() += &coefficient;
                *coefficients.entry(right.id()).or_default() += &coefficient;
            }
            IntegerNode::Binary(KernelIntegerOperator::Subtract, left, right) => {
                *coefficients.entry(left.id()).or_default() += &coefficient;
                *coefficients.entry(right.id()).or_default() -= &coefficient;
            }
            IntegerNode::Negate(value) => {
                *coefficients.entry(value.id()).or_default() -= &coefficient;
            }
            IntegerNode::Constant(value) => constant += value * coefficient,
            IntegerNode::Fold(_) => {
                // The interner reuses an id only while a record is alive, so
                // hold each record until the difference is complete.
                let leaf =
                    match crate::kernel::proof::integer_affine_atoms::intern_integer_fold_atom(term)
                    {
                        Some(record) => {
                            let leaf = AffineLeaf::Fold(record.id());
                            fold_records.push(record);
                            leaf
                        }
                        None => AffineLeaf::Term(term.id()),
                    };
                *atoms.entry(leaf).or_insert_with(num_bigint::BigInt::zero) += coefficient;
            }
            _ => {
                *atoms
                    .entry(AffineLeaf::Term(term.id()))
                    .or_insert_with(num_bigint::BigInt::zero) += coefficient;
            }
        }
    }
    drop(fold_records);
    (atoms, constant)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Reflexivity and literal comparison over the typed operands decide the
    /// same conditions as they did over the exported written operands.
    #[test]
    fn typed_trivial_comparisons_match_the_exported_route() {
        use crate::kernel::{KernelTerm, KernelType, MachineBinaryOp};
        let _session = VerificationSession::enter();
        let exported = |field: &StoredConditionTerm| {
            let (format, relation, [left, right]) = field.written_comparison_operands()?;
            if left == right {
                return Some(relation.holds(0, 0));
            }
            literal_machine_comparison(
                format,
                relation,
                [left, right].map(MachineOperandView::from),
            )
        };
        let relations = [
            CompareRelation::LessThan,
            CompareRelation::LessEqual,
            CompareRelation::GreaterThan,
            CompareRelation::GreaterEqual,
            CompareRelation::Equal,
        ];
        let mut decided = 0;
        for format in [
            MachineIntegerType::Int8,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let ty = KernelType::Program(format.program_type());
            let x = KernelTerm::variable(ty.clone(), Variable(993_410));
            let y = KernelTerm::variable(ty, Variable(993_411));
            let roots = [
                x.clone(),
                y.clone(),
                KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [x, y]),
                KernelTerm::machine_word(format, 0),
                KernelTerm::machine_word(format, 5),
                KernelTerm::machine_word(format, format.format().mask()),
            ];
            for left in &roots {
                for right in &roots {
                    for relation in relations {
                        let field = StoredConditionTerm::machine_compare_views(
                            format,
                            relation,
                            [
                                MachineOperandView::Shared(left),
                                MachineOperandView::Shared(right),
                            ],
                        );
                        if field.producer_view().comparison().is_none() {
                            continue;
                        }
                        let expected = exported(&field);
                        decided += usize::from(expected.is_some());
                        assert_eq!(
                            trivial_condition_value(&field),
                            expected,
                            "{format:?} {relation:?} {left:?} {right:?}"
                        );
                    }
                }
            }
        }
        assert!(decided > 0);
    }

    #[test]
    fn constructor_machine_payload_keeps_the_written_type_and_binder() {
        let _session = VerificationSession::enter();
        let variable = Variable(993022);
        let scalar = MachineIntegerType::UInt64.symbolic_value(variable);
        assert_eq!(
            constructor_payload_variable(&scalar.clone().into()),
            Some(variable)
        );
        assert_eq!(
            constructor_payload_variable(&scalar.complete_word(Address::symbolic(variable)).into()),
            None
        );
        assert_eq!(
            constructor_payload_variable(
                &crate::kernel::float64(OldMachineTerm::var(variable)).into()
            ),
            None
        );
        let boolean = ProgramValue::from_written_bool(OldMachineTerm::BoolCast {
            to: MachineIntegerType::UInt8,
            value: StoredConditionTerm::variable(variable),
        });
        assert_eq!(
            constructor_payload_variable(&boolean.into()),
            Some(variable)
        );

        let wide = OldMachineTerm::literal_word(MachineIntegerType::UInt64, 1u128 << 63);
        assert!(is_constructor_payload_literal(
            &ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(wide.clone()))
                .into()
        ));
        assert!(!is_constructor_payload_literal(
            &ProgramValue::Int64(crate::kernel::RetainedInt64::from_test_word(wide)).into()
        ));
        let full = OldMachineTerm::literal_word(MachineIntegerType::UInt128, 1u128 << 100);
        assert!(is_constructor_payload_literal(
            &ProgramValue::UInt128(crate::kernel::RetainedUInt128::from_written_word(
                full.clone()
            ))
            .into()
        ));
        assert!(crate::kernel::RetainedUInt64::from_exact_word(full).is_none());
    }

    #[test]
    fn computed_int32_choice_reads_only_its_selected_observation() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let address = Address::new(
            "computed conditional read".into(),
            AddressOffset::constant(0),
        );
        let memory = SymbolicMemory::new().store(address.clone(), int32(1));
        let before = ProgramPoint::at(&intern_memory(memory.clone()));
        let after = ProgramPoint::at(&intern_memory(memory.store(address.clone(), int32(2))));
        let read_at = |point| {
            KernelTerm::scalar_read_descriptor(format, point, &address, LoadKind::Int32).unwrap()
        };
        let read = read_at(&before);
        let other_read = read_at(&after);
        let unknown = KernelTerm::variable(KernelType::Bool, Variable(993021));
        let mut dormant = KernelTerm::int32_literal(7);
        let mut built = 0;
        for depth in [16, 64, 256] {
            for _ in built..depth {
                dormant =
                    KernelTerm::machine_if_shared(format, [unknown.clone(), read.clone(), dormant]);
            }
            built = depth;
            for truth in [true, false] {
                let arms = if truth {
                    [
                        StoredConditionTerm::constant(true).kernel_operand(),
                        read.clone(),
                        dormant.clone(),
                    ]
                } else {
                    [
                        StoredConditionTerm::constant(false).kernel_operand(),
                        dormant.clone(),
                        read.clone(),
                    ]
                };
                let choice = KernelTerm::machine_if_shared(format, arms);
                let field = StoredConditionTerm::written_machine_comparison_with_raw_reads(
                    format,
                    CompareRelation::Equal,
                    [&choice, &read].map(MachineOperandView::Shared),
                );
                let exports = KernelTermExport::machine_export_count();
                let (answer, work) =
                    crate::instrumentation::measure_deterministic_work(|| condition_value(&field));
                assert_eq!(answer, Some(true));
                assert_eq!(
                    retained_int32_choice_equality(
                        [&choice, &other_read].map(MachineOperandView::Shared)
                    ),
                    None
                );
                assert!(work <= 16, "depth {depth}, work {work}");
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }

    #[test]
    fn trivial_conditional_comparison_keeps_cast_spelling_and_read_version() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int64;
        let address = Address::new(
            "conditional intrinsic read".into(),
            AddressOffset::constant(0),
        );
        let memory = SymbolicMemory::new().store(address.clone(), int32(1));
        let before = ProgramPoint::at(&intern_memory(memory.clone()));
        let after = ProgramPoint::at(&intern_memory(memory.store(address.clone(), int32(2))));
        let guard = KernelTerm::variable(KernelType::Bool, Variable(993010));
        let no = KernelTerm::written_machine_literal(format, 3);
        let choice = |point: &ProgramPoint, spelling| {
            let read = KernelTerm::scalar_read_descriptor(
                MachineIntegerType::Int32,
                point,
                &address,
                LoadKind::Int32,
            )
            .unwrap();
            let yes =
                KernelTerm::machine_cast_shared(spelling, MachineIntegerType::Int32, format, read);
            KernelTerm::machine_if_shared(format, [guard.clone(), yes, no.clone()])
        };
        let kept = choice(&before, MachineCastSpelling::Int64From32);
        for (other, expected) in [
            (
                choice(&before, MachineCastSpelling::Int64From32),
                Some(true),
            ),
            (choice(&after, MachineCastSpelling::Int64From32), None),
            (choice(&before, MachineCastSpelling::Generic), None),
        ] {
            let native = KernelTermExport::machine(&other).unwrap();
            let retained = MachineOperandView::Shared(&kept);
            let written = MachineOperandView::Old(&native);
            let exports = KernelTermExport::machine_export_count();
            for operands in [[retained, written], [written, retained]] {
                let field = StoredConditionTerm::written_machine_comparison(
                    format,
                    CompareRelation::Equal,
                    operands,
                );
                assert_eq!(trivial_condition_value(&field), expected);
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn computes_retained_byte_promotions_at_the_selected_read_point() {
        let _session = VerificationSession::enter();
        let address = Address::new("promoted byte".into(), AddressOffset::constant(0));
        let store = |value| {
            ProgramPoint::at(&intern_memory(SymbolicMemory::new().store(
                address.clone(),
                crate::kernel::uint8(OldMachineTerm::constant(value)),
            )))
        };
        let format = MachineIntegerType::Int32;
        let limit = KernelTerm::int32_literal(200);
        for (point, expected) in [(store(250), true), (store(128), false)] {
            let byte = KernelTerm::scalar_read_descriptor(
                MachineIntegerType::UInt8,
                &point,
                &address,
                LoadKind::UInt8,
            )
            .unwrap();
            let promoted = KernelTerm::machine_cast_shared(
                MachineCastSpelling::Generic,
                MachineIntegerType::UInt8,
                format,
                byte,
            );
            for (relation, operands) in [
                (CompareRelation::GreaterThan, [&promoted, &limit]),
                (CompareRelation::LessThan, [&limit, &promoted]),
            ] {
                let condition = StoredConditionTerm::written_machine_comparison(
                    format,
                    relation,
                    operands.map(MachineOperandView::Shared),
                );
                let exports = KernelTermExport::machine_export_count();
                assert_eq!(condition_value(&condition), Some(expected));
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }

    #[test]
    fn computes_written_integer_conversions_without_exporting_them() {
        let _session = VerificationSession::enter();
        for (format, relation, value, comparison, expected) in [
            (
                MachineIntegerType::Int8,
                CompareRelation::LessThan,
                -128,
                -127,
                true,
            ),
            (
                MachineIntegerType::UInt8,
                CompareRelation::Equal,
                255,
                254,
                false,
            ),
            (
                MachineIntegerType::UInt64,
                CompareRelation::GreaterEqual,
                i128::from(u64::MAX),
                i128::from(u64::MAX),
                true,
            ),
        ] {
            let conversion =
                KernelTerm::integer_to_machine(format, KernelTerm::integer_literal(value.into()))
                    .unwrap();
            let literal = OldMachineTerm::machine_constant(
                MachineIntegerConstant::from_integer(format.format(), &comparison.into()).unwrap(),
            );
            let field = StoredConditionTerm::written_machine_comparison(
                format,
                relation,
                [
                    MachineOperandView::Shared(&conversion),
                    MachineOperandView::Old(&literal),
                ],
            );
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(condition_value(&field), Some(expected));
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            let native = KernelTermExport::machine(&conversion).unwrap();
            let native_field = StoredConditionTerm::written_machine_comparison_with_raw_reads(
                format,
                relation,
                [&native, &literal].map(MachineOperandView::Old),
            );
            assert_eq!(condition_value(&native_field), Some(expected));
        }
    }

    #[test]
    fn wide_integer_conversion_comparison_keeps_the_written_extension() {
        use MachineCastSpelling as Cast;
        use MachineIntegerType as T;
        let _session = VerificationSession::enter();
        let word = KernelTerm::int32_literal(u32::MAX);
        let exact =
            KernelTerm::integer_to_machine(T::Int64, KernelTerm::integer_literal((-1).into()))
                .unwrap();
        for (spelling, source, expected) in [
            (Cast::Int64From32, T::Int32, Some(true)),
            (Cast::Int64FromUInt32, T::UInt32, Some(false)),
            (Cast::Generic, T::Int32, None),
        ] {
            let cast = KernelTerm::machine_cast_shared(spelling, source, T::Int64, word.clone());
            let field = StoredConditionTerm::written_machine_comparison(
                T::Int64,
                CompareRelation::Equal,
                [&exact, &cast].map(MachineOperandView::Shared),
            );
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(condition_value(&field), expected);
            if expected.is_some() {
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
            let native = [&exact, &cast].map(|root| KernelTermExport::machine(root).unwrap());
            let field = StoredConditionTerm::written_machine_comparison_with_raw_reads(
                T::Int64,
                CompareRelation::Equal,
                native.each_ref().map(MachineOperandView::Old),
            );
            assert_eq!(condition_value(&field), expected);
        }
    }

    #[test]
    fn exact_union_copy_checks_only_the_selected_typed_views() {
        let _session = VerificationSession::enter();
        let source = Address::new("copy-source".into(), AddressOffset::constant(4));
        let destination = Address::new("copy-destination".into(), AddressOffset::constant(4));
        let read = |memory: SymbolicMemory, pointer: &Address| {
            OldMachineTerm::read_named(
                ProgramPoint::at(&crate::kernel::intern_memory(memory)),
                Box::new(pointer.clone()),
                LoadKind::Int32,
            )
        };
        let empty = SymbolicMemory::new();
        let copied = read(empty.clone(), &source);
        let different = read(empty.clone(), &source.offset_by_bytes(4));
        let check = |memory, expected: &OldMachineTerm| {
            let condition =
                StoredConditionTerm::int32_equal(read(memory, &destination), expected.clone());
            let goal = Proposition::condition_is(condition, true);
            crate::instrumentation::measure_deterministic_work(|| computes_leaf(&goal))
        };
        let samples = [0, 32, 128].map(|count| {
            let mut memory = empty.clone().store_union(
                destination.clone(),
                ProgramType::Int32,
                crate::kernel::int32(copied.clone()),
            );
            for i in 0..count {
                let other = Address::new(
                    format!("copy-unrelated-{i}").into(),
                    AddressOffset::constant(0),
                );
                memory = memory.store_union(other, ProgramType::Int32, crate::kernel::int32(i));
            }
            let matching = check(memory.clone(), &copied);
            let different = check(memory.clone(), &different);
            let overwritten = memory.store_union(
                destination.clone(),
                ProgramType::UInt8,
                crate::kernel::uint8(0),
            );
            [matching, different, check(overwritten, &copied)]
        });
        for checks in samples {
            assert_eq!(checks.map(|(holds, _)| holds), [true, false, false]);
            for ((_, work), (_, baseline)) in checks.into_iter().zip(samples[0]) {
                assert!(work <= baseline + 16, "{samples:?}");
            }
        }
    }

    #[test]
    fn concrete_viewability_checks_only_the_named_span() {
        let _session = VerificationSession::enter();
        let sample = |unrelated, size: u32| {
            let mut memory = SymbolicMemory::new().with_block("target", 1024);
            for i in 0..unrelated {
                memory = memory.with_block(format!("other_{i}"), 4);
            }
            let goal = Proposition::MemoryLoadable {
                point: Default::default(),
                memory,
                base: Address::new("target".into(), AddressOffset::constant(4)),
                bytes: OldMachineTerm::constant(size).into(),
                wide: false,
            };
            crate::instrumentation::measure_deterministic_work(|| computes_leaf(&goal))
        };
        let measurements = [0, 32, 128].map(|n| [4, 1020, 1021].map(|size| sample(n, size)));
        for checks in measurements {
            assert_eq!(checks.map(|(holds, _)| holds), [true, true, false]);
            for ((_, work), (_, baseline)) in checks.into_iter().zip(measurements[0]) {
                assert!(work <= baseline + 16, "{measurements:?}");
            }
        }
    }

    #[test]
    fn empty_viewability_needs_no_live_base() {
        let _session = VerificationSession::enter();
        for wide in [false, true] {
            let observations = [0, 32, 128].map(|unrelated| {
                let mut memory = SymbolicMemory::new();
                for i in 0..unrelated {
                    memory = memory.with_block(format!("empty-unrelated-{i}"), 4);
                }
                [0, 1].map(|size| {
                    let bytes = if wide {
                        StoredMachineTerm::new(
                            MachineIntegerType::UInt64,
                            OldMachineTerm::uint64_constant(size),
                        )
                    } else {
                        OldMachineTerm::constant(size as u32).into()
                    };
                    let goal = Proposition::MemoryLoadable {
                        point: Default::default(),
                        memory: memory.clone(),
                        base: Address::symbolic(Variable(402901)),
                        bytes,
                        wide,
                    };
                    crate::instrumentation::measure_deterministic_work(|| computes_leaf(&goal))
                })
            });
            for checks in observations {
                assert_eq!(checks.map(|(holds, _)| holds), [true, false]);
                for ((_, work), (_, baseline)) in checks.into_iter().zip(observations[0]) {
                    assert_eq!(work, baseline);
                }
            }
        }
    }

    #[test]
    fn constant_span_separation_checks_the_entire_byte_interval() {
        let _session = VerificationSession::enter();
        let base = Address::symbolic(Variable(402902));
        let span = |base, width| {
            Box::new(Resource::Memory(MemoryRange::new_with_element_width(
                base,
                0u32.into(),
                1u32.into(),
                width,
            )))
        };
        for (right, separate) in [
            (base.offset_by_bytes(7), false),
            (base.offset_by_bytes(8), true),
            (Address::symbolic(Variable(402903)), false),
        ] {
            let goal = Proposition::ResourceSeparate {
                left: span(base.clone(), 8),
                right: span(right, 4),
            };
            assert_eq!(computes_leaf(&goal), separate, "{goal:?}");
        }
    }

    #[test]
    fn stored_literal_order_uses_the_named_int32_cell_and_state() {
        let _session = VerificationSession::enter();
        let base = SymbolicMemory::global_pointer("resource-body-literal");
        let sample = |unrelated| {
            let mut memory = SymbolicMemory::new();
            for i in 0..unrelated {
                memory = memory.store(
                    SymbolicMemory::global_pointer(format!("resource-body-neighbor-{i}")),
                    int32(0),
                );
            }
            let before = memory.clone().store(base.clone(), int32(1));
            let after = before.clone().store(base.clone(), int32(u32::MAX));
            let check = |memory| {
                let read = OldMachineTerm::read_named(
                    ProgramPoint::at(&crate::kernel::intern_memory(memory)),
                    Box::new(base.clone()),
                    LoadKind::Int32,
                );
                let goal = Proposition::condition_is(
                    StoredConditionTerm::signed_greater_equal(read, 0u32.into()),
                    true,
                );
                crate::instrumentation::measure_deterministic_work(|| computes_leaf(&goal))
            };
            [check(before), check(after), check(memory)]
        };
        let observations = [0, 32, 128].map(sample);
        for checks in observations {
            assert_eq!(checks.map(|(holds, _)| holds), [true, false, false]);
            for ((_, work), (_, baseline)) in checks.into_iter().zip(observations[0]) {
                assert!(work <= baseline + 16, "{observations:?}");
            }
        }
    }

    #[test]
    fn rewritten_zero_count_preserves_the_observations_type_range() {
        let _session = VerificationSession::enter();
        let n = IntegerTerm::from_machine(
            MachineIntegerType::Int32,
            OldMachineTerm::var(Variable(402904)),
        )
        .unwrap();
        let observed =
            |count| IntegerTerm::Add(IntegerTerm::constant_i64(count).into(), n.clone().into());
        let upper = |value: IntegerTerm| {
            Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::LessEqual.written(
                    value.into(),
                    IntegerTerm::constant_i64(i64::from(i32::MAX)).into(),
                ),
                true,
            )
        };
        let lower = |value: IntegerTerm| {
            Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::LessEqual.written(
                    IntegerTerm::constant_i64(i64::from(i32::MIN)).into(),
                    value.into(),
                ),
                true,
            )
        };
        assert!(computes_leaf(&upper(observed(0))));
        assert!(computes_leaf(&lower(observed(0))));
        assert!(!computes_leaf(&upper(observed(1))));
        assert!(!computes_leaf(&lower(observed(-1))));
    }

    #[test]
    fn computation_reads_constants_at_the_comparison_format() {
        for (format, expected) in [
            (MachineIntegerType::Int32, true),
            (MachineIntegerType::UInt32, false),
        ] {
            let condition = StoredConditionTerm::from_written_machine_comparison(
                format,
                CompareRelation::LessThan,
                [
                    &OldMachineTerm::constant(u32::MAX),
                    &OldMachineTerm::constant(0),
                ],
            );
            let _root = condition.root().unwrap().clone();
            assert_eq!(
                literal_value_if_guard(condition.producer_view()),
                Some(expected)
            );
            assert!(computes_leaf(&Proposition::condition_is(
                condition.clone(),
                expected
            )));
            assert!(!computes_leaf(&Proposition::condition_is(
                condition, !expected
            )));
        }
    }

    #[test]
    fn computation_does_not_use_float_reflexivity() {
        let nan = OldMachineTerm::constant(0x7fc00000);
        let goal = Proposition::condition_is(
            crate::kernel::KernelFloatType::Float32.written_predicate(
                &FloatCondition::Comparison {
                    operator: ComparisonOperator::Equal,
                    left: Box::new(nan.clone()),
                    right: Box::new(nan),
                },
            ),
            true,
        );
        assert!(!computes_leaf(&goal));
    }
    #[test]
    fn integer_linear_normalization_matches_independent_bigint_evaluation() {
        use num_bigint::BigInt;
        fn evaluate(term: &IntegerTerm, x: &BigInt, y: &BigInt) -> BigInt {
            match term {
                IntegerTerm::Variable(variable) if *variable == Variable(0) => x.clone(),
                IntegerTerm::Variable(variable) if *variable == Variable(1) => y.clone(),
                IntegerTerm::Constant(value) => value.clone(),
                IntegerTerm::Add(a, b) => evaluate(a, x, y) + evaluate(b, x, y),
                IntegerTerm::Subtract(a, b) => evaluate(a, x, y) - evaluate(b, x, y),
                IntegerTerm::Negate(a) => -evaluate(a, x, y),
                IntegerTerm::Multiply(a, b) => evaluate(a, x, y) * evaluate(b, x, y),
                _ => panic!("unexpected oracle term: {term:?}"),
            }
        }
        let large: BigInt = (BigInt::from(1) << 160) + 1;
        let mut samples: Vec<BigInt> = [-3, -1, 0, 1, 4].into_iter().map(BigInt::from).collect();
        samples.extend([large.clone(), -large]);
        for a in &samples {
            for b in &samples {
                let x = IntegerTerm::Variable(Variable(0));
                let y = IntegerTerm::Variable(Variable(1));
                let left = IntegerTerm::add(
                    IntegerTerm::multiply(
                        IntegerTerm::Constant(a.clone()),
                        IntegerTerm::add(x.clone(), y.clone()),
                    ),
                    IntegerTerm::multiply(IntegerTerm::Constant(b.clone()), x.clone()),
                );
                let right = IntegerTerm::add(
                    IntegerTerm::multiply(IntegerTerm::Constant(a + b), x),
                    IntegerTerm::multiply(IntegerTerm::Constant(a.clone()), y),
                );
                let condition: [SharedIntegerTerm; 2] = [left.clone().into(), right.clone().into()];
                assert_eq!(
                    integer_linear_comparison(
                        IntegerComparisonOperator::Equal,
                        condition.each_ref()
                    ),
                    Some(true)
                );
                for x in &samples {
                    for y in &samples {
                        assert_eq!(evaluate(&left, x, y), evaluate(&right, x, y));
                    }
                }
                let wrong: [SharedIntegerTerm; 2] = [
                    left.into(),
                    IntegerTerm::add(right, IntegerTerm::constant_i64(1)).into(),
                ];
                assert_eq!(
                    integer_linear_comparison(IntegerComparisonOperator::Equal, wrong.each_ref()),
                    Some(false)
                );
            }
        }
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../../scaling_tests/kernel/proof/fact_reasoning/computation/tests.rs");
    }
}
