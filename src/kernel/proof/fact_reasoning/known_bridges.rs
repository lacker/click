//! Root-local observation rules. Each query names its operands and performs
//! a fixed number of exact premise lookups; it never derives an interval.
use crate::kernel::IntegerComparisonOperator as Op;
use crate::kernel::machine_integer::{conversion, identity};
use crate::kernel::*;
use num_bigint::BigInt;
use num_traits::Zero;

fn le(a: IntegerTerm, b: IntegerTerm) -> Proposition {
    Proposition::condition_is(
        crate::kernel::IntegerComparisonOperator::LessEqual.written(a.into(), b.into()),
        true,
    )
}

fn holds(p: &Proposition, available: &impl Fn(&Proposition) -> bool) -> bool {
    available(p) || super::computes_leaf(p)
}

fn comparison_holds(
    condition: impl Into<StoredConditionTerm>,
    truth: bool,
    available: &impl Fn(&Proposition) -> bool,
) -> bool {
    comparison_premise_holds(&Proposition::condition_is(condition, truth), available)
}

fn comparison_premise_holds(
    premise: &Proposition,
    available: &impl Fn(&Proposition) -> bool,
) -> bool {
    use crate::kernel::machine_integer::comparison::structural_comparison_from_integer_operands;
    let Proposition::ConditionIs(..) = premise else {
        return false;
    };
    holds(premise, available)
        || premise
            .written_integer_comparison()
            .and_then(|(op, operands, truth)| {
                structural_comparison_from_integer_operands(op, operands.each_ref(), truth)?
                    .canonical_condition()
            })
            .is_some_and(|(condition, truth)| {
                holds(&Proposition::condition_is(condition, truth), available)
            })
        || super::order_claim_forms(premise)
            .iter()
            .any(|form| form != premise && available(form))
}

/// Compare the result of a retained fold against the same written operand.
/// The reduced comparison names a single premise for the exact-fact lookup.
fn trivial_fold_comparison(condition: BooleanOperandView<'_>) -> Option<StoredConditionTerm> {
    super::computation::map_integer_comparison(condition, |operand| {
        let machine = operand.root().exact_shared_integer_observation()?;
        super::computation::observe_trivial_int32_fold(&machine)
    })
}

fn in_range(
    value: &IntegerTerm,
    format: crate::kernel::primitives::MachineIntegerFormat,
    available: &impl Fn(&Proposition) -> bool,
) -> bool {
    let (min, max) = format.bounds();
    holds(&le(IntegerTerm::Constant(min), value.clone()), available)
        && holds(&le(value.clone(), IntegerTerm::Constant(max)), available)
}

// A native guard is already explicit input. Shared comparisons retain their
// operand DAGs through observation handles; never export a shared guard tree.
fn written_guard(view: BooleanOperandView<'_>) -> Option<StoredConditionTerm> {
    if let Some((format, relation, operands)) = view.comparison() {
        return Some(
            crate::kernel::machine_integer::comparison::condition_for_operand_views(
                format, relation, operands,
            ),
        );
    }
    let BooleanOperandView::Shared(root) = view;
    match root.node() {
        KernelTermNode::BoolLiteral(_) => Some(view.stored_field()),
        // These guards keep their exact scalar or pointer operands.
        KernelTermNode::IntegerCompare { .. }
        | KernelTermNode::PointerEqual(_)
        | KernelTermNode::AddressEqual { .. } => Some(view.stored_field()),
        // Other shared guards need their own explicit logical steps.
        _ => None,
    }
}

fn guard_holds(
    guard: BooleanOperandView<'_>,
    truth: bool,
    available: &impl Fn(&Proposition) -> bool,
) -> bool {
    if guard.variable().is_some()
        && holds(
            &Proposition::condition_is(guard.stored_field(), truth),
            available,
        )
    {
        return true;
    }
    if let Some(condition) = written_guard(guard)
        && holds(&Proposition::condition_is(condition, truth), available)
    {
        return true;
    }
    // Lowering can store a negated native order as its complementary order.
    // Query it using the same retained operands as the conditional guard.
    if let Some((format, relation, operands)) = guard.comparison() {
        let complement = match relation {
            CompareRelation::LessThan => Some(CompareRelation::GreaterEqual),
            CompareRelation::LessEqual => Some(CompareRelation::GreaterThan),
            CompareRelation::GreaterThan => Some(CompareRelation::LessEqual),
            CompareRelation::GreaterEqual => Some(CompareRelation::LessThan),
            CompareRelation::Equal => None,
        };
        if let Some(complement) = complement {
            let condition = crate::kernel::machine_integer::comparison::condition_for_operand_views(
                format, complement, operands,
            );
            if holds(&Proposition::condition_is(condition, !truth), available) {
                return true;
            }
        }
    }
    let Some([left, right]) = guard.algebraic_equality() else {
        return false;
    };
    let equality = Proposition::Equal(
        Term::Algebraic(StoredAlgebraicTerm::from_root(left).expect("algebraic operand")),
        Term::Algebraic(StoredAlgebraicTerm::from_root(right).expect("algebraic operand")),
    );
    let premise = if truth {
        equality
    } else {
        Proposition::Not(Box::new(equality))
    };
    holds(&premise, available)
}

fn integer_arm(
    value: &SharedIntegerTerm,
    other: &SharedIntegerTerm,
    available: &impl Fn(&Proposition) -> bool,
) -> bool {
    if let KernelTermNode::IntegerIf {
        arguments: [guard, then_term, else_term],
    } = value.root().node()
    {
        let same_value = |arm: &KernelTerm| {
            arm == other.root() || SharedIntegerTerm::from_root(arm.clone()) == *other
        };
        let then_matches = same_value(then_term);
        let else_matches = same_value(else_term);
        return (then_matches && else_matches)
            || (then_matches && guard_holds(BooleanOperandView::Shared(guard), true, available))
            || (else_matches && guard_holds(BooleanOperandView::Shared(guard), false, available));
    }
    let Some(machine) = value.root().exact_shared_integer_observation() else {
        return false;
    };
    let Some((condition, arms)) = machine.operand_view().conditional_view() else {
        return false;
    };
    let arms = arms.map(|arm| arm.observe(machine.ty()));
    let other = other.as_ref();
    if arms.iter().all(|arm| arm.as_ref() == Some(other)) {
        return true;
    }
    [(true, &arms[0]), (false, &arms[1])]
        .into_iter()
        .any(|(truth, arm)| arm.as_ref() == Some(other) && guard_holds(condition, truth, available))
}

/// Select a narrow machine arm at its written format. Promoted Integer
/// readings need not preserve a narrow conditional at the comparison root.
fn narrow_machine_arm(
    condition: &StoredConditionTerm,
    available: &impl Fn(&Proposition) -> bool,
) -> bool {
    let Some((format, CompareRelation::Equal, [left, right])) =
        condition.operand_view().comparison()
    else {
        return false;
    };
    if format.format().bits() >= 32 {
        return false;
    }
    for (conditional, other) in [(left, right), (right, left)] {
        let Some((condition, [then_arm, else_arm])) = conditional.conditional_view() else {
            continue;
        };
        let Some(other) = other.observe(format) else {
            continue;
        };
        if [then_arm, else_arm].into_iter().all(|arm| {
            arm.observe(format)
                .is_some_and(|arm| arm.value_read() == other.value_read())
        }) {
            return true;
        }
        for (truth, arm) in [(true, then_arm), (false, else_arm)] {
            if arm
                .observe(format)
                .is_some_and(|arm| arm.value_read() == other.value_read())
                && guard_holds(condition, truth, available)
            {
                return true;
            }
        }
    }
    false
}

fn identity(
    value: &IntegerTerm,
    other: &IntegerTerm,
    available: &impl Fn(&Proposition) -> bool,
) -> bool {
    // Neutral bitwise operands are root-local computation, including source
    // shapes a generic theorem's native substitution has already folded.
    if let IntegerTerm::Machine(machine) = value
        && let Some((ty, op, operands)) = machine.operand_view().binary()
        && ty == machine.ty()
    {
        for [zero, operand] in [operands, [operands[1], operands[0]]] {
            if zero
                .literal()
                .and_then(|n| ty.constant_from_term(&n))
                .is_some_and(|n| n.to_integer().is_zero())
            {
                if op == MachineBinaryOp::BitwiseAnd && other.as_const().is_some_and(Zero::is_zero)
                {
                    return true;
                }
                if op == MachineBinaryOp::BitwiseOr && operand.observe(ty).as_ref() == Some(other) {
                    return true;
                }
            }
        }
    }
    if let Some((ty, exact)) = identity::explicit_mathematical(value)
        && identity::same_exact_value(&exact, other)
        && in_range(other, ty.format(), available)
    {
        return true;
    }
    if let Some((operand, ty)) = conversion::integer_conversion(value)
        && operand.as_ref() == other
        && in_range(other, ty.format(), available)
    {
        return true;
    }
    if let Some(format) = conversion::cast(value, other)
        && in_range(other, format, available)
    {
        return true;
    }
    // A constant left shift is multiplication by 2^k inside its format.
    // The signed operand's nonnegativity remains an explicit guard.
    let IntegerTerm::Machine(machine) = value else {
        return false;
    };
    let Some((ty, MachineBinaryOp::ShiftLeft, [operand, count])) = machine.operand_view().binary()
    else {
        return false;
    };
    if ty.format().bits() != machine.ty().format().bits() {
        return false;
    }
    let ty = machine.ty();
    let Some(count) = crate::kernel::machine_integer::bounds::constant_shift_count(count) else {
        return false;
    };
    if count >= ty.format().bits() {
        return false;
    }
    let Some(operand) = operand.observe(ty) else {
        return false;
    };
    let scale = IntegerTerm::Constant(BigInt::from(1) << count);
    let exact = IntegerTerm::Multiply(operand.clone().into(), scale.clone().into());
    let commuted = IntegerTerm::Multiply(scale.into(), operand.clone().into());
    (other == &exact || other == &commuted)
        && (!ty.format().is_signed()
            || holds(&le(IntegerTerm::constant_i64(0), operand), available))
        && in_range(other, ty.format(), available)
}

/// A word AND with a nonnegative literal mask has this exact Integer range.
pub(crate) fn literal_mask_bounds(observed: &SharedMachineIntegerTerm) -> Option<[Proposition; 2]> {
    let (format, MachineBinaryOp::BitwiseAnd, [left, right]) = observed.operand_view().binary()?
    else {
        return None;
    };
    let ty = observed.ty();
    if format.format().bits() != ty.format().bits() {
        return None;
    }
    let mask = [left, right].into_iter().find_map(|operand| {
        let mask = operand.written_literal()?.constant_at(ty)?.to_integer();
        (mask >= BigInt::zero()).then_some(mask)
    })?;
    let value = IntegerTerm::Machine(observed.clone());
    Some([
        le(IntegerTerm::constant_i64(0), value.clone()),
        le(value, IntegerTerm::constant(mask)),
    ])
}

fn mask_bound(a: &IntegerTerm, b: &IntegerTerm, available: &impl Fn(&Proposition) -> bool) -> bool {
    let (observed, lower) = match (a, b) {
        (IntegerTerm::Constant(zero), IntegerTerm::Machine(value)) if zero.is_zero() => {
            (value, true)
        }
        (IntegerTerm::Machine(value), _) => (value, false),
        _ => return false,
    };
    let Some((ty, MachineBinaryOp::BitwiseAnd, [left, right])) = observed.operand_view().binary()
    else {
        return false;
    };
    if ty.format().bits() != observed.ty().format().bits() {
        return false;
    }
    let ty = observed.ty();
    for (operand, mask) in [(left, right), (right, left)] {
        let Some(mask) = mask
            .literal()
            .and_then(|n| ty.constant_from_term(&n))
            .map(|n| n.to_integer())
        else {
            continue;
        };
        if mask < BigInt::zero() {
            continue;
        }
        if lower || b.as_const() == Some(&mask) {
            return true;
        }
        if let Some(operand) = operand.observe(ty)
            && &operand == b
            && holds(&le(IntegerTerm::constant_i64(0), operand), available)
        {
            return true;
        }
    }
    false
}

fn unsigned_remainder_bound(
    lower: &IntegerTerm,
    upper: &IntegerTerm,
    available: &impl Fn(&Proposition) -> bool,
) -> bool {
    let IntegerTerm::Machine(remainder) = lower else {
        return false;
    };
    let Some((ty, MachineBinaryOp::Remainder, [dividend, divisor])) =
        remainder.operand_view().binary()
    else {
        return false;
    };
    if ty != remainder.ty()
        || ty.format().is_signed()
        || dividend.observe(ty).as_ref() != Some(upper)
    {
        return false;
    }
    let Some(divisor) = divisor.observe(ty) else {
        return false;
    };
    let zero: SharedIntegerTerm = IntegerTerm::constant_i64(0).into();
    let one = IntegerTerm::constant_i64(1).into();
    let divisor: SharedIntegerTerm = divisor.into();
    [
        (Op::Equal.written(divisor.clone(), zero.clone()), false),
        (Op::LessThan.written(zero, divisor.clone()), true),
        (Op::LessEqual.written(one, divisor), true),
    ]
    .into_iter()
    .any(|(guard, truth)| comparison_holds(guard, truth, available))
}

fn signed_division_sign(
    left: &IntegerTerm,
    right: &IntegerTerm,
    available: &impl Fn(&Proposition) -> bool,
) -> bool {
    let (result, nonnegative) = if left.as_const().is_some_and(Zero::is_zero) {
        (right, true)
    } else if right.as_const().is_some_and(Zero::is_zero) {
        (left, false)
    } else {
        return false;
    };
    let (dividend, divisor, quotient, overflow_exclusion) = match result {
        IntegerTerm::TruncatingQuotient(n, d) | IntegerTerm::TruncatingRemainder(n, d) => {
            let quotient = matches!(result, IntegerTerm::TruncatingQuotient(..));
            (n.clone(), d.clone(), quotient, None)
        }
        IntegerTerm::Machine(result) => {
            let Some((
                ty @ (MachineIntegerType::Int32 | MachineIntegerType::Int64),
                op @ (MachineBinaryOp::Divide | MachineBinaryOp::Remainder),
                [n, d],
            )) = result.operand_view().binary()
            else {
                return false;
            };
            if ty != result.ty() {
                return false;
            }
            let (Some(dividend), Some(divisor)) = (n.observe(ty), d.observe(ty)) else {
                return false;
            };
            (
                dividend.into(),
                divisor.into(),
                op == MachineBinaryOp::Divide,
                Some((ty, n, d)),
            )
        }
        _ => return false,
    };
    let zero: SharedIntegerTerm = IntegerTerm::constant_i64(0).into();
    let ordered = |a: &SharedIntegerTerm, b: &SharedIntegerTerm| {
        comparison_holds(Op::LessEqual.written(a.clone(), b.clone()), true, available)
    };
    let strict = |a: &SharedIntegerTerm, b: &SharedIntegerTerm| {
        comparison_holds(Op::LessThan.written(a.clone(), b.clone()), true, available)
    };
    let nonzero = || {
        comparison_holds(
            Op::Equal.written(divisor.clone(), zero.clone()),
            false,
            available,
        )
    };
    let positive = strict(&zero, &divisor)
        || ordered(&IntegerTerm::constant_i64(1).into(), &divisor)
        || (ordered(&zero, &divisor) && nonzero());
    let negative = || {
        strict(&divisor, &zero)
            || ordered(&divisor, &IntegerTerm::constant_i64(-1).into())
            || (ordered(&divisor, &zero) && nonzero())
    };
    let dividend_nonnegative = || ordered(&zero, &dividend) || strict(&zero, &dividend);
    let dividend_nonpositive = || ordered(&dividend, &zero) || strict(&dividend, &zero);
    let has_sign = |nonnegative| {
        if nonnegative {
            dividend_nonnegative()
        } else {
            dividend_nonpositive()
        }
    };
    let checked_domain = || {
        let Some((ty, n, d)) = overflow_exclusion else {
            return true;
        };
        signed_division_overflow_excluded(ty, n, d, available)
    };
    if quotient {
        // Equal signs give a nonnegative quotient. The signed minimum divided
        // by -1 must be excluded separately if neither sign rules it out.
        (positive && has_sign(nonnegative))
            || (has_sign(!nonnegative) && negative() && (!nonnegative || checked_domain()))
    } else {
        // The sign of the remainder depends only on its dividend.
        has_sign(nonnegative)
            && (positive || negative() || nonzero())
            && (nonnegative || positive || checked_domain())
    }
}

fn signed_division_overflow_excluded(
    ty: MachineIntegerType,
    dividend: MachineOperandView<'_>,
    divisor: MachineOperandView<'_>,
    available: &impl Fn(&Proposition) -> bool,
) -> bool {
    let exclusion = Proposition::signed_division_exclusion_views(ty, dividend, divisor);
    holds(&exclusion, available)
        || matches!(&exclusion, Proposition::Or(a, b)
            if holds(a, available) || holds(b, available))
}

/// A defined signed division truncates toward zero in both domains.
fn signed_quotient_observation(
    observed: &IntegerTerm,
    exact: &IntegerTerm,
    available: &impl Fn(&Proposition) -> bool,
) -> bool {
    let (IntegerTerm::Machine(machine), IntegerTerm::TruncatingQuotient(n, d)) = (observed, exact)
    else {
        return false;
    };
    let Some((
        ty @ (MachineIntegerType::Int32 | MachineIntegerType::Int64),
        MachineBinaryOp::Divide,
        [dividend, divisor],
    )) = machine.operand_view().binary()
    else {
        return false;
    };
    ty == machine.ty()
        && dividend.observe(ty).as_ref() == Some(n.as_ref())
        && divisor.observe(ty).as_ref() == Some(d.as_ref())
        && comparison_holds(
            crate::kernel::IntegerComparisonOperator::NotEqual
                .condition(d.as_ref().clone(), IntegerTerm::constant_i64(0)),
            true,
            available,
        )
        && signed_division_overflow_excluded(ty, dividend, divisor, available)
}

fn bool_arm<'a>(
    value: BooleanOperandView<'a>,
    matches_arm: impl Fn(BooleanOperandView<'a>) -> bool,
    available: &impl Fn(&Proposition) -> bool,
) -> bool {
    let Some([guard, then_arm, else_arm]) = value.conditional() else {
        return false;
    };
    [(true, then_arm), (false, else_arm)]
        .into_iter()
        .any(|(truth, arm)| {
            matches_arm(arm)
                && (holds(&guard.truth_claim(truth), available)
                    || guard_holds(guard, truth, available))
        })
}

fn algebraic_arm(
    value: &AlgebraicTerm,
    other: &AlgebraicTerm,
    available: &impl Fn(&Proposition) -> bool,
) -> bool {
    let AlgebraicTermNode::If {
        condition,
        then_term,
        else_term,
    } = &value.node
    else {
        return false;
    };
    value.algebraic_type == other.algebraic_type
        && [(true, then_term), (false, else_term)]
            .into_iter()
            .any(|(polarity, arm)| {
                arm.as_ref() == other
                    && holds(&condition.producer_view().truth_claim(polarity), available)
            })
}

pub(crate) fn is_quotient_remainder_order(goal: &Proposition) -> bool {
    let Proposition::ConditionIs(condition, true) = goal else {
        return false;
    };
    let machine_division = |operand: MachineOperandView<'_>| {
        matches!(
            operand.binary(),
            Some((_, MachineBinaryOp::Divide | MachineBinaryOp::Remainder, _))
        )
    };
    if let Some((Op::LessEqual | Op::GreaterEqual, operands, true)) =
        goal.written_integer_comparison()
    {
        return operands.iter().any(|operand| match operand.as_ref() {
            IntegerTerm::TruncatingQuotient(..) | IntegerTerm::TruncatingRemainder(..) => true,
            IntegerTerm::Machine(term) => machine_division(term.operand_view()),
            _ => false,
        });
    }
    matches!(condition.producer_view().comparison(),
        Some((_, CompareRelation::LessEqual | CompareRelation::GreaterEqual, operands))
            if operands.into_iter().any(machine_division))
}

/// The first range ends where the second starts. Ordering its endpoints
/// makes the element count nonnegative, so even a modular byte count can
/// only shorten the first range. The second range occupies bytes forward
/// from that shared address.
fn adjacent_range_separation(
    first: &MemoryRange,
    second: &MemoryRange,
    available: &impl Fn(&Proposition) -> bool,
) -> bool {
    !first.has_wide_bounds()
        && first.end_pointer() == second.start_pointer()
        && comparison_holds(
            StoredConditionTerm::signed_less_equal(first.start().clone(), first.end().clone()),
            true,
            available,
        )
}

/// An exact signed index equality identifies a cell at the written base
/// in the proposition's own memory state.
pub(in crate::kernel) fn known_initialized_index(
    goal: &Proposition,
    assumptions: &PureFactContext,
) -> bool {
    let Proposition::MemoryReadDefined {
        memory,
        pointer,
        value_type,
        ..
    } = goal
    else {
        return false;
    };
    if !pointer.base.is_local_block() && pointer.base != AddressBase::ExternalArgument {
        return false;
    }
    let base = pointer.object_base();
    let Some(offset) = pointer.offset_from_base(&base) else {
        return false;
    };
    let (terms, displacement) =
        crate::kernel::reasoning::memory_resolution::offset_atoms_and_constant(&offset);
    let [term] = terms.as_slice() else {
        return false;
    };
    let OffsetView::Int32Scaled { index, byte_width } = term.view() else {
        return false;
    };
    let offset =
        crate::kernel::assumptions::exact_signed_constant_view(index.operand_view(), assumptions)
            .and_then(|index| index.checked_mul(byte_width))
            .and_then(|scaled| displacement.checked_add(scaled));
    offset.is_some_and(|offset| {
        let cell = base.with_offset(AddressOffset::add(
            base.offset.clone(),
            AddressOffset::constant(offset),
        ));
        memory.indexed_read_is_defined(&cell, *value_type)
    })
}

/// A declared uint32 has no invalid bit patterns. Its four initialized
/// representation bytes suffice, even when a call reports them as facts.
pub(in crate::kernel) fn known_uint32_from_defined_bytes(
    goal: &Proposition,
    mut contains: impl FnMut(&Proposition) -> bool,
) -> bool {
    let Proposition::MemoryReadDefined {
        at,
        memory,
        pointer,
        value_type: ProgramType::UInt32,
        point,
    } = goal
    else {
        return false;
    };
    memory.is_live_declared_local_uint32(pointer)
        && (0..ProgramType::UInt32.byte_width()).all(|offset| {
            crate::instrumentation::record_deterministic_work(1);
            contains(&Proposition::MemoryReadDefined {
                point: point.clone(),
                at: *at,
                memory: memory.clone(),
                pointer: pointer.offset_by_bytes(offset),
                value_type: ProgramType::UInt8,
            })
        })
}

/// The product's width, operands and bound name each possible guard. The
/// number of sign cases and the number of lookups per case are fixed.
fn signed_product_bound(goal: &Proposition, available: &impl Fn(&Proposition) -> bool) -> bool {
    super::super::arithmetic_special::signed_product_guard_candidates(goal).any(|guards| {
        guards
            .into_iter()
            .all(|guard| comparison_premise_holds(&guard, available))
    })
}

fn exact_float_bound(goal: &Proposition, available: &impl Fn(&Proposition) -> bool) -> bool {
    use super::super::arithmetic_special::{
        adjacent_float_bound_sources, exact_float_bound_source,
    };
    let holds =
        |source| available(&source) || super::order_claim_forms(&source).iter().any(available);
    [false, true]
        .into_iter()
        .filter_map(|strict| exact_float_bound_source(goal, strict))
        .any(holds)
        || adjacent_float_bound_sources(goal)
            .into_iter()
            .flatten()
            .any(holds)
}

/// The count comparisons name their exact inputs. In particular an unsigned
/// bound miss must not query the equality graph for every spelling of the
/// optional signed lower bound.
pub(crate) fn known_shifted_one(goal: &Proposition, exact: &impl Fn(&Proposition) -> bool) -> bool {
    use super::super::arithmetic_special::{shifted_one_bounds, shifted_one_widened_count_bound};

    let holds = |bound: &Proposition| {
        exact(bound)
            || super::computes_leaf(bound)
            || super::order_claim_forms(bound)
                .iter()
                .any(|form| form != bound && exact(form))
    };
    shifted_one_widened_count_bound(goal)
        .as_ref()
        .is_some_and(holds)
        || [false, true].into_iter().any(|signed| {
            shifted_one_bounds(goal, signed).is_some_and(|bounds| bounds.iter().all(holds))
        })
}

pub(crate) fn known_bridge_leaf(
    goal: &Proposition,
    available: &impl Fn(&Proposition) -> bool,
) -> bool {
    crate::instrumentation::record_deterministic_work(1);
    if let Proposition::ConditionIs(condition, truth) = goal {
        let view = condition.producer_view();
        if *truth
            && let Some((IntegerComparisonOperator::Equal, [left, right])) =
                crate::kernel::machine_integer::comparison::written_integer_comparison(view)
            && (integer_arm(&left, &right, available) || integer_arm(&right, &left, available))
        {
            return true;
        }
        if let Some([left, right]) = view.equality() {
            return *truth
                && (bool_arm(left, |arm| arm.syntax_equal(right), available)
                    || bool_arm(right, |arm| arm.syntax_equal(left), available));
        }
        if view.conditional().is_some() {
            return bool_arm(
                view,
                |arm| holds(&arm.truth_claim(*truth), available),
                available,
            );
        }
        if view.call_identity().is_some() {
            return false;
        }
    }
    if let Some(reading) = super::closed_algebraic_if_comparison(goal)
        && holds(&reading, available)
    {
        return true;
    }
    use super::super::arithmetic_special::{
        promoted_right_shift_bound, shift_count_mask_requirements,
    };
    if promoted_right_shift_bound(goal) == Some(true)
        || shift_count_mask_requirements(goal).is_some_and(|bounds| {
            bounds
                .iter()
                .all(|bound| comparison_premise_holds(bound, available))
        })
    {
        return true;
    }
    use super::super::arithmetic_special::{
        finite_integer_conversion, float_finiteness_source, odd_product_nonzero_requirement,
        rounded_integer_float_bound,
    };
    let finite_holds = |premise: &Proposition| {
        holds(premise, available)
            || finite_integer_conversion(premise)
            || float_finiteness_source(premise).is_some_and(|source| holds(&source, available))
    };
    if rounded_integer_float_bound(goal, None)
        || finite_integer_conversion(goal)
        || odd_product_nonzero_requirement(goal)
            .is_some_and(|premise| comparison_premise_holds(&premise, available))
        || float_finiteness_source(goal).is_some_and(|source| holds(&source, available))
        || super::super::arithmetic_special::float_zero_product_premise(goal)
            .as_ref()
            .is_some_and(finite_holds)
        || super::super::arithmetic_special::float_self_operation_bounds(goal).is_some_and(
            |(finite, nonzero)| {
                finite_holds(&finite) && nonzero.as_ref().is_none_or(|fact| holds(fact, available))
            },
        )
        || super::super::arithmetic_special::bitwise_division_disequality(
            goal,
            |condition, truth| comparison_holds(condition, truth, available),
        )
    {
        return true;
    }
    match goal {
        Proposition::ConditionIs(_, true) if exact_float_bound(goal, available) => true,
        Proposition::ConditionIs(condition, true) if narrow_machine_arm(condition, available) => {
            true
        }
        Proposition::ConditionIs(condition, truth)
            if let Some(reduced) =
                super::closed_integer_if_comparison(condition.operand_view())
                && comparison_holds(reduced, *truth, available) =>
        {
            true
        }
        Proposition::ConditionIs(condition, truth)
            if let Some(reduced) = trivial_fold_comparison(condition.operand_view())
                && comparison_holds(reduced, *truth, available) =>
        {
            true
        }
        Proposition::ConditionIs(condition, true)
            if condition.pointer_equality().is_some()
                && let Some(wide) = condition
                    .is_pointer_equality()
                    .then_some(condition)
                    .and_then(pointer_projection_source) =>
        {
            comparison_holds(
                Op::LessEqual.written(
                    wide.into(),
                    IntegerTerm::constant_i64(i64::from(i32::MAX)).into(),
                ),
                true,
                available,
            )
        }
        Proposition::ConditionIs(condition, truth)
            if let Some((MachineIntegerType::Int32, relation, operands)) =
                condition.producer_view().comparison()
                && let Some(reduced) =
                    super::reduce_known_int32_match_comparison(relation, operands) =>
        {
            comparison_holds(reduced, *truth, available)
        }
        Proposition::ResourceSeparate { left, right }
            if matches!(
                (left.as_ref(), right.as_ref()),
                (Resource::Footprint(_), _) | (_, Resource::Footprint(_))
            ) =>
        {
            crate::kernel::region_footprint::separate_members(left, right, |fact| {
                available(fact)
                    || match fact {
                        Proposition::ResourceSeparate { left, right }
                            if let (Resource::Memory(left), Resource::Memory(right)) =
                                (left.as_ref(), right.as_ref()) =>
                        {
                            adjacent_range_separation(left, right, available)
                                || adjacent_range_separation(right, left, available)
                        }
                        _ => false,
                    }
            })
        }
        goal if let Some((Op::Equal, [a, b], true)) = goal.written_integer_comparison() => {
            // Both bridges read a machine observation on their first side,
            // so only then is the other side's native form built.
            // TODO((B) SharedIntegerTerm Deref removal): read the other side
            // from its root once `identity` and `signed_quotient_observation`
            // take shared operands.
            let bridge = |observed: &SharedIntegerTerm, other: &SharedIntegerTerm| {
                let IntegerNode::Machine(machine) = observed.node() else {
                    return false;
                };
                let observed = IntegerTerm::Machine(machine);
                identity(&observed, other.as_ref(), available)
                    || matches!(
                        other.node(),
                        IntegerNode::Binary(KernelIntegerOperator::TruncatingQuotient, ..)
                    ) && signed_quotient_observation(&observed, other.as_ref(), available)
            };
            bridge(&a, &b)
                || bridge(&b, &a)
                || super::super::arithmetic_special::signed_max_shift_identity_count_bound(&a, &b)
                    .is_some_and(|bound| holds(&bound, available))
        }
        goal if let Some((op @ (Op::LessEqual | Op::GreaterEqual), operands, true)) =
            goal.written_integer_comparison() =>
        {
            let [left, right] = operands.each_ref();
            let (a, b) = if op == Op::LessEqual {
                (left, right)
            } else {
                (right, left)
            };
            // The native bridges each need a machine observation or an exact
            // quotient or remainder on one side.
            // TODO((B) SharedIntegerTerm Deref removal): read these operands
            // from their roots once the bridges take shared operands.
            let native_candidate = |side: &SharedIntegerTerm| {
                matches!(
                    side.node(),
                    IntegerNode::Machine(_)
                        | IntegerNode::Binary(
                            KernelIntegerOperator::TruncatingQuotient
                                | KernelIntegerOperator::TruncatingRemainder,
                            ..
                        )
                )
            };
            let product = |side: &SharedIntegerTerm| {
                matches!(
                    side.node(),
                    IntegerNode::Binary(KernelIntegerOperator::Multiply, ..)
                )
            };
            ((native_candidate(a) || native_candidate(b))
                && (mask_bound(a.as_ref(), b.as_ref(), available)
                    || unsigned_remainder_bound(a.as_ref(), b.as_ref(), available)
                    || signed_division_sign(a.as_ref(), b.as_ref(), available)))
                || ((product(a) && b.as_constant().is_some()
                    || product(b) && a.as_constant().is_some())
                    && signed_product_bound(goal, available))
                || crate::kernel::machine_integer::comparison::structural_comparison_from_integer_operands(
                    op, operands.each_ref(), true
                ).and_then(|view| view.nonnegative_division_bound_guards()).is_some_and(|guards|
                    guards.into_iter().all(|guard| holds(&Proposition::condition_is(guard, true), available)))
        }
        Proposition::Equal(Term::Algebraic(a), Term::Algebraic(b)) => {
            algebraic_arm(a.old_form(), b.old_form(), available)
                || algebraic_arm(b.old_form(), a.old_form(), available)
        }
        Proposition::ConditionIs(field, true)
            if let Some((a, b)) = field.written_algebraic_sides() =>
        {
            algebraic_arm(a, b, available) || algebraic_arm(b, a, available)
        }
        _ => crate::kernel::proof::arithmetic_special::finite_float_reflexivity_premise(goal)
            .is_some_and(|premise| holds(&premise, available)),
    }
}

/// Read the full-width source of a signed low-word projection at the same
/// base and stride. A bound on that source gives equality of the offsets.
/// Raw complete pointer comparisons retain their own domain requirements.
pub(crate) fn pointer_projection_source(condition: &StoredConditionTerm) -> Option<IntegerTerm> {
    if !matches!(
        condition.pointer_equality(),
        Some(
            crate::kernel::PointerEquality::Address(_) | crate::kernel::PointerEquality::Offset(_)
        )
    ) {
        return None;
    }
    let (a, b) = condition.pointer_offset_sides()?;
    // A pointer parameter is itself an exact offset in the abstract
    // argument block. Cancel that common prefix before comparing its indices.
    let (a, b) = match (a.view(), b.view()) {
        (OffsetView::Add(base, a), OffsetView::Add(other, b)) if base == other => (a, b),
        _ => (a, b),
    };
    for (narrow, wide) in [(a, b), (b, a)] {
        if let (
            OffsetView::Int32Scaled {
                index: narrow,
                byte_width,
            },
            OffsetView::Int64Scaled {
                index: wide,
                byte_width: wide_width,
                unsigned: true,
            },
        ) = (narrow.view(), wide.view())
            && byte_width == wide_width
            && byte_width > 0
        {
            let mut narrow_view = narrow.operand_view();
            while let Some((
                _,
                MachineIntegerType::Int32 | MachineIntegerType::UInt32,
                MachineIntegerType::Int32 | MachineIntegerType::UInt32,
                inner,
            )) = narrow_view.cast()
            {
                narrow_view = inner;
            }
            if let Some((
                _,
                MachineIntegerType::UInt64,
                MachineIntegerType::Int32 | MachineIntegerType::UInt32,
                source,
            )) = narrow_view.cast()
                && crate::kernel::machine_operand_syntax_cmp(source, wide.operand_view()).is_eq()
            {
                return wide.operand_view().observe(MachineIntegerType::UInt64);
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::machine_integer::{Operation, representation};
    use crate::kernel::proof::PureFactStore;

    fn known(goal: &Proposition, premises: &[Proposition]) -> bool {
        let facts = PureFactStore::from_ordered(premises);
        known_bridge_leaf(goal, &|p| facts.pure_known_available(p))
    }
    fn equality(a: IntegerTerm, b: IntegerTerm) -> Proposition {
        Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal.written(a.into(), b.into()),
            true,
        )
    }
    fn operation(ty: MachineIntegerType, op: Operation) -> Option<(IntegerTerm, IntegerTerm)> {
        let a = OldMachineTerm::var(Variable(995701));
        let b = OldMachineTerm::var(Variable(995702));
        let native =
            representation::operation_word(ty, op, Box::new(a.clone()), Box::new(b.clone()))?;
        Some((
            IntegerTerm::Machine(SharedMachineIntegerTerm::intern(ty, native)),
            op.exact(
                IntegerTerm::from_machine(ty, a)?,
                IntegerTerm::from_machine(ty, b)?,
            ),
        ))
    }
    fn bounds(value: &IntegerTerm, ty: MachineIntegerType) -> [Proposition; 2] {
        let (min, max) = ty.format().bounds();
        [
            le(IntegerTerm::Constant(min), value.clone()),
            le(value.clone(), IntegerTerm::Constant(max)),
        ]
    }

    #[test]
    fn known_signed_quotient_observation_checks_operands_and_domain() {
        let _session = VerificationSession::enter();
        for ty in [MachineIntegerType::Int32, MachineIntegerType::Int64] {
            let x = OldMachineTerm::var(Variable(995701));
            let y = OldMachineTerm::var(Variable(995702));
            let quotient =
                OldMachineTerm::written_binary(ty, MachineBinaryOp::Divide, x.clone(), y.clone());
            let observed = IntegerTerm::from_machine(ty, quotient).unwrap();
            let dividend = IntegerTerm::from_machine(ty, x.clone()).unwrap();
            let divisor = IntegerTerm::from_machine(ty, y.clone()).unwrap();
            let exact = IntegerTerm::truncating_quotient(dividend.clone(), divisor.clone());
            let goal = equality(observed.clone(), exact);
            let premises = [
                Proposition::condition_is(
                    crate::kernel::IntegerComparisonOperator::NotEqual
                        .condition(divisor.clone(), IntegerTerm::constant_i64(0)),
                    true,
                ),
                Proposition::signed_division_exclusion(ty, &x, &y),
            ];
            assert!(known(&goal, &premises), "{ty:?}");
            assert!(!known(&goal, &premises[..1]), "missing overflow guard");
            assert!(!known(&goal, &premises[1..]), "missing nonzero guard");
            let swapped = IntegerTerm::truncating_quotient(divisor, dividend);
            assert!(!known(&equality(observed, swapped), &premises));
        }
    }

    #[test]
    fn defined_local_word_checks_four_exact_bytes_among_unrelated_facts() {
        let _session = VerificationSession::enter();
        let word = SymbolicMemory::local_pointer("word");
        let memory = SymbolicMemory::new().with_declared_scalar_block(
            word.base.clone(),
            4,
            ProgramType::UInt32,
        );
        let defined = |pointer, value_type| Proposition::MemoryReadDefined {
            point: Default::default(),
            at: None,
            memory: memory.clone(),
            pointer,
            value_type,
        };
        let goal = defined(word.clone(), ProgramType::UInt32);
        for count in [0, 16, 256] {
            let mut premises = (0..count)
                .map(|index| defined(Address::symbolic(Variable(index)), ProgramType::UInt8))
                .collect::<Vec<_>>();
            for offset in 0..4 {
                let facts = PureFactStore::from_ordered(&premises);
                assert!(!known_uint32_from_defined_bytes(&goal, |byte| facts.contains(byte)));
                premises.push(defined(word.offset_by_bytes(offset), ProgramType::UInt8));
            }
            let facts = PureFactStore::from_ordered(&premises);
            let mut lookups = 0;
            assert!(known_uint32_from_defined_bytes(&goal, |byte| {
                lookups += 1;
                facts.contains(byte)
            }));
            assert_eq!(lookups, 4);
        }
    }

    #[test]
    fn known_footprint_separation_checks_selected_members() {
        let _session = VerificationSession::enter();
        let cell = |n| {
            Resource::Memory(MemoryRange::new_with_element_width(
                Address::symbolic(Variable(n)),
                0u32.into(),
                1u32.into(),
                4,
            ))
        };
        let separate = |a, b| Proposition::ResourceSeparate {
            left: Box::new(a),
            right: Box::new(b),
        };
        let before = ExecutionState::new();
        let kept = cell(995800);
        let sample = |writes: usize, extra: usize, omit: bool| {
            let members = (0..writes)
                .map(|i| cell(995801 + i as u64))
                .collect::<imbl::Vector<_>>();
            let mut facts = members
                .iter()
                .skip(usize::from(omit))
                .map(|write| separate(write.clone(), kept.clone()))
                .collect::<Vec<_>>();
            facts.extend((0..extra).map(|i| separate(cell(996000 + i as u64), kept.clone())));
            let goal = separate(
                Resource::Footprint(RegionFootprint::sequence(
                    "write".into(),
                    &before,
                    &before,
                    members,
                    true,
                )),
                kept.clone(),
            );
            let facts = PureFactStore::from_ordered(&facts);
            crate::instrumentation::measure_deterministic_work(|| {
                known_bridge_leaf(&goal, &|fact| facts.pure_known_available(fact))
            })
        };
        assert!(sample(0, 0, false).0);
        assert!(!sample(2, 0, false).0);
        let observations =
            [0, 32, 128].map(|extra| [sample(1, extra, false), sample(1, extra, true)]);
        for [success, refusal] in observations {
            assert!(success.0 && !refusal.0);
            assert!(success.1 <= observations[0][0].1 + 16, "{observations:?}");
            assert!(refusal.1 <= observations[0][1].1 + 16, "{observations:?}");
        }
    }

    #[test]
    fn adjacent_footprint_needs_order_and_the_exact_boundary() {
        let _session = VerificationSession::enter();
        let base = Address::symbolic(Variable(997400));
        let endpoint = OldMachineTerm::var(Variable(997401));
        let memory = |base, end| {
            Resource::Memory(MemoryRange::new_with_element_width(
                base,
                0u32.into(),
                end,
                4,
            ))
        };
        let write = memory(base.clone(), endpoint.clone());
        let before = ExecutionState::new();
        let footprint = Resource::Footprint(RegionFootprint::sequence(
            "write".into(),
            &before,
            &before,
            [write].into_iter().collect(),
            true,
        ));
        let boundary = base.offset_by_elements(endpoint.clone(), 4);
        let held = Proposition::condition_is(
            StoredConditionTerm::signed_less_equal(0u32.into(), endpoint),
            true,
        );
        let check = |offset, facts: &PureFactStore| {
            let goal = Proposition::ResourceSeparate {
                left: Box::new(footprint.clone()),
                right: Box::new(memory(
                    boundary.with_offset(AddressOffset::add(
                        boundary.offset.clone(),
                        AddressOffset::constant(offset),
                    )),
                    1u32.into(),
                )),
            };
            crate::instrumentation::measure_deterministic_work(|| {
                known_bridge_leaf(&goal, &|fact| facts.pure_known_available(fact))
            })
        };
        let observations = [0, 32, 128].map(|count| {
            let unrelated = (0..count)
                .map(|i| {
                    Proposition::condition_is(
                        StoredConditionTerm::signed_less_equal(
                            0u32.into(),
                            OldMachineTerm::var(Variable(997500 + i)),
                        ),
                        true,
                    )
                })
                .collect::<Vec<_>>();
            let without_order = PureFactStore::from_ordered(&unrelated);
            let with_order = without_order.with_kernel_checked_fact(held.clone());
            [
                check(0, &with_order),
                check(0, &without_order),
                check(-1, &with_order),
            ]
        });
        for checks in observations {
            assert_eq!(checks.map(|(holds, _)| holds), [true, false, false]);
            // The first miss in a populated index probes the stored comparison
            // spellings. Growing that index from 32 to 128 facts adds no probes.
            for (index, (_, work)) in checks.into_iter().enumerate() {
                let empty_allowance = if index == 1 { 24 } else { 16 };
                assert!(
                    work <= observations[0][index].1 + empty_allowance,
                    "{observations:?}"
                );
                assert!(work <= observations[1][index].1 + 16, "{observations:?}");
            }
        }
    }

    #[test]
    fn known_operation_identities_check_both_exact_operands_and_bounds() {
        let _session = VerificationSession::enter();
        for ty in crate::kernel::machine_integer::FORMATS {
            for op in Operation::ALL {
                let Some((observed, exact)) = operation(ty, op) else {
                    assert!(ty.format().bits() == 128);
                    continue;
                };
                let goal = equality(observed.clone(), exact.clone());
                let bounds = bounds(&exact, ty);
                assert!(known(&goal, &bounds), "{ty:?}, {op:?}");
                assert!(!known(&goal, &bounds[..1]), "missing upper {ty:?}, {op:?}");
                assert!(!known(&goal, &bounds[1..]), "missing lower {ty:?}, {op:?}");
                let wrong = IntegerTerm::Add(exact.into(), IntegerTerm::constant_i64(1).into());
                assert!(!known(
                    &equality(observed, wrong.clone()),
                    &self::bounds(&wrong, ty)
                ));
            }
        }
    }
    #[test]
    fn known_integer_casts_check_the_destination_and_exact_operand() {
        let _session = VerificationSession::enter();
        for ty in crate::kernel::machine_integer::FORMATS {
            let operand = IntegerTerm::var(Variable(995705));
            let observed = IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
                ty,
                OldMachineTerm::IntegerToMachine {
                    value: operand.clone().into(),
                    destination: ty,
                },
            ));
            let goal = equality(observed.clone(), operand.clone());
            let bounds = bounds(&operand, ty);
            assert!(known(&goal, &bounds));
            assert!(!known(&goal, &bounds[..1]));
            assert!(!known(&goal, &bounds[1..]));
            let wrong = IntegerTerm::var(Variable(995706));
            assert!(!known(
                &equality(observed, wrong.clone()),
                &self::bounds(&wrong, ty)
            ));
        }
    }
    #[test]
    fn known_conditional_equations_require_the_chosen_guard() {
        let _session = VerificationSession::enter();
        let guard = crate::kernel::StoredConditionTerm::variable(Variable(995707));
        let a = IntegerTerm::var(Variable(995708));
        let b = IntegerTerm::var(Variable(995709));
        let value = IntegerTerm::If {
            condition: guard.clone(),
            then_term: a.clone().into(),
            else_term: b.clone().into(),
        };
        for (truth, arm, wrong) in [(true, a.clone(), b.clone()), (false, b, a)] {
            let premise = Proposition::condition_is(guard.clone(), truth);
            assert!(known(
                &equality(value.clone(), arm.clone()),
                std::slice::from_ref(&premise)
            ));
            assert!(!known(&equality(value.clone(), wrong), &[premise]));
            assert!(!known(&equality(value.clone(), arm), &[]));
        }
    }
    #[test]
    fn known_identical_conditional_arms_do_constant_work() {
        let _session = VerificationSession::enter();
        let a = IntegerTerm::var(Variable(995708));
        let value = IntegerTerm::If {
            condition: crate::kernel::StoredConditionTerm::variable(Variable(995707)),
            then_term: a.clone().into(),
            else_term: a.clone().into(),
        };
        let goal = equality(value, a.clone());
        let mut expected_work = None;
        for count in [0, 8, 128] {
            let facts = PureFactStore::from_ordered(
                &(0..count)
                    .flat_map(|index| {
                        let other = IntegerTerm::var(Variable(996000 + 2 * index));
                        let unrelated = IntegerTerm::var(Variable(996001 + 2 * index));
                        [
                            equality(a.clone(), other.clone()),
                            equality(other, unrelated),
                        ]
                    })
                    .collect::<Vec<_>>(),
            );
            let (proved, work) = crate::instrumentation::measure_deterministic_work(|| {
                known_bridge_leaf(&goal, &|fact| facts.pure_known_available(fact))
            });
            assert!(proved);
            assert_eq!(work, *expected_work.get_or_insert(work));
        }
    }
    fn native_binary(ty: MachineIntegerType, op: MachineBinaryOp, count: i32) -> IntegerTerm {
        IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
            ty,
            OldMachineTerm::written_binary(
                ty,
                op,
                OldMachineTerm::var(Variable(995710)),
                OldMachineTerm::constant(count as u32),
            ),
        ))
    }
    #[test]
    fn known_shift_and_mask_rules_keep_their_literal_and_sign_guards() {
        let _session = VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let source = IntegerTerm::from_machine(ty, OldMachineTerm::var(Variable(995710))).unwrap();
        for count in [0, 1, 2, 31] {
            let exact = IntegerTerm::Multiply(
                source.clone().into(),
                IntegerTerm::Constant(BigInt::from(1) << count).into(),
            );
            let shifted = native_binary(ty, MachineBinaryOp::ShiftLeft, count);
            let mut premises = bounds(&exact, ty).to_vec();
            assert!(!known(&equality(shifted.clone(), exact.clone()), &premises));
            premises.push(le(IntegerTerm::constant_i64(0), source.clone()));
            assert!(known(&equality(shifted, exact), &premises));
        }
        for count in [-1, 32, 33] {
            let exact =
                IntegerTerm::Multiply(source.clone().into(), IntegerTerm::constant_i64(4).into());
            let mut premises = bounds(&exact, ty).to_vec();
            premises.push(le(IntegerTerm::constant_i64(0), source.clone()));
            assert!(!known(
                &equality(native_binary(ty, MachineBinaryOp::ShiftLeft, count), exact),
                &premises
            ));
        }
        for mask in [0, 1, 255, i32::MAX] {
            let masked = native_binary(ty, MachineBinaryOp::BitwiseAnd, mask);
            assert!(known(
                &le(IntegerTerm::constant_i64(0), masked.clone()),
                &[]
            ));
            assert!(known(
                &le(masked.clone(), IntegerTerm::constant_i64(mask.into())),
                &[]
            ));
            let goal = le(masked, source.clone());
            assert!(!known(&goal, &[]));
            assert!(known(
                &goal,
                &[le(IntegerTerm::constant_i64(0), source.clone())]
            ));
        }
        assert!(!known(
            &le(
                IntegerTerm::constant_i64(0),
                native_binary(ty, MachineBinaryOp::BitwiseAnd, -1)
            ),
            &[]
        ));
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../../scaling_tests/kernel/proof/fact_reasoning/known_bridges.rs");
    }
}
