use super::*;
#[cfg(test)]
use crate::kernel::OverflowOperation;
use crate::kernel::binary_node;
use crate::kernel::binary_term;
use crate::kernel::{CompareRelation, MachineBinaryOp, MachineUnaryOp};
use crate::kernel::{MachineCastSpelling, OldMachineTerm, cast_term};
use crate::kernel::{constant_i64, constant_u32, constant_u64};

enum Word64Equality {
    Constant(bool),
    Null(Box<Address>),
    Alignment(StoredConditionTerm),
    Words(Box<OldMachineTerm>, Box<OldMachineTerm>),
}

fn written_alignment(masked: MachineOperandView<'_>) -> Option<(&Address, u64)> {
    masked.pointer_alignment(MachineOperandView::written_integer_address)
}

pub(in crate::kernel) fn word64_alignment(
    [left, right]: [MachineOperandView<'_>; 2],
) -> Option<(&Address, u64)> {
    let zero = |word: MachineOperandView<'_>| {
        word.uint64_constant() == Some(0) || word.int64_constant() == Some(0)
    };
    let masked = if zero(right) {
        left
    } else if zero(left) {
        right
    } else {
        return None;
    };
    written_alignment(masked)
}

fn distinct_word64_equality(left: OldMachineTerm, right: OldMachineTerm) -> Word64Equality {
    if let (OldMachineTerm::IntegerAddress(pointer, _), other)
    | (other, OldMachineTerm::IntegerAddress(pointer, _)) = (&left, &right)
        && other.uint64_as_const() == Some(0)
    {
        return Word64Equality::Null(pointer.clone());
    }
    if let (Some(a), Some(b)) = (left.bitvector64_as_const(), right.bitvector64_as_const()) {
        return Word64Equality::Constant(a == b);
    }
    if let Some((address, alignment)) =
        word64_alignment([&left, &right].map(MachineOperandView::Old))
    {
        let root = KernelTerm::word64_pointer_alignment(address, alignment);
        return Word64Equality::Alignment(
            StoredConditionTerm::from_root(root).expect("alignment is Boolean"),
        );
    }
    Word64Equality::Words(Box::new(left), Box::new(right))
}

/// The format and operand view of an Integer root that observes a machine
/// word, borrowed from the root: an exact input's own operand view, or the
/// operand's retained conversion leaf, or the operand root itself. No native
/// Integer output is built.
pub(in crate::kernel) fn observed_word_view(
    root: &KernelTerm,
) -> Option<(MachineIntegerType, MachineOperandView<'_>)> {
    let KernelTermNode::MachineObservation { format, operand } = root.node() else {
        return None;
    };
    let view = match operand.node() {
        KernelTermNode::MachineObservationInput {
            observation,
            exact: true,
            ..
        } => observation.operand_view(),
        _ => operand
            .machine_conversion_leaf()
            .map(MachineOperandView::Old)
            .unwrap_or(MachineOperandView::Shared(operand)),
    };
    Some((*format, view))
}

fn is_zero_literal(root: &KernelTerm) -> bool {
    matches!(root.node(), KernelTermNode::IntegerLiteral(n) if n == &0.into())
}

/// `pointer & mask == 0` over Integer roots: the masked side observes a
/// 64-bit word. Read from the roots; no native Integer output is built.
pub(in crate::kernel) fn integer_root_pointer_alignment<'a>(
    [left, right]: [&'a KernelTerm; 2],
) -> Option<(&'a Address, u64)> {
    let word = if is_zero_literal(right) {
        left
    } else if is_zero_literal(left) {
        right
    } else {
        return None;
    };
    let (format, masked) = observed_word_view(word)?;
    if format.format().bits() != 64 {
        return None;
    }
    written_alignment(masked)
}

impl MachineOperandView<'_> {
    /// Read UInt64 using its written spelling, including a selected arm.
    pub(in crate::kernel) fn written_unsigned64_constant(self) -> Option<u64> {
        written_uint64_constant(self)
    }
}

impl StoredConditionTerm {
    /// The two Integer roots of an Integer equality, read without their
    /// native outputs.
    pub(in crate::kernel) fn integer_alignment_sides(&self) -> Option<[&KernelTerm; 2]> {
        let (IntegerComparisonOperator::Equal, roots) =
            crate::kernel::machine_integer::comparison::written_integer_comparison_roots(
                self.producer_view(),
            )?
        else {
            return None;
        };
        roots
            .iter()
            .all(|root| root.ty() == &KernelType::Integer)
            .then_some(roots)
    }

    pub(in crate::kernel) fn as_pointer_alignment(&self) -> Option<(&Address, u64)> {
        if let Some(sides) = self.integer_alignment_sides() {
            return integer_root_pointer_alignment(sides);
        }
        let (MachineIntegerType::Int64, CompareRelation::Equal, operands) =
            self.producer_view().comparison()?
        else {
            return None;
        };
        word64_alignment(operands)
    }

    /// Construct the comparison at its written machine format, including each width's reductions.
    pub(crate) fn machine_compare(
        format: MachineIntegerType,
        relation: CompareRelation,
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> Self {
        use MachineIntegerType as Ty;
        match format {
            Ty::Int8 | Ty::UInt8 | Ty::Int16 | Ty::UInt16 | Ty::Int128 | Ty::UInt128 => {
                Self::shared_machine_comparison(format, relation, left, right)
            }
            Ty::Int32 | Ty::UInt32 => Self::word32_compare(format, relation, left, right),
            Ty::Int64 | Ty::UInt64 if relation == CompareRelation::Equal => {
                Self::int64_equal(left, right)
            }
            Ty::Int64 => Self::signed_word64_order(relation, left, right),
            Ty::UInt64 => Self::unsigned_word64_order(relation, left, right),
        }
    }

    /// Apply the program's written machine comparison and its constructor reductions
    /// to operands that already have a producer.
    pub(in crate::kernel) fn machine_compare_views(
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Self {
        if let [
            MachineOperandView::Old(left),
            MachineOperandView::Old(right),
        ] = operands
        {
            return Self::machine_compare(format, relation, left.clone(), right.clone());
        }
        let arguments =
            operands.map(|operand| KernelTerm::retained_machine_operand(format, operand));
        Self::from_root(KernelTerm::boolean_comparison(format, relation, arguments))
            .expect("machine comparison is Boolean")
    }

    fn signed_word64_order(
        relation: CompareRelation,
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> Self {
        if let Some(value) = int64_signed_order_by_width(&left, &right, |a, b| relation.holds(a, b))
        {
            return Self::constant(value);
        }
        Self::written_word_comparison(MachineIntegerType::Int64, relation, &left, &right)
    }

    /// [`Self::signed_word64_order`] over operand views: a written pair takes
    /// the written constructor; otherwise the same width fold reads the views
    /// and a remaining comparison keeps both roots.
    pub(in crate::kernel) fn signed_word64_order_views(
        relation: CompareRelation,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> Self {
        if let (MachineOperandView::Old(left), MachineOperandView::Old(right)) = (left, right) {
            return Self::signed_word64_order(relation, left.clone(), right.clone());
        }
        if let Some(value) =
            int64_signed_order_by_width_views(left, right, |a, b| relation.holds(a, b))
        {
            return Self::constant(value);
        }
        Self::written_machine_comparison(MachineIntegerType::Int64, relation, [left, right])
    }

    pub(crate) fn int64_signed_less_than(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::signed_word64_order(CompareRelation::LessThan, left, right)
    }

    pub(crate) fn int64_signed_less_equal(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::signed_word64_order(CompareRelation::LessEqual, left, right)
    }

    pub(crate) fn int64_signed_greater_than(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::signed_word64_order(CompareRelation::GreaterThan, left, right)
    }

    pub(crate) fn int64_signed_greater_equal(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::signed_word64_order(CompareRelation::GreaterEqual, left, right)
    }

    pub(super) fn word32_compare(
        format: MachineIntegerType,
        relation: CompareRelation,
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> Self {
        let (left, right) = (left.into_word32(), right.into_word32());
        if format == MachineIntegerType::UInt32
            && relation != CompareRelation::Equal
            && let Some(bound) = &right.written_word32_bits()
            && let Some(truth) = relation.holds_for_unsigned_upper_bound(
                MachineOperandView::Old(&left).unsigned32_upper_bound(),
                constant_u32(*bound),
            )
        {
            return Self::constant(truth);
        }
        if let (Some(a), Some(b)) = (left.as_const(), right.as_const()) {
            return Self::constant(if format == MachineIntegerType::Int32 {
                relation.holds(a as i32, b as i32)
            } else {
                relation.holds(a, b)
            });
        }
        if format == MachineIntegerType::Int32 && relation != CompareRelation::Equal {
            return Self::shared_machine_comparison(format, relation, left, right);
        }
        // The mask and closed-expression rules above have run. Keep any
        // remaining comparison in its written direction and equality format.
        Self::written_word_comparison(format, relation, &left, &right)
    }

    /// `word32_compare` over operand views. Written operands take the written
    /// constructor; a shared operand keeps its root, read at `format`, and
    /// takes the same unsigned-bound and literal folds.
    pub(in crate::kernel) fn word32_compare_views(
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Self {
        let [left, right] = operands;
        if let (MachineOperandView::Old(left), MachineOperandView::Old(right)) = (left, right) {
            return Self::word32_compare(format, relation, left.clone(), right.clone());
        }
        if format == MachineIntegerType::UInt32
            && relation != CompareRelation::Equal
            && let Some(bound) = right.written_word32_bits()
            && let Some(truth) = relation
                .holds_for_unsigned_upper_bound(left.unsigned32_upper_bound(), constant_u32(bound))
        {
            return Self::constant(truth);
        }
        if let (Some(a), Some(b)) = (left.word32_constant(), right.word32_constant()) {
            return Self::constant(if format == MachineIntegerType::Int32 {
                relation.holds(a as i32, b as i32)
            } else {
                relation.holds(a, b)
            });
        }
        let arguments = operands.map(|operand| match operand {
            // `into_word32`: a `uint32` literal names its word's `int32` literal.
            MachineOperandView::Shared(_)
                if let Some((MachineIntegerType::UInt32, bits)) =
                    operand.written_literal_bits() =>
            {
                KernelTerm::from_written_leaf(
                    format,
                    WrittenMachineLeaf::Literal(MachineIntegerType::Int32, bits),
                )
                .expect("a uint32 literal fits int32 bits")
            }
            MachineOperandView::Shared(root) => root.with_machine_observation_type(format),
            MachineOperandView::Old(word) => {
                KernelTerm::written_machine_operand(format, &word.clone().into_word32())
            }
        });
        if format == MachineIntegerType::Int32 && relation != CompareRelation::Equal {
            return Self::from_root(KernelTerm::boolean_comparison(format, relation, arguments))
                .expect("machine comparison is Boolean");
        }
        Self::from_root(KernelTerm::boolean_comparison_raw(
            format, relation, arguments,
        ))
        .expect("machine comparison is Boolean")
    }

    /// The signed C status test used for conditional resource transfer.
    pub(in crate::kernel) fn written_int32_zero_test(status: &OldMachineTerm) -> Self {
        Self::from_written_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            [status, &OldMachineTerm::constant(0)],
        )
    }

    pub(in crate::kernel) fn signed_less_than(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::word32_compare(
            MachineIntegerType::Int32,
            CompareRelation::LessThan,
            left,
            right,
        )
    }

    pub(in crate::kernel) fn signed_less_equal(
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> Self {
        Self::word32_compare(
            MachineIntegerType::Int32,
            CompareRelation::LessEqual,
            left,
            right,
        )
    }

    pub(in crate::kernel) fn signed_greater_than(
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> Self {
        Self::word32_compare(
            MachineIntegerType::Int32,
            CompareRelation::GreaterThan,
            left,
            right,
        )
    }

    pub(in crate::kernel) fn signed_greater_equal(
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> Self {
        Self::word32_compare(
            MachineIntegerType::Int32,
            CompareRelation::GreaterEqual,
            left,
            right,
        )
    }

    pub(in crate::kernel) fn int32_equal(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::word32_compare(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            left,
            right,
        )
    }

    pub(crate) fn uint32_equal(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::word32_compare(
            MachineIntegerType::UInt32,
            CompareRelation::Equal,
            left,
            right,
        )
    }

    pub(crate) fn unsigned_less_than(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::word32_compare(
            MachineIntegerType::UInt32,
            CompareRelation::LessThan,
            left,
            right,
        )
    }

    pub(crate) fn unsigned_less_equal(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::word32_compare(
            MachineIntegerType::UInt32,
            CompareRelation::LessEqual,
            left,
            right,
        )
    }

    pub(crate) fn unsigned_greater_than(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::word32_compare(
            MachineIntegerType::UInt32,
            CompareRelation::GreaterThan,
            left,
            right,
        )
    }

    pub(crate) fn unsigned_greater_equal(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::word32_compare(
            MachineIntegerType::UInt32,
            CompareRelation::GreaterEqual,
            left,
            right,
        )
    }

    /// Logical lowering retains reflexive and bounded comparisons as written.
    /// Other word equalities use the same reductions as the native checker.
    pub(crate) fn logical_word64_equality(
        format: MachineIntegerType,
        left: OldMachineTerm,
        right: OldMachineTerm,
        in_conditional: bool,
    ) -> Self {
        use crate::kernel::machine_integer::comparison::retained_comparison_operands;
        debug_assert_eq!(format.format().bits(), 64);
        let views = [
            MachineOperandView::Old(&left),
            MachineOperandView::Old(&right),
        ];
        let relation = CompareRelation::Equal;
        if let Some(arguments) =
            retained_comparison_operands(format, relation, views, in_conditional)
        {
            return Self::from_root(KernelTerm::boolean_comparison_raw(
                MachineIntegerType::Int64,
                relation,
                arguments,
            ))
            .expect("64-bit word equality");
        }
        let words = if left == right {
            [left, right]
        } else {
            match distinct_word64_equality(left, right) {
                Word64Equality::Constant(value) => return Self::constant(value),
                Word64Equality::Null(address) => {
                    return Self::address_equal(&address, &Address::null());
                }
                Word64Equality::Alignment(condition) => return condition,
                Word64Equality::Words(left, right) => [*left, *right],
            }
        };
        // Equality of 64-bit patterns is filed at Int64 for both signednesses.
        let format = MachineIntegerType::Int64;
        let mut import = KernelTermImport::for_exact_field_inputs();
        let args = words.each_ref().map(|word| import.machine(format, word));
        Self::from_root(KernelTerm::boolean_comparison_raw(
            format,
            CompareRelation::Equal,
            args,
        ))
        .expect("64-bit word equality")
    }
}

// Operands here have already undergone the language's scalar promotions.
// Keep both constant-folding entry points on the shared format semantics.
fn checked_machine_div_rem_const(
    ty: MachineIntegerType,
    left: u128,
    right: u128,
) -> Option<(u128, u128)> {
    let left = MachineIntegerConstant::from_bits(ty.format(), left)?;
    let right = MachineIntegerConstant::from_bits(ty.format(), right)?;
    let (quotient, remainder) = left.truncating_div_rem(right).ok()?;
    Some((quotient.bits(), remainder.bits()))
}

fn checked_signed_divide_const(left: u32, right: u32) -> Option<u32> {
    checked_machine_div_rem_const(MachineIntegerType::Int32, left.into(), right.into())
        .map(|(quotient, _)| quotient as u32)
}

fn checked_signed_remainder_const(left: u32, right: u32) -> Option<u32> {
    checked_machine_div_rem_const(MachineIntegerType::Int32, left.into(), right.into())
        .map(|(_, remainder)| remainder as u32)
}

fn checked_unsigned_divide_const(left: u32, right: u32) -> Option<u32> {
    checked_machine_div_rem_const(MachineIntegerType::UInt32, left.into(), right.into())
        .map(|(quotient, _)| quotient as u32)
}

fn checked_unsigned_remainder_const(left: u32, right: u32) -> Option<u32> {
    checked_machine_div_rem_const(MachineIntegerType::UInt32, left.into(), right.into())
        .map(|(_, remainder)| remainder as u32)
}

fn checked_int64_divide_const(left: i64, right: i64) -> Option<i64> {
    checked_machine_div_rem_const(
        MachineIntegerType::Int64,
        left as u64 as u128,
        right as u64 as u128,
    )
    .map(|(quotient, _)| quotient as i64)
}

fn checked_int64_remainder_const(left: i64, right: i64) -> Option<i64> {
    checked_machine_div_rem_const(
        MachineIntegerType::Int64,
        left as u64 as u128,
        right as u64 as u128,
    )
    .map(|(_, remainder)| remainder as i64)
}

fn checked_uint64_divide_const(left: u64, right: u64) -> Option<u64> {
    checked_machine_div_rem_const(MachineIntegerType::UInt64, left.into(), right.into())
        .map(|(quotient, _)| quotient as u64)
}

fn checked_uint64_remainder_const(left: u64, right: u64) -> Option<u64> {
    checked_machine_div_rem_const(MachineIntegerType::UInt64, left.into(), right.into())
        .map(|(_, remainder)| remainder as u64)
}

impl MachineBinaryOp {
    pub(in crate::kernel) fn is_shift(self) -> bool {
        matches!(self, Self::ShiftLeft | Self::ShiftRight)
    }

    pub(super) fn evaluate_int64(self, left: i64, right: i64) -> Option<i64> {
        match self {
            Self::Add => left.checked_add(right),
            Self::Subtract => left.checked_sub(right),
            Self::Multiply => left.checked_mul(right),
            Self::Divide => checked_int64_divide_const(left, right),
            Self::Remainder => checked_int64_remainder_const(left, right),
            Self::ShiftLeft => checked_int64_shift_left(left, u32::try_from(right).ok()?),
            Self::ShiftRight => left.checked_shr(u32::try_from(right).ok()?),
            Self::BitwiseAnd => Some(left & right),
            Self::BitwiseOr => Some(left | right),
            Self::BitwiseXor => Some(left ^ right),
        }
    }

    pub(super) fn evaluate_uint64(self, left: u64, right: u64) -> Option<u64> {
        match self {
            Self::Add => Some(left.wrapping_add(right)),
            Self::Subtract => Some(left.wrapping_sub(right)),
            Self::Multiply => Some(left.wrapping_mul(right)),
            Self::Divide => checked_uint64_divide_const(left, right),
            Self::Remainder => checked_uint64_remainder_const(left, right),
            Self::ShiftLeft => left.checked_shl(u32::try_from(right).ok()?),
            Self::ShiftRight => left.checked_shr(u32::try_from(right).ok()?),
            Self::BitwiseAnd => Some(left & right),
            Self::BitwiseOr => Some(left | right),
            Self::BitwiseXor => Some(left ^ right),
        }
    }

    /// Narrow ring operations reduce the result modulo the written width.
    pub(crate) fn evaluate_narrow(
        self,
        format: MachineIntegerType,
        left: u128,
        right: u128,
    ) -> Option<u128> {
        let bits = match self {
            Self::Add => left.wrapping_add(right),
            Self::Subtract => left.wrapping_sub(right),
            Self::Multiply => left.wrapping_mul(right),
            Self::BitwiseAnd => left & right,
            Self::BitwiseOr => left | right,
            Self::BitwiseXor => left ^ right,
            Self::ShiftLeft if right < u128::from(format.format().bits()) => left << right,
            _ => return None,
        };
        Some(bits & format.format().mask())
    }

    /// Evaluate two 32-bit word patterns. Signed left-shift overflow is a
    /// separate language obligation; the term itself shifts the word.
    pub(in crate::kernel) fn evaluate_word32(
        self,
        format: MachineIntegerType,
        left: u32,
        right: u32,
    ) -> Option<u32> {
        let signed = format == MachineIntegerType::Int32;
        match self {
            Self::Add => Some(left.wrapping_add(right)),
            Self::Subtract => Some(left.wrapping_sub(right)),
            Self::Multiply => Some(left.wrapping_mul(right)),
            Self::Divide if signed => checked_signed_divide_const(left, right),
            Self::Divide => checked_unsigned_divide_const(left, right),
            Self::Remainder if signed => checked_signed_remainder_const(left, right),
            Self::Remainder => checked_unsigned_remainder_const(left, right),
            Self::ShiftLeft => Some(left.wrapping_shl(checked_shift_count_const(right)?)),
            Self::ShiftRight if signed => checked_arithmetic_shift_right_const(left, right),
            Self::ShiftRight => checked_logical_shift_right_const(left, right),
            Self::BitwiseAnd => Some(left & right),
            Self::BitwiseOr => Some(left | right),
            Self::BitwiseXor => Some(left ^ right),
        }
    }
}

fn checked_shift_count_const(count: u32) -> Option<u32> {
    let count = count as i32;
    (0..32).contains(&count).then_some(count as u32)
}

fn checked_int64_shift_left(left: i64, count: u32) -> Option<i64> {
    if left < 0 || count >= i64::BITS {
        return None;
    }
    i64::try_from(i128::from(left) << count).ok()
}

pub(super) fn checked_signed_shift_left_const(left: u32, right: u32) -> Option<u32> {
    let count = checked_shift_count_const(right)?;
    let left = left as i32;
    if left < 0 {
        return None;
    }
    let shifted = (left as i64) << count;
    (shifted <= i64::from(i32::MAX)).then_some((shifted as i32) as u32)
}

fn checked_arithmetic_shift_right_const(left: u32, right: u32) -> Option<u32> {
    let count = checked_shift_count_const(right)?;
    Some(((left as i32) >> count) as u32)
}

fn checked_logical_shift_right_const(left: u32, right: u32) -> Option<u32> {
    let count = checked_shift_count_const(right)?;
    Some(left >> count)
}

pub(super) fn signed_shift_left_overflows_const(left: u32, right: u32) -> Option<bool> {
    let count = checked_shift_count_const(right)?;
    let left = left as i32;
    if left < 0 {
        return Some(false);
    }
    Some(((left as i64) << count) > i64::from(i32::MAX))
}

/// Whether every sum of an `int64` value in `left` and one in `right` is a
/// representable `int64`. An unknown interval never fits.
pub(in crate::kernel) fn int64_add_interval_fits(
    left: Option<(i64, i64)>,
    right: Option<(i64, i64)>,
) -> bool {
    let (Some((left_lower, left_upper)), Some((right_lower, right_upper))) = (left, right) else {
        return false;
    };
    int64_interval_fits(
        i128::from(left_lower) + i128::from(right_lower),
        i128::from(left_upper) + i128::from(right_upper),
    )
}

/// Whether every difference `left - right` of values in the two intervals is
/// a representable `int64`. An unknown interval never fits.
pub(in crate::kernel) fn int64_subtract_interval_fits(
    left: Option<(i64, i64)>,
    right: Option<(i64, i64)>,
) -> bool {
    let (Some((left_lower, left_upper)), Some((right_lower, right_upper))) = (left, right) else {
        return false;
    };
    int64_interval_fits(
        i128::from(left_lower) - i128::from(right_upper),
        i128::from(left_upper) - i128::from(right_lower),
    )
}

/// Decides a signed `int64` order from its operands' root ranges alone, when
/// every pair of values in those ranges gives the same answer: `cast64(x) >
/// 9223372036854775807` is false for an `int` `x`, as is `t > INT64_MAX` for
/// any `t`. A root without a narrower range has the whole `int64` range.
fn int64_signed_order_by_width(
    left: &OldMachineTerm,
    right: &OldMachineTerm,
    holds: impl Fn(i64, i64) -> bool,
) -> Option<bool> {
    int64_signed_order_by_width_views(
        MachineOperandView::Old(left),
        MachineOperandView::Old(right),
        holds,
    )
}

pub(in crate::kernel) fn int64_signed_order_by_width_views(
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
    holds: impl Fn(i64, i64) -> bool,
) -> Option<bool> {
    let whole = (i64::MIN, i64::MAX);
    let (left_lower, left_upper) = left.int64_width_interval().unwrap_or(whole);
    let (right_lower, right_upper) = right.int64_width_interval().unwrap_or(whole);
    // The order is monotone in each operand, so it holds for every pair iff
    // it holds at the corner least favourable to it, and fails for every
    // pair iff it fails at the most favourable one. For `<` and `<=` the
    // least favourable corner is the left maximum against the right minimum.
    let (worst, best) = if holds(i64::MIN, i64::MAX) {
        (
            holds(left_upper, right_lower),
            holds(left_lower, right_upper),
        )
    } else {
        (
            holds(left_lower, right_upper),
            holds(left_upper, right_lower),
        )
    };
    if worst {
        Some(true)
    } else if !best {
        Some(false)
    } else {
        None
    }
}

fn int64_interval_fits(lower: i128, upper: i128) -> bool {
    lower >= i128::from(i64::MIN) && upper <= i128::from(i64::MAX)
}

impl OldMachineTerm {
    /// Carry a typed literal through a native word field.
    pub(crate) fn literal_word(format: MachineIntegerType, bits: u128) -> Self {
        let root = KernelTerm::written_machine_literal(format, bits);
        Self::RetainedLiteral(SharedMachineLeaf(root))
    }

    pub fn constant(bits: u32) -> Self {
        Self::literal_word(MachineIntegerType::Int32, bits.into())
    }

    pub fn uint32_constant(bits: u32) -> Self {
        Self::literal_word(MachineIntegerType::UInt32, bits.into())
    }

    pub fn int64_constant(value: i64) -> Self {
        Self::literal_word(MachineIntegerType::Int64, value as u64 as u128)
    }

    pub fn uint64_constant(value: u64) -> Self {
        Self::literal_word(MachineIntegerType::UInt64, value.into())
    }

    pub fn machine_constant(value: MachineIntegerConstant) -> Self {
        Self::literal_word(MachineIntegerType::of_format(value.format()), value.bits())
    }

    /// A root constant as a checked [`MachineIntegerConstant`] of its
    /// format, if this term is one. One match on the root; it charges no
    /// work, as matching the constant's node does not.
    pub(crate) fn as_machine_constant(&self) -> Option<MachineIntegerConstant> {
        let WrittenMachineLeaf::Literal(format, bits) =
            MachineOperandView::from(self).written_leaf()?
        else {
            return None;
        };
        (bits <= format.format().mask())
            .then(|| MachineIntegerConstant::from_term_bits(format.format(), bits))
    }
}

mod folded_roots;

/// The bits of a 32-bit literal root, either spelling.
#[cfg_attr(not(test), allow(dead_code))] // First root-operand caller removes this.
fn word32(root: &KernelTerm) -> Option<u32> {
    MachineOperandView::Shared(root).written_word32()
}

/// The operands of `root` when it is the operator `op` at the 32-bit `format`.
#[cfg_attr(not(test), allow(dead_code))] // First root-operand caller removes this.
fn operator32(
    root: &KernelTerm,
    format: MachineIntegerType,
    op: MachineBinaryOp,
) -> Option<&[KernelTerm; 2]> {
    match root.node() {
        KernelTermNode::MachineBinary {
            format: found,
            operator,
            arguments,
        } if *found == format && *operator == op => Some(arguments),
        _ => None,
    }
}

/// The written-operand identity the old operator folds compare by.
#[cfg_attr(not(test), allow(dead_code))] // First root-operand caller removes this.
fn same_operand(left: &KernelTerm, right: &KernelTerm) -> bool {
    left == right
        || crate::kernel::execution_value::storage_keys::ScalarStorageKey::written_arithmetic_child(
            left,
        ) == crate::kernel::execution_value::storage_keys::ScalarStorageKey::written_arithmetic_child(
            right,
        )
}

impl KernelTerm {
    /// `left + right` at the 32-bit `format` over operand views, with the
    /// folds of `OldMachineTerm::add_at`: constants, `x + 0`, and the
    /// cancellations `x + (y - x)`, `(y - x) + x` and `(0 - x) + (x + y)` with
    /// their mirrors, matching operators of `format` only.
    #[cfg_attr(not(test), allow(dead_code))] // First root-operand caller removes this.
    pub(in crate::kernel) fn machine_add_folded32(
        format: MachineIntegerType,
        operands: [MachineOperandView<'_>; 2],
    ) -> Self {
        let [left, right] = operands.map(|operand| folded_roots::operand32(format, operand));
        if let (Some(a), Some(b)) = (word32(&left), word32(&right)) {
            return Self::machine_word(format, u128::from(a.wrapping_add(b)));
        }
        if let Some([base, subtrahend]) = operator32(&right, format, MachineBinaryOp::Subtract)
            && same_operand(subtrahend, &left)
        {
            return base.clone();
        }
        if let Some([base, subtrahend]) = operator32(&left, format, MachineBinaryOp::Subtract)
            && same_operand(subtrahend, &right)
        {
            return base.clone();
        }
        for (negation, sum) in [(&left, &right), (&right, &left)] {
            if let (Some([zero, subtrahend]), Some([first, second])) = (
                operator32(negation, format, MachineBinaryOp::Subtract),
                operator32(sum, format, MachineBinaryOp::Add),
            ) && word32(zero) == Some(0)
            {
                if same_operand(subtrahend, first) {
                    return second.clone();
                }
                if same_operand(subtrahend, second) {
                    return first.clone();
                }
            }
        }
        if word32(&right) == Some(0) {
            return left;
        }
        if word32(&left) == Some(0) {
            return right;
        }
        Self::machine_binary_shared(format, MachineBinaryOp::Add, [left, right])
    }

    /// `left - right` at the 32-bit `format` over operand views, with the
    /// folds of `OldMachineTerm::subtract_at`: constants, `x - 0`, `x - x`,
    /// and the cancellation of a shared addend of two sums or of a sum and
    /// one of its addends, matching operators of `format` only.
    #[cfg_attr(not(test), allow(dead_code))] // First root-operand caller removes this.
    pub(in crate::kernel) fn machine_subtract_folded32(
        format: MachineIntegerType,
        operands: [MachineOperandView<'_>; 2],
    ) -> Self {
        let [left, right] = operands.map(|operand| folded_roots::operand32(format, operand));
        Self::subtract_folded32_roots(format, left, right)
    }

    #[cfg_attr(not(test), allow(dead_code))] // First root-operand caller removes this.
    fn subtract_folded32_roots(format: MachineIntegerType, left: Self, right: Self) -> Self {
        let zero = || Self::machine_word(format, 0);
        if let (Some(a), Some(b)) = (word32(&left), word32(&right)) {
            return Self::machine_word(format, u128::from(a.wrapping_sub(b)));
        }
        if word32(&right) == Some(0) {
            return left;
        }
        if same_operand(&left, &right) {
            return zero();
        }
        if let (Some([left_base, left_addend]), Some([right_base, right_addend])) = (
            operator32(&left, format, MachineBinaryOp::Add),
            operator32(&right, format, MachineBinaryOp::Add),
        ) {
            for (a, remainder_left) in [(left_base, left_addend), (left_addend, left_base)] {
                for (b, remainder_right) in [(right_base, right_addend), (right_addend, right_base)]
                {
                    if same_operand(a, b) {
                        return Self::subtract_folded32_roots(
                            format,
                            remainder_left.clone(),
                            remainder_right.clone(),
                        );
                    }
                }
            }
        }
        if let Some([left_base, left_addend]) = operator32(&left, format, MachineBinaryOp::Add) {
            if same_operand(left_base, &right) {
                return left_addend.clone();
            }
            if same_operand(left_addend, &right) {
                return left_base.clone();
            }
        }
        if let Some([right_base, right_addend]) = operator32(&right, format, MachineBinaryOp::Add) {
            if same_operand(right_base, &left) {
                return Self::subtract_folded32_roots(format, zero(), right_addend.clone());
            }
            if same_operand(right_addend, &left) {
                return Self::subtract_folded32_roots(format, zero(), right_base.clone());
            }
        }
        Self::machine_binary_shared(format, MachineBinaryOp::Subtract, [left, right])
    }

    /// `left * right` at the 32-bit `format` over operand views, with the
    /// folds of `OldMachineTerm::multiply_at`: constants, `x * 1` and
    /// `x * 0`. An unfolded product keeps each operand's written root.
    pub(in crate::kernel) fn machine_multiply_folded32(
        format: MachineIntegerType,
        operands: [MachineOperandView<'_>; 2],
    ) -> Self {
        debug_assert!(matches!(
            format,
            MachineIntegerType::Int32 | MachineIntegerType::UInt32
        ));
        let constant = |bits: u32| Self::machine_word(format, u128::from(bits));
        let [left, right] = operands;
        match (left.written_word32(), right.written_word32()) {
            (Some(left), Some(right)) => constant(left.wrapping_mul(right)),
            (_, Some(1)) => folded_roots::operand32(format, left),
            (Some(1), _) => folded_roots::operand32(format, right),
            (_, Some(0)) | (Some(0), _) => constant(0),
            _ => Self::machine_binary_shared(
                format,
                MachineBinaryOp::Multiply,
                operands.map(|operand| folded_roots::operand32(format, operand)),
            ),
        }
    }
}

impl OldMachineTerm {
    /// Keep pointer-to-integer casts canonical when checked rewriting turns
    /// a symbolic pointer into null, just as C cast evaluation does.
    #[cfg(test)]
    pub(crate) fn integer_address(pointer: Address) -> Self {
        if let Some(bits) = pointer.integer_address_bits() {
            return bits.clone();
        }
        Self::object_pointer_address(pointer, None)
    }

    #[cfg(test)]
    pub(crate) fn object_pointer_address(
        pointer: Address,
        class: Option<crate::kernel::effective_type::CAccessClass>,
    ) -> Self {
        crate::kernel::KernelTerm::written_object_pointer_word(
            MachineIntegerType::UInt64,
            &pointer,
            class,
        )
    }

    pub(crate) fn address_pointer(&self) -> Option<&Address> {
        match self {
            Self::IntegerAddress(pointer, _) => Some(pointer),
            _ => None,
        }
    }

    #[cfg(test)]
    /// The range an `int64` term has from its own root constructor alone: a
    /// constant is itself, and a value widened from a 32-bit source lies in
    /// that source type's range. This inspects only the root, never
    /// assumptions or subterms, so a constructor may call it for free.
    pub(in crate::kernel) fn int64_width_interval(&self) -> Option<(i64, i64)> {
        crate::kernel::MachineOperandView::Old(self).int64_width_interval()
    }

    pub(crate) fn opaque_conversion(name: impl Into<String>, value: Self) -> Self {
        Self::rebuild_pure_application(name.into(), vec![value])
    }

    pub(crate) fn float32_as_const(&self) -> Option<u32> {
        float32_bits_as_const(self)
    }

    pub(crate) fn float64_as_const(&self) -> Option<u64> {
        float64_bits_as_const(self)
    }

    pub fn var(var: Variable) -> Self {
        let root = KernelTerm::variable(KernelType::Program(ProgramType::Int32), var);
        Self::RetainedVariable(RetainedMachineVariable(root))
    }

    pub(crate) fn as_const(&self) -> Option<u32> {
        match self {
            Self::SharedLeaf(_) => None,
            Self::Cast {
                spelling: MachineCastSpelling::Generic,
                ..
            }
            | Self::BoolCast { .. } => None,

            Self::RetainedLiteral(_) => MachineOperandView::from(self).written_word32(),

            Self::FloatArithmetic(_) => None,

            Self::RetainedVariable(_)
            | Self::MemoryLoad(_, _, _)
            | Self::IntegerAddress(_, _)
            | Self::IntegerToMachine { .. }
            | Self::PureFunctionApplication { .. }
            | Self::ClickFunctionApplication { .. }
            | Self::PureApplicationCount(_)
            | Self::AlgebraicMatch { .. }
            | cast_term!(Int64From32, _)
            | cast_term!(Int64FromUInt32, _)
            | cast_term!(UInt64From32, _)
            | cast_term!(UInt32From64, _)
            | cast_term!(UInt64FromInt32, _)
            | cast_term!(UInt64FromInt64, _)
            | crate::kernel::binary_wide_term!(..) => None,
            Self::RetainedBinary {
                format: format @ (MachineIntegerType::Int32 | MachineIntegerType::UInt32),
                op,
                left,
                right,
            } => op.evaluate_word32(
                *format,
                left.root().written_arithmetic_reading()?.word32()?,
                right.root().written_arithmetic_reading()?.word32()?,
            ),

            Self::RetainedUnary(unary) => {
                let (format, _, operand) = unary.parts();
                (format.format().bits() == 32)
                    .then(|| operand.written_arithmetic_reading()?.word32().map(|v| !v))
                    .flatten()
            }
            Self::If {
                condition,
                then_term,
                else_term,
            } => match condition.producer_view().constant() {
                Some(true) => then_term.as_const(),
                Some(false) => else_term.as_const(),
                _ => None,
            },
            Self::RangeFold { .. } => None,
        }
    }

    pub(in crate::kernel) fn add_const_base(&self, value: u32) -> Option<Self> {
        let binary_term!(Int32, Add, left, right) = self else {
            return None;
        };
        [(right, left), (left, right)]
            .into_iter()
            .find_map(|(literal, base)| {
                (MachineOperandView::Shared(literal.root()).written_literal_bits()
                    == Some((MachineIntegerType::Int32, u128::from(value))))
                .then(|| base.written().clone())
            })
    }

    pub(in crate::kernel) fn add_const_parts(&self) -> Option<(Self, u32)> {
        let binary_term!(Int32, Add, left, right) = self else {
            return None;
        };
        [(right, left), (left, right)]
            .into_iter()
            .find_map(|(literal, base)| {
                let (MachineIntegerType::Int32, bits) =
                    MachineOperandView::Shared(literal.root()).written_literal_bits()?
                else {
                    return None;
                };
                Some((base.written().clone(), constant_u32(bits)))
            })
    }

    /// `left + right` at `int32`, folded (`Self::add_at`).
    pub(crate) fn add(left: Self, right: Self) -> Self {
        Self::add_at(MachineIntegerType::Int32, left, right)
    }

    /// An operand of a 32-bit operator at `format`: its word (σ and a narrow
    /// widening name their operand's word, rules K1 and K8), with a root
    /// constant in `format` (`design/machine-integers.md`, "Every
    /// format its own nodes").
    pub(crate) fn operand32(format: MachineIntegerType, term: Self) -> Self {
        match (format, term.into_word32()) {
            (MachineIntegerType::UInt32, literal_word)
                if let Some((crate::kernel::MachineIntegerType::Int32, value)) =
                    literal_word.written_literal_bits() =>
            {
                Self::uint32_constant(constant_u32(value))
            }
            (_, word) => word,
        }
    }

    /// `self` with a root 32-bit constant spelled in `format`; any other
    /// term unchanged.
    pub(crate) fn constant_in32(self, format: MachineIntegerType) -> Self {
        use MachineIntegerType::{Int32, UInt32};
        match self.written_literal_bits() {
            Some((Int32, bits)) if format == UInt32 => Self::uint32_constant(bits as u32),
            Some((UInt32, bits)) if format != UInt32 => Self::constant(bits as u32),
            _ => self,
        }
    }

    /// The constant `value` in `format`'s spelling.
    pub(crate) fn constant_at32(format: MachineIntegerType, value: u32) -> Self {
        match format {
            MachineIntegerType::UInt32 => Self::uint32_constant(value),
            _ => Self::constant(value),
        }
    }

    /// The bits of a root 32-bit constant, either spelling.
    fn word_constant(&self) -> Option<u32> {
        MachineOperandView::from(self).written_word32()
    }

    /// The 32-bit operator node `left op right` at `format`, unfolded.
    fn node32(format: MachineIntegerType, op: MachineBinaryOp, left: Self, right: Self) -> Self {
        Self::written_binary(format, op, left, right)
    }

    fn operands_at32(
        &self,
        format: MachineIntegerType,
        operator: MachineBinaryOp,
    ) -> Option<(
        &kernel_term::StoredBinaryOperand,
        &kernel_term::StoredBinaryOperand,
    )> {
        match self {
            Self::RetainedBinary {
                op,
                format: found,
                left,
                right,
            } if matches!(
                format,
                MachineIntegerType::Int32 | MachineIntegerType::UInt32
            ) && *found == format
                && *op == operator =>
            {
                Some((left, right))
            }
            _ => None,
        }
    }

    /// `left + right` at the 32-bit `format`, folded: constants, `x + 0`,
    /// and the cancellations `x + (y - x)`, `(y - x) + x`, `(0 - x) + (x + y)`
    /// and their mirrors, matching operands of `format` only.
    pub(crate) fn add_at(format: MachineIntegerType, left: Self, right: Self) -> Self {
        let (left, right) = (
            Self::operand32(format, left),
            Self::operand32(format, right),
        );
        if let (Some(left), Some(right)) = (left.word_constant(), right.word_constant()) {
            return Self::constant_at32(format, left.wrapping_add(right));
        }
        if let Some((base, subtrahend)) = right.operands_at32(format, MachineBinaryOp::Subtract)
            && subtrahend.key().matches_native(&left)
        {
            return base.written().clone();
        }
        if let Some((base, subtrahend)) = left.operands_at32(format, MachineBinaryOp::Subtract)
            && subtrahend.key().matches_native(&right)
        {
            return base.written().clone();
        }
        for (negation, sum) in [(&left, &right), (&right, &left)] {
            if let (Some((zero, subtrahend)), Some((first, second))) = (
                negation.operands_at32(format, MachineBinaryOp::Subtract),
                sum.operands_at32(format, MachineBinaryOp::Add),
            ) && MachineOperandView::Shared(zero.root()).written_word32() == Some(0)
            {
                if subtrahend == first {
                    return second.written().clone();
                }
                if subtrahend == second {
                    return first.written().clone();
                }
            }
        }
        if right.word_constant() == Some(0) {
            return left;
        }
        if left.word_constant() == Some(0) {
            return right;
        }
        Self::node32(format, MachineBinaryOp::Add, left, right)
    }

    /// `left - right` at `int32`, folded (`Self::subtract_at`).
    pub(in crate::kernel) fn subtract(left: Self, right: Self) -> Self {
        Self::subtract_at(MachineIntegerType::Int32, left, right)
    }

    /// `left - right` at the 32-bit `format`, folded: constants, `x - 0`,
    /// `x - x`, and the cancellation of a shared addend of two sums or of a
    /// sum and one of its addends, matching operands of `format` only.
    pub(crate) fn subtract_at(format: MachineIntegerType, left: Self, right: Self) -> Self {
        let (left, right) = (
            Self::operand32(format, left),
            Self::operand32(format, right),
        );
        if let (Some(left), Some(right)) = (left.word_constant(), right.word_constant()) {
            return Self::constant_at32(format, left.wrapping_sub(right));
        }
        if right.word_constant() == Some(0) {
            return left;
        }
        if left == right {
            return Self::constant_at32(format, 0);
        }
        let zero = || Self::constant_at32(format, 0);
        if let (Some((left_base, left_addend)), Some((right_base, right_addend))) = (
            left.operands_at32(format, MachineBinaryOp::Add),
            right.operands_at32(format, MachineBinaryOp::Add),
        ) {
            for (a, remainder_left) in [(left_base, left_addend), (left_addend, left_base)] {
                for (b, remainder_right) in [(right_base, right_addend), (right_addend, right_base)]
                {
                    if a == b {
                        return Self::subtract_at(
                            format,
                            remainder_left.written().clone(),
                            remainder_right.written().clone(),
                        );
                    }
                }
            }
        }
        if let Some((left_base, left_addend)) = left.operands_at32(format, MachineBinaryOp::Add) {
            if left_base.key().matches_native(&right) {
                return left_addend.written().clone();
            }
            if left_addend.key().matches_native(&right) {
                return left_base.written().clone();
            }
        }
        if let Some((right_base, right_addend)) = right.operands_at32(format, MachineBinaryOp::Add)
        {
            if right_base.key().matches_native(&left) {
                return Self::subtract_at(format, zero(), right_addend.written().clone());
            }
            if right_addend.key().matches_native(&left) {
                return Self::subtract_at(format, zero(), right_base.written().clone());
            }
        }
        Self::node32(format, MachineBinaryOp::Subtract, left, right)
    }

    /// `left * right` at `int32`, folded (`Self::multiply_at`).
    pub(crate) fn multiply(left: Self, right: Self) -> Self {
        Self::multiply_at(MachineIntegerType::Int32, left, right)
    }

    /// `left * right` at the 32-bit `format`, folded: constants, `x * 1`
    /// and `x * 0`.
    pub(crate) fn multiply_at(format: MachineIntegerType, left: Self, right: Self) -> Self {
        let (left, right) = (
            Self::operand32(format, left),
            Self::operand32(format, right),
        );
        match (left.word_constant(), right.word_constant()) {
            (Some(left), Some(right)) => Self::constant_at32(format, left.wrapping_mul(right)),
            (_, Some(1)) => left,
            (Some(1), _) => right,
            (_, Some(0)) | (Some(0), _) => Self::constant_at32(format, 0),
            _ => Self::node32(format, MachineBinaryOp::Multiply, left, right),
        }
    }

    pub(in crate::kernel) fn divide(left: Self, right: Self) -> Self {
        let (left, right) = (left.into_word32(), right.into_word32());
        match (left.word_constant(), right.word_constant()) {
            (Some(left_bits), Some(right_bits)) => {
                match checked_signed_divide_const(left_bits, right_bits) {
                    Some(value) => Self::constant(value),
                    None => binary_node!(
                        Int32,
                        Divide,
                        Self::constant(left_bits),
                        Self::constant(right_bits),
                    ),
                }
            }
            (_, Some(1)) => left,
            _ => binary_node!(Int32, Divide, left, right),
        }
    }

    pub(crate) fn unsigned_divide(left: Self, right: Self) -> Self {
        let format = MachineIntegerType::UInt32;
        let (left, right) = (
            Self::operand32(format, left),
            Self::operand32(format, right),
        );
        match (left.word_constant(), right.word_constant()) {
            (Some(left_bits), Some(right_bits)) => {
                match checked_unsigned_divide_const(left_bits, right_bits) {
                    Some(value) => Self::constant_at32(format, value),
                    None => Self::node32(format, MachineBinaryOp::Divide, left, right),
                }
            }
            (_, Some(1)) => left,
            _ => Self::node32(format, MachineBinaryOp::Divide, left, right),
        }
    }

    pub(in crate::kernel) fn remainder(left: Self, right: Self) -> Self {
        let (left, right) = (left.into_word32(), right.into_word32());
        match (left.word_constant(), right.word_constant()) {
            (Some(left_bits), Some(right_bits)) => {
                match checked_signed_remainder_const(left_bits, right_bits) {
                    Some(value) => Self::constant(value),
                    None => binary_node!(
                        Int32,
                        Remainder,
                        Self::constant(left_bits),
                        Self::constant(right_bits),
                    ),
                }
            }
            _ => binary_node!(Int32, Remainder, left, right),
        }
    }

    pub(crate) fn unsigned_remainder(left: Self, right: Self) -> Self {
        let format = MachineIntegerType::UInt32;
        let (left, right) = (
            Self::operand32(format, left),
            Self::operand32(format, right),
        );
        match (left.word_constant(), right.word_constant()) {
            (Some(left_bits), Some(right_bits)) => {
                match checked_unsigned_remainder_const(left_bits, right_bits) {
                    Some(value) => Self::constant_at32(format, value),
                    None => Self::node32(format, MachineBinaryOp::Remainder, left, right),
                }
            }
            _ => Self::node32(format, MachineBinaryOp::Remainder, left, right),
        }
    }

    pub(in crate::kernel) fn shift_left(left: Self, right: Self) -> Self {
        let (left, right) = (left.into_word32(), right.into_word32());
        match (left.word_constant(), right.word_constant()) {
            (Some(left_bits), Some(right_bits)) => {
                match checked_signed_shift_left_const(left_bits, right_bits) {
                    Some(value) => Self::constant(value),
                    None => binary_node!(
                        Int32,
                        ShiftLeft,
                        Self::constant(left_bits),
                        Self::constant(right_bits),
                    ),
                }
            }
            _ => binary_node!(Int32, ShiftLeft, left, right),
        }
    }

    pub(in crate::kernel) fn unsigned_shift_left(left: Self, right: Self) -> Self {
        let (left, right) = (left.into_word32(), right.into_word32());
        match (left.word_constant(), right.word_constant()) {
            (Some(left_bits), Some(right_bits)) => match checked_shift_count_const(right_bits) {
                Some(count) => Self::constant(left_bits.wrapping_shl(count)),
                None => binary_node!(
                    Int32,
                    ShiftLeft,
                    Self::constant(left_bits),
                    Self::constant(right_bits),
                ),
            },
            (_, Some(0)) => left,
            _ => binary_node!(Int32, ShiftLeft, left, right),
        }
    }

    pub(in crate::kernel) fn arithmetic_shift_right(left: Self, right: Self) -> Self {
        let (left, right) = (left.into_word32(), right.into_word32());
        match (left.word_constant(), right.word_constant()) {
            (Some(left_bits), Some(right_bits)) => {
                match checked_arithmetic_shift_right_const(left_bits, right_bits) {
                    Some(value) => Self::constant(value),
                    None => binary_node!(
                        Int32,
                        ShiftRight,
                        Self::constant(left_bits),
                        Self::constant(right_bits),
                    ),
                }
            }
            (_, Some(0)) => left,
            _ => binary_node!(Int32, ShiftRight, left, right),
        }
    }

    pub(crate) fn logical_shift_right(left: Self, right: Self) -> Self {
        let format = MachineIntegerType::UInt32;
        let (left, right) = (
            Self::operand32(format, left),
            Self::operand32(format, right),
        );
        match (left.word_constant(), right.word_constant()) {
            (Some(left_bits), Some(right_bits)) => {
                match checked_logical_shift_right_const(left_bits, right_bits) {
                    Some(value) => Self::constant_at32(format, value),
                    None => Self::node32(format, MachineBinaryOp::ShiftRight, left, right),
                }
            }
            (_, Some(0)) => left,
            _ => Self::node32(format, MachineBinaryOp::ShiftRight, left, right),
        }
    }

    pub(in crate::kernel) fn bitwise_and(left: Self, right: Self) -> Self {
        Self::bitwise_and_at(MachineIntegerType::Int32, left, right)
    }

    /// `left & right` at the 32-bit `format`, folded.
    pub(crate) fn bitwise_and_at(format: MachineIntegerType, left: Self, right: Self) -> Self {
        let (left, right) = (
            Self::operand32(format, left),
            Self::operand32(format, right),
        );
        match (left.word_constant(), right.word_constant()) {
            (Some(left), Some(right)) => Self::constant_at32(format, left & right),
            (_, Some(u32::MAX)) => left,
            (Some(u32::MAX), _) => right,
            (_, Some(0)) | (Some(0), _) => Self::constant_at32(format, 0),
            _ if left == right => left,
            _ => Self::node32(format, MachineBinaryOp::BitwiseAnd, left, right),
        }
    }

    pub(in crate::kernel) fn bitwise_or(left: Self, right: Self) -> Self {
        Self::bitwise_or_at(MachineIntegerType::Int32, left, right)
    }

    /// `left | right` at the 32-bit `format`, folded.
    pub(crate) fn bitwise_or_at(format: MachineIntegerType, left: Self, right: Self) -> Self {
        let (left, right) = (
            Self::operand32(format, left),
            Self::operand32(format, right),
        );
        match (left.word_constant(), right.word_constant()) {
            (Some(left), Some(right)) => Self::constant_at32(format, left | right),
            (_, Some(0)) => left,
            (Some(0), _) => right,
            (_, Some(u32::MAX)) | (Some(u32::MAX), _) => Self::constant_at32(format, u32::MAX),
            _ if left == right => left,
            _ => Self::node32(format, MachineBinaryOp::BitwiseOr, left, right),
        }
    }

    pub(in crate::kernel) fn bitwise_xor(left: Self, right: Self) -> Self {
        Self::bitwise_xor_at(MachineIntegerType::Int32, left, right)
    }

    /// `left ^ right` at the 32-bit `format`, normalized: the operands of a
    /// chain of `format`'s `^` are sorted, pairs cancel, and the constants
    /// fold into one.
    pub(crate) fn bitwise_xor_at(format: MachineIntegerType, left: Self, right: Self) -> Self {
        let (left, right) = (
            Self::operand32(format, left),
            Self::operand32(format, right),
        );
        let root = KernelTerm::checked_word32_xor(
            format,
            KernelTerm::owned_written_machine_operand(format, left),
            KernelTerm::owned_written_machine_operand(format, right),
        );
        KernelTermExport::machine(&root).expect("normalized written XOR")
    }

    pub(in crate::kernel) fn bitwise_not(value: Self) -> Self {
        Self::bitwise_not_at(MachineIntegerType::Int32, value)
    }

    /// `~value` at the 32-bit `format`, folded.
    pub(crate) fn bitwise_not_at(format: MachineIntegerType, value: Self) -> Self {
        let value = Self::operand32(format, value);
        if let Some(bits) = value.word_constant() {
            return Self::constant_at32(format, !bits);
        }
        match value {
            Self::RetainedUnary(unary) if unary.parts().0 == format => {
                unary.written_child().clone()
            }
            value => Self::written_unary(format, MachineUnaryOp::BitwiseNot, value),
        }
    }

    /// `left << right` at `uint32`: the bits shifted, a constant count below
    /// 32 folding a constant operand, a zero count the operand itself.
    pub(crate) fn uint32_shift_left(left: Self, right: Self) -> Self {
        let format = MachineIntegerType::UInt32;
        let (left, right) = (
            Self::operand32(format, left),
            Self::operand32(format, right),
        );
        match (left.word_constant(), right.word_constant()) {
            (Some(bits), Some(count)) if checked_shift_count_const(count).is_some() => {
                Self::constant_at32(format, bits.wrapping_shl(count))
            }
            (_, Some(0)) => left,
            _ => Self::node32(format, MachineBinaryOp::ShiftLeft, left, right),
        }
    }

    pub fn if_then_else(condition: StoredConditionTerm, then_term: Self, else_term: Self) -> Self {
        Self::if_then_else_stored(condition, then_term, else_term)
    }

    pub(crate) fn if_then_else_stored(
        condition: StoredConditionTerm,
        then_term: Self,
        else_term: Self,
    ) -> Self {
        match condition.producer_view().constant() {
            Some(true) => then_term,
            Some(false) => else_term,
            _ if then_term == else_term => then_term,
            None => Self::If {
                condition,
                then_term: Box::new(then_term),
                else_term: Box::new(else_term),
            },
        }
    }
}

// The original term type is retained as the shared arena for both machine
// widths.  These helpers use dedicated constructors and constants for 64-bit
// values, so a 64-bit value can never be mistaken for a wrapped 32-bit one by
// the existing C paths.
fn int64_constant(term: &OldMachineTerm) -> Option<i64> {
    match term {
        word if let Some(WrittenMachineLeaf::Literal(MachineIntegerType::Int64, bits)) =
            MachineOperandView::from(word).written_leaf() =>
        {
            Some(bits as i64)
        }
        cast_term!(Int64From32, value) => value
            .word_constant()
            .map(|bits| i64::from(bits as i32))
            .or_else(|| int64_constant(value)),
        cast_term!(Int64FromUInt32, value) => value
            .word_constant()
            .map(i64::from)
            .or_else(|| int64_constant(value)),
        OldMachineTerm::RetainedBinary {
            format: MachineIntegerType::Int64,
            op,
            left,
            right,
        } => {
            let left = left.root().written_arithmetic_reading()?.signed64()?;
            let right = if op.is_shift() {
                i64::from(
                    MachineOperandView::Shared(right.root())
                        .written_literal()?
                        .shift_count()?,
                )
            } else {
                right.root().written_arithmetic_reading()?.signed64()?
            };
            op.evaluate_int64(left, right)
        }
        OldMachineTerm::RetainedUnary(unary) if unary.parts().0 == MachineIntegerType::Int64 => {
            Some(!unary.parts().2.written_arithmetic_reading()?.signed64()?)
        }
        OldMachineTerm::If {
            condition,
            then_term,
            else_term,
        } => match condition.producer_view().constant() {
            Some(true) => int64_constant(then_term),
            Some(false) => int64_constant(else_term),
            _ => None,
        },
        _ => uint64_constant(term).map(|bits| bits as i64),
    }
}

fn uint64_constant(term: &OldMachineTerm) -> Option<u64> {
    written_uint64_constant(MachineOperandView::Old(term))
}

/// The written unsigned reading used by the order constructor. A checked
/// literal reading alone deliberately excludes unsized inputs.
pub(in crate::kernel::primitives) fn written_uint64_constant(
    mut word: MachineOperandView<'_>,
) -> Option<u64> {
    use MachineCastSpelling as Cast;
    use MachineIntegerType::UInt64;
    use MachineOperandView as V;

    loop {
        if let Some((UInt64, bits)) = word.written_literal_bits() {
            return Some(bits as u64);
        }
        // Null converts to the integer zero, exactly as evaluating the C
        // cast `(uint64)p` yields it. The address term reaches a proof only
        // when a pointer proved null is substituted into `(uint64)p`.
        if word.integer_address().is_some_and(SharedAddress::is_null) {
            return Some(0);
        }
        if let Some((encoding, _, _, child)) = word.cast() {
            let value = match encoding {
                Cast::UInt64From32 => child.written_word32().map(u64::from),
                Cast::UInt64FromInt32 => child
                    .written_word32()
                    .map(|bits| i64::from(bits as i32) as u64),
                Cast::UInt64FromInt64 => match child.written_literal_bits() {
                    Some((MachineIntegerType::Int64, bits)) => Some(bits as u64),
                    _ => None,
                },
                _ => return None,
            };
            if value.is_some() {
                return value;
            }
            word = child;
            continue;
        }
        if let Some((guard, [yes, no])) = word.conditional_view() {
            word = if guard.constant()? { yes } else { no };
            continue;
        }
        if let Some((UInt64, op, [V::Shared(left), V::Shared(right)])) = word.binary() {
            let left = left.written_arithmetic_reading()?.unsigned64()?;
            let right = if op.is_shift() {
                u64::from(V::Shared(right).written_literal()?.shift_count()?)
            } else {
                right.written_arithmetic_reading()?.unsigned64()?
            };
            return op.evaluate_uint64(left, right);
        }
        return match word.unary() {
            Some((UInt64, MachineUnaryOp::BitwiseNot, V::Shared(child))) => {
                Some(!child.written_arithmetic_reading()?.unsigned64()?)
            }
            _ => None,
        };
    }
}

const FLOAT_ROUND_EXTRA_BITS: u32 = 4;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum DecodedFloat {
    Nan,
    Infinity {
        negative: bool,
    },
    Finite {
        negative: bool,
        significand: u64,
        exponent: i32,
    },
}

fn float32_bits_as_const(term: &OldMachineTerm) -> Option<u32> {
    match term {
        literal_word if let Some(value) = &literal_word.written_word32_bits() => {
            Some(constant_u32(*value))
        }
        OldMachineTerm::FloatArithmetic(operation)
            if operation.format() == crate::kernel::KernelFloatType::Float32 =>
        {
            crate::kernel::FloatOperandView::Shared(&operation.root())
                .closed_arithmetic_bits()
                .map(|bits| bits as u32)
        }
        OldMachineTerm::If {
            condition,
            then_term,
            else_term,
        } => match condition.producer_view().constant() {
            Some(true) => float32_bits_as_const(then_term),
            Some(false) => float32_bits_as_const(else_term),
            _ => None,
        },
        _ => None,
    }
}

fn float64_bits_as_const(term: &OldMachineTerm) -> Option<u64> {
    match term {
        literal_word
            if let Some((crate::kernel::MachineIntegerType::UInt64, value)) =
                &literal_word.written_literal_bits() =>
        {
            Some(constant_u64(*value))
        }
        OldMachineTerm::FloatArithmetic(operation)
            if operation.format() == crate::kernel::KernelFloatType::Float64 =>
        {
            crate::kernel::FloatOperandView::Shared(&operation.root()).closed_arithmetic_bits()
        }
        OldMachineTerm::If {
            condition,
            then_term,
            else_term,
        } => match condition.producer_view().constant() {
            Some(true) => float64_bits_as_const(then_term),
            Some(false) => float64_bits_as_const(else_term),
            _ => None,
        },
        _ => None,
    }
}

fn decode_float_bits(bits: u64, exponent_bits: u32, fraction_bits: u32, bias: i32) -> DecodedFloat {
    let sign_bit = 1u64 << (exponent_bits + fraction_bits);
    let exponent_mask = (1u64 << exponent_bits) - 1;
    let fraction_mask = (1u64 << fraction_bits) - 1;
    let exponent = (bits >> fraction_bits) & exponent_mask;
    let fraction = bits & fraction_mask;
    let negative = bits & sign_bit != 0;
    if exponent == exponent_mask {
        return if fraction == 0 {
            DecodedFloat::Infinity { negative }
        } else {
            DecodedFloat::Nan
        };
    }
    if exponent == 0 {
        return DecodedFloat::Finite {
            negative,
            significand: fraction,
            exponent: 1 - bias - fraction_bits as i32,
        };
    }
    DecodedFloat::Finite {
        negative,
        significand: (1u64 << fraction_bits) | fraction,
        exponent: exponent as i32 - bias - fraction_bits as i32,
    }
}

fn canonical_float_nan(exponent_bits: u32, fraction_bits: u32) -> u64 {
    (((1u64 << exponent_bits) - 1) << fraction_bits) | (1u64 << (fraction_bits - 1))
}

fn float_infinity(negative: bool, exponent_bits: u32, fraction_bits: u32) -> u64 {
    let sign = if negative {
        1u64 << (exponent_bits + fraction_bits)
    } else {
        0
    };
    sign | (((1u64 << exponent_bits) - 1) << fraction_bits)
}

fn float_zero(negative: bool, exponent_bits: u32, fraction_bits: u32) -> u64 {
    if negative {
        1u64 << (exponent_bits + fraction_bits)
    } else {
        0
    }
}

fn shift_right_jam(value: u128, shift: u32) -> u128 {
    if shift == 0 {
        return value;
    }
    if shift >= 128 {
        return u128::from(value != 0);
    }
    let truncated = value >> shift;
    let lost = value & ((1u128 << shift) - 1);
    truncated | u128::from(lost != 0)
}

/// Round a nonnegative integer right shift to nearest, ties to even.
///
/// The floating-point conversions in this slice operate on the exact integer
/// significands of IEEE values. Keeping the rounding here in integer space
/// makes the result independent of the host floating-point environment.
pub(in crate::kernel) fn round_right_to_even(value: u128, shift: u32) -> u128 {
    if shift == 0 {
        return value;
    }
    if shift >= 128 {
        return 0;
    }
    let truncated = value >> shift;
    let remainder = value & ((1u128 << shift) - 1);
    let halfway = 1u128 << (shift - 1);
    if remainder > halfway || (remainder == halfway && truncated & 1 != 0) {
        truncated + 1
    } else {
        truncated
    }
}

fn round_float_result(
    negative: bool,
    significand: u128,
    exponent: i32,
    exponent_bits: u32,
    fraction_bits: u32,
    bias: i32,
) -> u64 {
    let sign = if negative {
        1u64 << (exponent_bits + fraction_bits)
    } else {
        0
    };
    if significand == 0 {
        return sign;
    }

    let precision = fraction_bits + 1;
    let min_normal_exponent = 1 - bias;
    let min_subnormal_exponent = min_normal_exponent - fraction_bits as i32;
    let max_encoded_exponent = (1u32 << exponent_bits) - 1;
    let max_normal_exponent = max_encoded_exponent as i32 - 1 - bias;

    let significand_bits = 128 - significand.leading_zeros();
    let mut unbiased_exponent = exponent + significand_bits as i32 - 1;
    if unbiased_exponent >= min_normal_exponent {
        // The fraction field below is the significand with its leading bit
        // masked off, so the significand has to be normalized to exactly
        // `precision` bits first. Cancellation and division can leave fewer
        // than that: `1.0 - 0.96875` reaches here as one bit at exponent -5,
        // which without the left shift would encode as 2^-5 * (1 + 2^-52)
        // rather than 2^-5.
        let mut rounded = if significand_bits > precision {
            round_right_to_even(significand, significand_bits - precision)
        } else {
            significand << (precision - significand_bits)
        };
        if rounded >= (1u128 << precision) {
            rounded >>= 1;
            unbiased_exponent += 1;
        }
        if unbiased_exponent > max_normal_exponent {
            return float_infinity(negative, exponent_bits, fraction_bits);
        }
        let encoded_exponent = (unbiased_exponent + bias) as u64;
        return sign
            | (encoded_exponent << fraction_bits)
            | ((rounded as u64) & ((1u64 << fraction_bits) - 1));
    }

    let rounded = if exponent >= min_subnormal_exponent {
        significand << (exponent - min_subnormal_exponent) as u32
    } else {
        round_right_to_even(significand, (min_subnormal_exponent - exponent) as u32)
    };
    if rounded >= (1u128 << fraction_bits) {
        // Rounding the largest subnormal up crosses into the least normal.
        return sign | (1u64 << fraction_bits);
    }
    if rounded == 0 {
        return sign;
    }
    sign | rounded as u64
}

fn negate_decoded_float(value: DecodedFloat) -> DecodedFloat {
    match value {
        DecodedFloat::Nan => DecodedFloat::Nan,
        DecodedFloat::Infinity { negative } => DecodedFloat::Infinity {
            negative: !negative,
        },
        DecodedFloat::Finite {
            negative,
            significand,
            exponent,
        } => DecodedFloat::Finite {
            negative: !negative,
            significand,
            exponent,
        },
    }
}

fn add_decoded_floats(
    left: DecodedFloat,
    right: DecodedFloat,
    exponent_bits: u32,
    fraction_bits: u32,
    bias: i32,
) -> u64 {
    match (left, right) {
        (DecodedFloat::Nan, _) | (_, DecodedFloat::Nan) => {
            return canonical_float_nan(exponent_bits, fraction_bits);
        }
        (DecodedFloat::Infinity { negative: left }, DecodedFloat::Infinity { negative: right }) => {
            return if left == right {
                float_infinity(left, exponent_bits, fraction_bits)
            } else {
                canonical_float_nan(exponent_bits, fraction_bits)
            };
        }
        (DecodedFloat::Infinity { negative }, _) | (_, DecodedFloat::Infinity { negative }) => {
            return float_infinity(negative, exponent_bits, fraction_bits);
        }
        _ => {}
    }

    let DecodedFloat::Finite {
        negative: left_negative,
        significand: left_significand,
        exponent: left_exponent,
    } = left
    else {
        unreachable!();
    };
    let DecodedFloat::Finite {
        negative: right_negative,
        significand: right_significand,
        exponent: right_exponent,
    } = right
    else {
        unreachable!();
    };
    if left_significand == 0 && right_significand == 0 {
        return float_zero(
            left_negative && right_negative,
            exponent_bits,
            fraction_bits,
        );
    }

    let exponent = left_exponent.max(right_exponent);
    let left = shift_right_jam(
        u128::from(left_significand) << FLOAT_ROUND_EXTRA_BITS,
        (exponent - left_exponent) as u32,
    );
    let right = shift_right_jam(
        u128::from(right_significand) << FLOAT_ROUND_EXTRA_BITS,
        (exponent - right_exponent) as u32,
    );
    let signed_left = if left_negative {
        -(left as i128)
    } else {
        left as i128
    };
    let signed_right = if right_negative {
        -(right as i128)
    } else {
        right as i128
    };
    let sum = signed_left + signed_right;
    if sum == 0 {
        return float_zero(false, exponent_bits, fraction_bits);
    }
    let negative = sum < 0;
    let magnitude = if negative {
        (-sum) as u128
    } else {
        sum as u128
    };
    round_float_result(
        negative,
        magnitude,
        exponent - FLOAT_ROUND_EXTRA_BITS as i32,
        exponent_bits,
        fraction_bits,
        bias,
    )
}

fn multiply_decoded_floats(
    left: DecodedFloat,
    right: DecodedFloat,
    exponent_bits: u32,
    fraction_bits: u32,
    bias: i32,
) -> u64 {
    let (left_negative, left_significand, left_exponent) = match left {
        DecodedFloat::Nan => return canonical_float_nan(exponent_bits, fraction_bits),
        DecodedFloat::Infinity { negative } => match right {
            DecodedFloat::Finite { significand: 0, .. } => {
                return canonical_float_nan(exponent_bits, fraction_bits);
            }
            DecodedFloat::Nan => return canonical_float_nan(exponent_bits, fraction_bits),
            _ => {
                return float_infinity(
                    negative ^ decoded_sign(right),
                    exponent_bits,
                    fraction_bits,
                );
            }
        },
        DecodedFloat::Finite {
            negative,
            significand,
            exponent,
        } => (negative, significand, exponent),
    };
    let (right_negative, right_significand, right_exponent) = match right {
        DecodedFloat::Nan => return canonical_float_nan(exponent_bits, fraction_bits),
        DecodedFloat::Infinity { negative } => {
            if left_significand == 0 {
                return canonical_float_nan(exponent_bits, fraction_bits);
            }
            return float_infinity(negative ^ left_negative, exponent_bits, fraction_bits);
        }
        DecodedFloat::Finite {
            negative,
            significand,
            exponent,
        } => (negative, significand, exponent),
    };
    let negative = left_negative ^ right_negative;
    if left_significand == 0 || right_significand == 0 {
        return float_zero(negative, exponent_bits, fraction_bits);
    }
    let product = u128::from(left_significand) * u128::from(right_significand);
    let target_top = fraction_bits + FLOAT_ROUND_EXTRA_BITS;
    let highest_bit = 127 - product.leading_zeros();
    let (significand, exponent) = if highest_bit > target_top {
        (
            shift_right_jam(product, highest_bit - target_top),
            left_exponent + right_exponent + (highest_bit - target_top) as i32,
        )
    } else {
        (
            product << (target_top - highest_bit),
            left_exponent + right_exponent - (target_top - highest_bit) as i32,
        )
    };
    round_float_result(
        negative,
        significand,
        exponent,
        exponent_bits,
        fraction_bits,
        bias,
    )
}

fn decoded_sign(value: DecodedFloat) -> bool {
    match value {
        DecodedFloat::Nan => false,
        DecodedFloat::Infinity { negative } | DecodedFloat::Finite { negative, .. } => negative,
    }
}

fn divide_decoded_floats(
    left: DecodedFloat,
    right: DecodedFloat,
    exponent_bits: u32,
    fraction_bits: u32,
    bias: i32,
) -> u64 {
    let negative = decoded_sign(left) ^ decoded_sign(right);
    match (left, right) {
        (DecodedFloat::Nan, _) | (_, DecodedFloat::Nan) => {
            return canonical_float_nan(exponent_bits, fraction_bits);
        }
        (DecodedFloat::Infinity { .. }, DecodedFloat::Infinity { .. })
        | (
            DecodedFloat::Finite { significand: 0, .. },
            DecodedFloat::Finite { significand: 0, .. },
        ) => {
            return canonical_float_nan(exponent_bits, fraction_bits);
        }
        (DecodedFloat::Infinity { .. }, _) => {
            return float_infinity(negative, exponent_bits, fraction_bits);
        }
        (_, DecodedFloat::Infinity { .. }) => {
            return float_zero(negative, exponent_bits, fraction_bits);
        }
        (DecodedFloat::Finite { significand: 0, .. }, _) => {
            return float_zero(negative, exponent_bits, fraction_bits);
        }
        (_, DecodedFloat::Finite { significand: 0, .. }) => {
            return float_infinity(negative, exponent_bits, fraction_bits);
        }
        _ => {}
    }

    let DecodedFloat::Finite {
        significand: left_significand,
        exponent: left_exponent,
        ..
    } = left
    else {
        unreachable!();
    };
    let DecodedFloat::Finite {
        significand: right_significand,
        exponent: right_exponent,
        ..
    } = right
    else {
        unreachable!();
    };
    let working_shift = fraction_bits + FLOAT_ROUND_EXTRA_BITS;
    let target_bits = working_shift + 1;
    let numerator = u128::from(left_significand) << working_shift;
    let divisor = u128::from(right_significand);
    // The working quotient is at least 2^3: the dividend significand is at
    // least 1 while the divisor is narrower than the working shift by more
    // than three bits, so the bit length below always measures a real bit.
    let magnitude_bits = 128 - (numerator / divisor).leading_zeros();
    // Normalize the quotient so its leading bit sits exactly at
    // `working_shift`, mirroring `multiply_decoded_floats`. That shape keeps
    // every rounding shift inside `round_float_result` at least two bits
    // wide, so the sticky bit in bit 0 can never collide with the rounding
    // bit. Jamming the remainder into a variable-width quotient instead
    // mis-rounds: a one-bit subnormal shift lands the sticky exactly on the
    // rounding bit (the subnormal-division regression), and fewer quotient
    // bits than the format precision treats the jammed value as exact,
    // drifting by many ulps.
    //
    // A positive adjustment widens the numerator and divides again; a
    // negative one divides by a widened divisor. Either way the single
    // division's remainder becomes the sticky bit, so the normalized
    // quotient is within one unit of the exact value, and bit 0 being clear
    // means the division was exact. Both widenings fit u128: the numerator
    // shift is bounded by the measured magnitude against the divisor width,
    // and the divisor shift by the quotient's own bit length.
    let adjust = target_bits as i32 - magnitude_bits as i32;
    let (quotient, exponent) = if adjust >= 0 {
        let numerator = u128::from(left_significand) << (working_shift + adjust as u32);
        let quotient = numerator / divisor;
        let sticky = u128::from(!numerator.is_multiple_of(divisor));
        (
            quotient | sticky,
            left_exponent - right_exponent - working_shift as i32 - adjust,
        )
    } else {
        let divisor = divisor << (-adjust as u32);
        let quotient = numerator / divisor;
        let sticky = u128::from(!numerator.is_multiple_of(divisor));
        (
            quotient | sticky,
            left_exponent - right_exponent - working_shift as i32 - adjust,
        )
    };
    round_float_result(
        negative,
        quotient,
        exponent,
        exponent_bits,
        fraction_bits,
        bias,
    )
}

pub(in crate::kernel) fn float_binary_bits_at(
    format: crate::kernel::KernelFloatType,
    left: u64,
    right: u64,
    operator: FloatBinaryOperator,
) -> u64 {
    let (exponent, fraction) = format.exponent_and_fraction_widths();
    float_binary_bits(left, right, exponent, fraction, operator)
}

fn float_binary_bits(
    left: u64,
    right: u64,
    exponent_bits: u32,
    fraction_bits: u32,
    operator: FloatBinaryOperator,
) -> u64 {
    let bias = (1i32 << (exponent_bits - 1)) - 1;
    let left = decode_float_bits(left, exponent_bits, fraction_bits, bias);
    let right = decode_float_bits(right, exponent_bits, fraction_bits, bias);
    match operator {
        FloatBinaryOperator::Add => {
            add_decoded_floats(left, right, exponent_bits, fraction_bits, bias)
        }
        FloatBinaryOperator::Subtract => add_decoded_floats(
            left,
            negate_decoded_float(right),
            exponent_bits,
            fraction_bits,
            bias,
        ),
        FloatBinaryOperator::Multiply => {
            multiply_decoded_floats(left, right, exponent_bits, fraction_bits, bias)
        }
        FloatBinaryOperator::Divide => {
            divide_decoded_floats(left, right, exponent_bits, fraction_bits, bias)
        }
    }
}

fn int64_shift_count_constant(term: &OldMachineTerm) -> Option<u32> {
    use MachineIntegerType::{Int32, Int64, UInt32, UInt64};
    match MachineOperandView::from(term).written_leaf()? {
        WrittenMachineLeaf::Literal(Int32 | UInt32, bits) => Some(bits as u32),
        WrittenMachineLeaf::Literal(Int64 | UInt64, bits) => u32::try_from(bits as u64).ok(),
        _ => None,
    }
}

impl OldMachineTerm {
    pub(crate) fn int64_from_32(value: Self) -> Self {
        let value = value.into_word32();
        match value {
            literal_word
                if let Some((crate::kernel::MachineIntegerType::Int32, value)) =
                    literal_word.written_literal_bits() =>
            {
                Self::int64_constant(i64::from(constant_u32(value) as i32))
            }
            literal_word
                if let Some((crate::kernel::MachineIntegerType::Int64, _)) =
                    literal_word.written_literal_bits() =>
            {
                literal_word
            }
            cast_term!(Int64From32, _) => value,
            value => OldMachineTerm::legacy_cast(MachineCastSpelling::Int64From32, Box::new(value)),
        }
    }

    pub(crate) fn uint32_from_64(value: Self) -> Self {
        // Children are already constructed bottom-up. Only inspect the root
        // and its trailing literal chain: rescanning the operand here makes
        // repeated conversions quadratic.
        fn root(value: OldMachineTerm) -> OldMachineTerm {
            match value {
                literal_word
                    if let Some((crate::kernel::MachineIntegerType::UInt64, bits)) =
                        literal_word.written_literal_bits() =>
                {
                    OldMachineTerm::constant(constant_u64(bits) as u32)
                }
                literal_word
                    if let Some((crate::kernel::MachineIntegerType::Int64, bits)) =
                        literal_word.written_literal_bits() =>
                {
                    OldMachineTerm::constant(constant_i64(bits) as u32)
                }
                cast_term!(UInt64From32, value)
                | cast_term!(Int64From32, value)
                | cast_term!(Int64FromUInt32, value)
                | cast_term!(UInt64FromInt32, value) => *value,
                value => {
                    OldMachineTerm::legacy_cast(MachineCastSpelling::UInt32From64, Box::new(value))
                }
            }
        }
        let low_literal = |operand: &kernel_term::StoredBinaryOperand| {
            let (MachineIntegerType::UInt64, bits) =
                MachineOperandView::Shared(operand.root()).written_literal_bits()?
            else {
                return None;
            };
            Some(constant_u64(bits) as u32)
        };
        // Peel every `± literal` of the trailing chain, not only the root's:
        // the result must be a fixed point, since lowering its raised form
        // runs this constructor again on the cast's operand.
        let mut operand = value;
        let mut peeled = TrailingLiterals::default();
        while let Self::RetainedBinary {
            format: MachineIntegerType::UInt64,
            op: op @ (MachineBinaryOp::Add | MachineBinaryOp::Subtract),
            left,
            right,
        } = &operand
        {
            let (piece, rest) = if let Some(low) = low_literal(right) {
                (TrailingLiteral::Right(*op, low), left.written().clone())
            } else if *op == MachineBinaryOp::Add
                && let Some(low) = low_literal(left)
            {
                (TrailingLiteral::Left(low), right.written().clone())
            } else {
                break;
            };
            peeled.push(piece);
            operand = rest;
        }
        let base = root(operand);
        match peeled.single() {
            Some(TrailingLiteral::Right(MachineBinaryOp::Subtract, low)) => {
                Self::subtract(base, Self::constant(low))
            }
            Some(TrailingLiteral::Right(_, low)) => Self::add(base, Self::constant(low)),
            Some(TrailingLiteral::Left(low)) => Self::add(Self::constant(low), base),
            None if peeled.count == 0 => base,
            None => Self::add(base, Self::constant(peeled.offset)),
        }
    }

    pub(crate) fn uint64_from_32(value: Self) -> Self {
        let value = value.into_word32();
        match value {
            literal_word
                if let Some((crate::kernel::MachineIntegerType::Int32, value)) =
                    literal_word.written_literal_bits() =>
            {
                Self::uint64_constant(u64::from(constant_u32(value)))
            }
            literal_word
                if let Some((crate::kernel::MachineIntegerType::UInt64, _)) =
                    literal_word.written_literal_bits() =>
            {
                literal_word
            }
            cast_term!(UInt64From32, _) => value,
            value => {
                OldMachineTerm::legacy_cast(MachineCastSpelling::UInt64From32, Box::new(value))
            }
        }
    }

    pub(crate) fn int64_from_uint32(value: Self) -> Self {
        let value = value.into_word32();
        match value {
            literal_word
                if let Some((crate::kernel::MachineIntegerType::Int32, value)) =
                    literal_word.written_literal_bits() =>
            {
                Self::int64_constant(i64::from(constant_u32(value)))
            }
            literal_word
                if let Some((crate::kernel::MachineIntegerType::Int64, _)) =
                    literal_word.written_literal_bits() =>
            {
                literal_word
            }
            cast_term!(Int64FromUInt32, _) => value,
            value => {
                OldMachineTerm::legacy_cast(MachineCastSpelling::Int64FromUInt32, Box::new(value))
            }
        }
    }

    pub(crate) fn uint64_from_int32(value: Self) -> Self {
        let value = value.into_word32();
        match value {
            literal_word
                if let Some((crate::kernel::MachineIntegerType::Int32, value)) =
                    literal_word.written_literal_bits() =>
            {
                Self::uint64_constant((constant_u32(value) as i32 as i64) as u64)
            }
            literal_word
                if let Some((crate::kernel::MachineIntegerType::UInt64, _)) =
                    literal_word.written_literal_bits() =>
            {
                literal_word
            }
            cast_term!(UInt64FromInt32, _) => value,
            value => {
                OldMachineTerm::legacy_cast(MachineCastSpelling::UInt64FromInt32, Box::new(value))
            }
        }
    }

    pub(crate) fn uint64_from_int64(value: Self) -> Self {
        match value {
            literal_word
                if let Some((crate::kernel::MachineIntegerType::Int64, value)) =
                    literal_word.written_literal_bits() =>
            {
                Self::uint64_constant(constant_i64(value) as u64)
            }
            literal_word
                if let Some((crate::kernel::MachineIntegerType::UInt64, _)) =
                    literal_word.written_literal_bits() =>
            {
                literal_word
            }
            cast_term!(UInt64FromInt64, _) => value,
            value => {
                OldMachineTerm::legacy_cast(MachineCastSpelling::UInt64FromInt64, Box::new(value))
            }
        }
    }

    /// Both typed values use the same 64-bit bitvector carrier. Signedness
    /// determines the following operators; this conversion preserves the bits.
    pub(crate) fn int64_from_uint64_bits(value: Self) -> Self {
        match value {
            literal_word
                if let Some((crate::kernel::MachineIntegerType::UInt64, bits)) =
                    literal_word.written_literal_bits() =>
            {
                Self::int64_constant(constant_u64(bits) as i64)
            }
            cast_term!(UInt64FromInt64, value) => *value,
            cast_term!(UInt64From32, value) => Self::int64_from_uint32(*value),
            cast_term!(UInt64FromInt32, value) => Self::int64_from_32(*value),
            value => value,
        }
    }

    pub(crate) fn int64_as_const(&self) -> Option<i64> {
        int64_constant(self)
    }

    pub(crate) fn uint64_as_const(&self) -> Option<u64> {
        uint64_constant(self)
    }

    /// The raw bits of either signed or unsigned 64-bit constant arithmetic.
    /// Equality is insensitive to the source signedness, so its constructor
    /// may compare both constant families without changing C semantics.
    pub(crate) fn bitvector64_as_const(&self) -> Option<u64> {
        self.uint64_as_const()
            .or_else(|| self.int64_as_const().map(|value| value as u64))
    }

    fn int64_binary(
        left: Self,
        right: Self,
        operation: impl FnOnce(i64, i64) -> Option<i64>,
        op: MachineBinaryOp,
    ) -> Self {
        let constructor =
            |left, right| Self::written_binary(MachineIntegerType::Int64, op, left, right);
        match (int64_constant(&left), int64_constant(&right)) {
            (Some(left), Some(right)) => operation(left, right)
                .map(Self::int64_constant)
                .unwrap_or_else(|| {
                    constructor(Self::int64_constant(left), Self::int64_constant(right))
                }),
            _ => constructor(left, right),
        }
    }

    /// Logical arithmetic preserves symbolic operations so a stored raw
    /// operation has an exact Surface spelling. Only two literal operands
    /// use the constant evaluator; algebraic identities belong to checking.
    pub(crate) fn logical_machine_binary(
        format: MachineIntegerType,
        op: MachineBinaryOp,
        left: Self,
        right: Self,
    ) -> Self {
        let literal = |value: &Self| {
            matches!(
                value.written_literal_bits(),
                Some((
                    crate::kernel::MachineIntegerType::Int32
                        | crate::kernel::MachineIntegerType::UInt32,
                    _
                )) | Some((crate::kernel::MachineIntegerType::Int64, _))
                    | Some((crate::kernel::MachineIntegerType::UInt64, _))
            )
        };
        if literal(&left) && literal(&right) {
            return Self::machine_binary(format, op, left, right);
        }
        if format.format().bits() == 32 {
            return Self::node32(
                format,
                op,
                Self::operand32(format, left),
                Self::operand32(format, right),
            );
        }
        Self::written_binary(format, op, left, right)
    }

    /// Construct the binary operator as written, without evaluating either operand.
    pub(crate) fn written_binary(
        format: MachineIntegerType,
        op: MachineBinaryOp,
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> Self {
        let right_format = MachineOperandView::from(&right).binary_right_format(op, format);
        Self::RetainedBinary {
            format,
            op,
            left: kernel_term::StoredBinaryOperand::new(KernelTerm::owned_written_machine_operand(
                format, left,
            )),
            right: kernel_term::StoredBinaryOperand::new(
                KernelTerm::owned_written_machine_operand(right_format, right),
            ),
        }
    }

    /// `left op right` at a 32- or 64-bit `format`, through the operator's
    /// smart constructor. Division, remainder and right shift are signed at
    /// a signed format and unsigned at an unsigned one; every other operator
    /// is built at the format asked, over operands in that format
    /// (`design/machine-integers.md`, "Every format its own nodes").
    pub(crate) fn machine_binary(
        format: MachineIntegerType,
        op: MachineBinaryOp,
        left: Self,
        right: Self,
    ) -> Self {
        use MachineBinaryOp as Op;
        use MachineIntegerType as Ty;
        match (format, op) {
            (Ty::Int32 | Ty::UInt32, Op::Add) => Self::add_at(format, left, right),
            (Ty::Int32 | Ty::UInt32, Op::Subtract) => Self::subtract_at(format, left, right),
            (Ty::Int32 | Ty::UInt32, Op::Multiply) => Self::multiply_at(format, left, right),
            (Ty::Int32, Op::Divide) => Self::divide(left, right),
            (Ty::UInt32, Op::Divide) => Self::unsigned_divide(left, right),
            (Ty::Int32, Op::Remainder) => Self::remainder(left, right),
            (Ty::UInt32, Op::Remainder) => Self::unsigned_remainder(left, right),
            (Ty::Int32, Op::ShiftLeft) => Self::shift_left(left, right),
            (Ty::UInt32, Op::ShiftLeft) => Self::uint32_shift_left(left, right),
            (Ty::Int32, Op::ShiftRight) => Self::arithmetic_shift_right(left, right),
            (Ty::UInt32, Op::ShiftRight) => Self::logical_shift_right(left, right),
            (Ty::Int32 | Ty::UInt32, Op::BitwiseAnd) => Self::bitwise_and_at(format, left, right),
            (Ty::Int32 | Ty::UInt32, Op::BitwiseOr) => Self::bitwise_or_at(format, left, right),
            (Ty::Int32 | Ty::UInt32, Op::BitwiseXor) => Self::bitwise_xor_at(format, left, right),
            (Ty::Int64, Op::Add) => Self::int64_add(left, right),
            (Ty::Int64, Op::Subtract) => Self::int64_subtract(left, right),
            (Ty::Int64, Op::Multiply) => Self::int64_multiply(left, right),
            (Ty::Int64, Op::Divide) => Self::int64_divide(left, right),
            (Ty::Int64, Op::Remainder) => Self::int64_remainder(left, right),
            (Ty::Int64, Op::ShiftLeft) => Self::int64_shift_left(left, right),
            (Ty::Int64, Op::ShiftRight) => Self::int64_arithmetic_shift_right(left, right),
            (Ty::Int64, Op::BitwiseAnd) => Self::int64_bitwise_and(left, right),
            (Ty::Int64, Op::BitwiseOr) => Self::int64_bitwise_or(left, right),
            (Ty::Int64, Op::BitwiseXor) => Self::int64_bitwise_xor(left, right),
            (Ty::UInt64, Op::Add) => Self::uint64_add(left, right),
            (Ty::UInt64, Op::Subtract) => Self::uint64_subtract(left, right),
            (Ty::UInt64, Op::Multiply) => Self::uint64_multiply(left, right),
            (Ty::UInt64, Op::Divide) => Self::uint64_divide(left, right),
            (Ty::UInt64, Op::Remainder) => Self::uint64_remainder(left, right),
            (Ty::UInt64, Op::ShiftLeft) => Self::uint64_shift_left(left, right),
            (Ty::UInt64, Op::ShiftRight) => Self::uint64_logical_shift_right(left, right),
            (Ty::UInt64, Op::BitwiseAnd) => Self::uint64_bitwise_and(left, right),
            (Ty::UInt64, Op::BitwiseOr) => Self::uint64_bitwise_or(left, right),
            (Ty::UInt64, Op::BitwiseXor) => Self::uint64_bitwise_xor(left, right),
            (Ty::Int8 | Ty::UInt8 | Ty::Int16 | Ty::UInt16, op)
                if crate::kernel::primitives::is_native_narrow_operator(op) =>
            {
                Self::narrow_binary(format, op, left, right)
            }
            _ => panic!("no {format:?} machine binary operator yet"),
        }
    }

    /// Preserve the written operation and operand without arithmetic reductions.
    pub(crate) fn written_unary(
        format: MachineIntegerType,
        op: MachineUnaryOp,
        operand: OldMachineTerm,
    ) -> Self {
        let child = KernelTerm::owned_written_machine_operand(format, operand);
        let root = KernelTerm::machine_unary_shared(format, op, child);
        Self::RetainedUnary(kernel_term::StoredMachineUnary::from_root(&root))
    }

    /// `op operand` at a 32- or 64-bit `format`, through the operator's
    /// smart constructor.
    pub(crate) fn machine_unary(
        format: MachineIntegerType,
        op: MachineUnaryOp,
        operand: Self,
    ) -> Self {
        match (format, op) {
            (
                MachineIntegerType::Int32 | MachineIntegerType::UInt32,
                MachineUnaryOp::BitwiseNot,
            ) => Self::bitwise_not_at(format, operand),
            (MachineIntegerType::Int64, MachineUnaryOp::BitwiseNot) => {
                Self::int64_bitwise_not(operand)
            }
            (MachineIntegerType::UInt64, MachineUnaryOp::BitwiseNot) => {
                Self::uint64_bitwise_not(operand)
            }
            (
                MachineIntegerType::Int8
                | MachineIntegerType::UInt8
                | MachineIntegerType::Int16
                | MachineIntegerType::UInt16,
                MachineUnaryOp::BitwiseNot,
            ) => match operand.narrow_constant_bits(format) {
                Some(bits) => Self::narrow_constant(format, !bits),
                None => Self::written_unary(format, MachineUnaryOp::BitwiseNot, operand),
            },
            _ => panic!("no {format:?} machine unary operator yet"),
        }
    }

    /// The native 8- or 16-bit constant of `format` whose bits are `bits`
    /// reduced modulo 2^N: a value of its own width, not a 32-bit word.
    pub(crate) fn narrow_constant(format: MachineIntegerType, bits: u128) -> Self {
        let format = format.format();
        Self::machine_constant(
            MachineIntegerConstant::from_bits(format, bits & format.mask())
                .expect("masked bits fit the format"),
        )
    }

    /// The bits of a native constant of the 8- or 16-bit `format`, if this
    /// term is one. One match on the root.
    pub(crate) fn narrow_constant_bits(&self, format: MachineIntegerType) -> Option<u128> {
        match self {
            literal_word
                if let Some((
                    constant_format @ (crate::kernel::MachineIntegerType::Int8
                    | crate::kernel::MachineIntegerType::UInt8
                    | crate::kernel::MachineIntegerType::Int16
                    | crate::kernel::MachineIntegerType::UInt16
                    | crate::kernel::MachineIntegerType::Int128
                    | crate::kernel::MachineIntegerType::UInt128),
                    bits,
                )) = &literal_word.written_literal_bits()
                    && *constant_format == format =>
            {
                Some(*bits)
            }
            _ => None,
        }
    }

    /// `left op right` at an 8- or 16-bit `format`, a native node of that
    /// width (decision G4: `+ - * & | ^ <<`). Two constants fold modulo
    /// 2^N; a shift folds only by a constant count below N, as the 32-bit
    /// shifts do. Every other operand pair is the node itself. One match on
    /// each root.
    fn narrow_binary(
        format: MachineIntegerType,
        op: MachineBinaryOp,
        left: Self,
        right: Self,
    ) -> Self {
        crate::instrumentation::record_deterministic_work(1);
        let count = || {
            if op == MachineBinaryOp::ShiftLeft {
                right.as_const().map(u128::from)
            } else {
                None
            }
        };
        let folded = left.narrow_constant_bits(format).and_then(|a| {
            op.evaluate_narrow(
                format,
                a,
                right.narrow_constant_bits(format).or_else(count)?,
            )
        });
        match folded {
            Some(bits) => Self::narrow_constant(format, bits),
            None => Self::written_binary(format, op, left, right),
        }
    }

    pub(crate) fn int64_add(left: Self, right: Self) -> Self {
        Self::int64_binary(left, right, i64::checked_add, MachineBinaryOp::Add)
    }

    pub(crate) fn int64_subtract(left: Self, right: Self) -> Self {
        if left == right {
            return Self::int64_constant(0);
        }
        Self::int64_binary(left, right, i64::checked_sub, MachineBinaryOp::Subtract)
    }

    pub(crate) fn int64_multiply(left: Self, right: Self) -> Self {
        // As at the narrower widths: neither identity can overflow.
        match (int64_constant(&left), int64_constant(&right)) {
            (_, Some(1)) => return left,
            (Some(1), _) => return right,
            (_, Some(0)) | (Some(0), _) => return Self::int64_constant(0),
            _ => {}
        }
        Self::int64_binary(left, right, i64::checked_mul, MachineBinaryOp::Multiply)
    }

    pub(crate) fn int64_divide(left: Self, right: Self) -> Self {
        Self::int64_binary(
            left,
            right,
            checked_int64_divide_const,
            MachineBinaryOp::Divide,
        )
    }

    pub(crate) fn int64_remainder(left: Self, right: Self) -> Self {
        Self::int64_binary(
            left,
            right,
            checked_int64_remainder_const,
            MachineBinaryOp::Remainder,
        )
    }

    pub(crate) fn int64_shift_left(left: Self, right: Self) -> Self {
        match (int64_constant(&left), int64_shift_count_constant(&right)) {
            (Some(left), Some(count)) if left >= 0 && count < 64 => {
                checked_int64_shift_left(left, count)
                    .map(Self::int64_constant)
                    .unwrap_or_else(|| {
                        Self::written_binary(
                            MachineIntegerType::Int64,
                            MachineBinaryOp::ShiftLeft,
                            Self::int64_constant(left),
                            right,
                        )
                    })
            }
            _ => Self::written_binary(
                MachineIntegerType::Int64,
                MachineBinaryOp::ShiftLeft,
                left,
                right,
            ),
        }
    }

    pub(crate) fn int64_arithmetic_shift_right(left: Self, right: Self) -> Self {
        match (int64_constant(&left), int64_shift_count_constant(&right)) {
            (Some(left), Some(count)) if count < 64 => Self::int64_constant(left >> count),
            _ => Self::written_binary(
                MachineIntegerType::Int64,
                MachineBinaryOp::ShiftRight,
                left,
                right,
            ),
        }
    }

    pub(crate) fn int64_bitwise_and(left: Self, right: Self) -> Self {
        match (int64_constant(&left), int64_constant(&right)) {
            (Some(left), Some(right)) => Self::int64_constant(left & right),
            _ => Self::written_binary(
                MachineIntegerType::Int64,
                MachineBinaryOp::BitwiseAnd,
                left,
                right,
            ),
        }
    }

    pub(crate) fn int64_bitwise_or(left: Self, right: Self) -> Self {
        match (int64_constant(&left), int64_constant(&right)) {
            (Some(left), Some(right)) => Self::int64_constant(left | right),
            _ => Self::written_binary(
                MachineIntegerType::Int64,
                MachineBinaryOp::BitwiseOr,
                left,
                right,
            ),
        }
    }

    pub(crate) fn int64_bitwise_xor(left: Self, right: Self) -> Self {
        match (int64_constant(&left), int64_constant(&right)) {
            (Some(left), Some(right)) => Self::int64_constant(left ^ right),
            _ => Self::written_binary(
                MachineIntegerType::Int64,
                MachineBinaryOp::BitwiseXor,
                left,
                right,
            ),
        }
    }

    pub(crate) fn int64_bitwise_not(value: Self) -> Self {
        match int64_constant(&value) {
            Some(value) => Self::int64_constant(!value),
            None => {
                Self::written_unary(MachineIntegerType::Int64, MachineUnaryOp::BitwiseNot, value)
            }
        }
    }

    fn uint64_binary(
        left: Self,
        right: Self,
        operation: impl FnOnce(u64, u64) -> Option<u64>,
        op: MachineBinaryOp,
    ) -> Self {
        let constructor =
            |left, right| Self::written_binary(MachineIntegerType::UInt64, op, left, right);
        match (uint64_constant(&left), uint64_constant(&right)) {
            (Some(left), Some(right)) => operation(left, right)
                .map(Self::uint64_constant)
                .unwrap_or_else(|| {
                    constructor(Self::uint64_constant(left), Self::uint64_constant(right))
                }),
            _ => constructor(left, right),
        }
    }

    pub(crate) fn uint64_add(left: Self, right: Self) -> Self {
        match (&left, &right) {
            (literal_word, _)
                if let Some((crate::kernel::MachineIntegerType::UInt64, 0)) =
                    literal_word.written_literal_bits() =>
            {
                return right;
            }
            (_, literal_word)
                if let Some((crate::kernel::MachineIntegerType::UInt64, 0)) =
                    literal_word.written_literal_bits() =>
            {
                return left;
            }
            // `(x - c) + c` is `x`: both operations wrap modulo 2^64, so
            // the identity holds for every `x`. A fold's end restated one
            // lower and stepped back is the end itself.
            (
                Self::RetainedBinary {
                    format: MachineIntegerType::UInt64,
                    op: MachineBinaryOp::Subtract,
                    left: inner,
                    right: taken,
                },
                literal_word,
            ) if let Some((crate::kernel::MachineIntegerType::UInt64, added)) =
                &literal_word.written_literal_bits()
                && matches!(&taken.as_ref().written_literal_bits(), Some((crate::kernel::MachineIntegerType::UInt64, taken)) if constant_u64(*taken) == constant_u64(*added)) =>
            {
                return inner.as_ref().clone();
            }
            _ => {}
        }
        Self::uint64_binary(
            left,
            right,
            |left, right| Some(left.wrapping_add(right)),
            MachineBinaryOp::Add,
        )
    }

    pub(crate) fn uint64_subtract(left: Self, right: Self) -> Self {
        if matches!(
            right.written_literal_bits(),
            Some((crate::kernel::MachineIntegerType::UInt64, 0))
        ) {
            return left;
        }
        // Atomic identities avoid comparing arbitrary operand trees on this
        // constructor's hot path. Compound operands can use the checked lemma
        // for a symbolic variable through ordinary substitution.
        if let (Self::RetainedVariable(a), Self::RetainedVariable(b)) = (&left, &right)
            && a == b
        {
            return Self::uint64_constant(0);
        }
        // `(x + c) - c` is `x`, by the same wrapping identity as in
        // `uint64_add`.
        if let (
            Self::RetainedBinary {
                format: MachineIntegerType::UInt64,
                op: MachineBinaryOp::Add,
                left: inner,
                right: added,
            },
            Some((crate::kernel::MachineIntegerType::UInt64, taken)),
        ) = (&left, &right.written_literal_bits())
            && matches!(&added.as_ref().written_literal_bits(), Some((crate::kernel::MachineIntegerType::UInt64, added)) if constant_u64(*added) == constant_u64(*taken))
        {
            return inner.as_ref().clone();
        }
        Self::uint64_binary(
            left,
            right,
            |left, right| Some(left.wrapping_sub(right)),
            MachineBinaryOp::Subtract,
        )
    }

    pub(crate) fn uint64_multiply(left: Self, right: Self) -> Self {
        match (uint64_constant(&left), uint64_constant(&right)) {
            (_, Some(1)) => return left,
            (Some(1), _) => return right,
            (_, Some(0)) | (Some(0), _) => return Self::uint64_constant(0),
            _ => {}
        }
        Self::uint64_binary(
            left,
            right,
            |left, right| Some(left.wrapping_mul(right)),
            MachineBinaryOp::Multiply,
        )
    }

    pub(crate) fn uint64_divide(left: Self, right: Self) -> Self {
        Self::uint64_binary(
            left,
            right,
            checked_uint64_divide_const,
            MachineBinaryOp::Divide,
        )
    }

    pub(crate) fn uint64_remainder(left: Self, right: Self) -> Self {
        Self::uint64_binary(
            left,
            right,
            checked_uint64_remainder_const,
            MachineBinaryOp::Remainder,
        )
    }

    pub(crate) fn uint64_shift_left(left: Self, right: Self) -> Self {
        match (uint64_constant(&left), int64_shift_count_constant(&right)) {
            (Some(left), Some(count)) if count < 64 => {
                Self::uint64_constant(left.wrapping_shl(count))
            }
            _ => Self::written_binary(
                MachineIntegerType::UInt64,
                MachineBinaryOp::ShiftLeft,
                left,
                right,
            ),
        }
    }

    pub(crate) fn uint64_logical_shift_right(left: Self, right: Self) -> Self {
        match (uint64_constant(&left), int64_shift_count_constant(&right)) {
            (Some(left), Some(count)) if count < 64 => Self::uint64_constant(left >> count),
            _ => Self::written_binary(
                MachineIntegerType::UInt64,
                MachineBinaryOp::ShiftRight,
                left,
                right,
            ),
        }
    }

    pub(crate) fn uint64_bitwise_and(left: Self, right: Self) -> Self {
        // Masking a masked term masks by the intersection, an exact bit
        // identity that keeps tag arithmetic such as `(w & 1) & ~1` in a
        // shape the decision rules recognize.
        if let (
            Self::RetainedBinary {
                format: MachineIntegerType::UInt64,
                op: MachineBinaryOp::BitwiseAnd,
                left: inner_left,
                right: inner_right,
            },
            Some(outer),
        ) = (&left, right.uint64_as_const())
        {
            match (inner_left.uint64_as_const(), inner_right.uint64_as_const()) {
                (None, Some(inner)) => {
                    return Self::uint64_bitwise_and(
                        inner_left.as_ref().clone(),
                        Self::uint64_constant(inner & outer),
                    );
                }
                (Some(inner), None) => {
                    return Self::uint64_bitwise_and(
                        inner_right.as_ref().clone(),
                        Self::uint64_constant(inner & outer),
                    );
                }
                _ => {}
            }
        }
        if right.uint64_as_const() == Some(0) || left.uint64_as_const() == Some(0) {
            return Self::uint64_constant(0);
        }
        // A mask distributes over an or with a constant: `(x | c) & m` is
        // `(x & m) | (c & m)`, so a tag set inside the mask reads back.
        if let (
            Self::RetainedBinary {
                format: MachineIntegerType::UInt64,
                op: MachineBinaryOp::BitwiseOr,
                left: inner_left,
                right: inner_right,
            },
            Some(mask),
        ) = (&left, right.uint64_as_const())
        {
            let inner = match (inner_left.uint64_as_const(), inner_right.uint64_as_const()) {
                (None, Some(constant)) => Some((inner_left.as_ref().clone(), constant)),
                (Some(constant), None) => Some((inner_right.as_ref().clone(), constant)),
                _ => None,
            };
            if let Some((other, constant)) = inner {
                return Self::uint64_bitwise_or(
                    Self::uint64_bitwise_and(other, Self::uint64_constant(mask)),
                    Self::uint64_constant(constant & mask),
                );
            }
        }
        match (uint64_constant(&left), uint64_constant(&right)) {
            (Some(left), Some(right)) => Self::uint64_constant(left & right),
            _ => Self::written_binary(
                MachineIntegerType::UInt64,
                MachineBinaryOp::BitwiseAnd,
                left,
                right,
            ),
        }
    }

    pub(crate) fn uint64_bitwise_or(left: Self, right: Self) -> Self {
        // An or with a constant that covers every bit a masked term can
        // have is that constant: `(x & m) | k` is `k` when `m` lies inside
        // `k`.
        if let (
            Self::RetainedBinary {
                format: MachineIntegerType::UInt64,
                op: MachineBinaryOp::BitwiseAnd,
                left: masked_left,
                right: masked_right,
            },
            Some(constant),
        ) = (&left, right.uint64_as_const())
            && let Some(mask) = masked_left
                .uint64_as_const()
                .or_else(|| masked_right.uint64_as_const())
            && mask & !constant == 0
        {
            return Self::uint64_constant(constant);
        }
        if left.uint64_as_const() == Some(0) {
            return right;
        }
        if right.uint64_as_const() == Some(0) {
            return left;
        }
        match (uint64_constant(&left), uint64_constant(&right)) {
            (Some(left), Some(right)) => Self::uint64_constant(left | right),
            _ => Self::written_binary(
                MachineIntegerType::UInt64,
                MachineBinaryOp::BitwiseOr,
                left,
                right,
            ),
        }
    }

    pub(crate) fn uint64_bitwise_xor(left: Self, right: Self) -> Self {
        match (uint64_constant(&left), uint64_constant(&right)) {
            (Some(left), Some(right)) => Self::uint64_constant(left ^ right),
            _ => Self::written_binary(
                MachineIntegerType::UInt64,
                MachineBinaryOp::BitwiseXor,
                left,
                right,
            ),
        }
    }

    pub(crate) fn uint64_bitwise_not(value: Self) -> Self {
        match uint64_constant(&value) {
            Some(value) => Self::uint64_constant(!value),
            None => Self::written_unary(
                MachineIntegerType::UInt64,
                MachineUnaryOp::BitwiseNot,
                value,
            ),
        }
    }
}

impl CompareRelation {
    /// Checked full-width guards for truncated index bounds and order.
    /// Order requires the upper endpoint to fit in the signed word range;
    /// low-word equality follows from exact full-width equality.
    pub(crate) fn uint64_index_order_guards(
        self,
        [left, right]: [MachineOperandView<'_>; 2],
    ) -> Option<[StoredConditionTerm; 2]> {
        use MachineIntegerType::UInt64;
        use MachineOperandView as V;
        fn literal(value: u64) -> KernelTerm {
            KernelTerm::machine_word(UInt64, u128::from(value))
        }
        fn low_word(input: V<'_>) -> Option<V<'_>> {
            let (MachineCastSpelling::UInt32From64, _, _, value) =
                input.written_input_view().cast()?
            else {
                return None;
            };
            Some(value)
        }
        fn word_constant(input: V<'_>) -> Option<u32> {
            let input = input.written_input_view();
            input.written_word32().or_else(|| input.word32_constant())
        }
        fn wide(input: V<'_>) -> Option<KernelTerm> {
            let input = input.written_input_view();
            let retain = |value| match value {
                V::Shared(root) => root.clone(),
                // An explicit declared name may also have a registered read.
                // Keep the name selected by the written low-word operand.
                V::Old(word) => KernelTerm::written_machine_operand(UInt64, word),
            };
            if let Some(value) = low_word(input) {
                return Some(retain(value));
            }
            if let Some(value) = input.written_word32() {
                return (value <= i32::MAX as u32).then(|| literal(u64::from(value)));
            }
            // The written rule admits only a low word on the left of the
            // signed 32-bit addition, even though addition is commutative.
            let (MachineIntegerType::Int32, MachineBinaryOp::Add, [left, right]) =
                input.binary()?
            else {
                return None;
            };
            let value = low_word(left)?;
            let addend = u64::from(word_constant(right)?);
            if let V::Old(value) = value {
                let sum = OldMachineTerm::uint64_add(
                    value.clone(),
                    OldMachineTerm::uint64_constant(addend),
                );
                return Some(retain(V::Old(&sum)));
            }
            if addend == 0 {
                return Some(retain(value));
            }
            if let Some((UInt64, MachineBinaryOp::Subtract, [inner, taken])) = value.binary()
                && matches!(taken.written_literal_bits(), Some((UInt64, bits)) if constant_u64(bits) == addend)
            {
                return Some(retain(inner));
            }
            if let Some(constant) = value.uint64_constant() {
                return Some(literal(constant.wrapping_add(addend)));
            }
            Some(KernelTerm::machine_binary_shared(
                UInt64,
                MachineBinaryOp::Add,
                [
                    retain(value).with_machine_observation_type(UInt64),
                    literal(addend),
                ],
            ))
        }
        let (a, b, relation) = match self {
            Self::Equal => {
                let [a, b] = [wide(left)?, wide(right)?];
                // Keep the written equality reductions for null and alignment.
                // The order guards below consume retained views throughout.
                return Some([
                    StoredConditionTerm::int64_equal(
                        V::Shared(&a).written_predicate_operand().into_owned(),
                        V::Shared(&b).written_predicate_operand().into_owned(),
                    ),
                    StoredConditionTerm::constant(true),
                ]);
            }
            Self::LessThan => (left, right, Self::LessThan),
            Self::GreaterThan => (right, left, Self::LessThan),
            Self::LessEqual => (left, right, Self::LessEqual),
            Self::GreaterEqual => (right, left, Self::LessEqual),
        };
        let order = |relation, a: &KernelTerm, b: &KernelTerm| {
            StoredConditionTerm::unsigned_word64_order_views(relation, V::Shared(a), V::Shared(b))
        };
        let signed_limit = || literal(i32::MAX as u64);
        if relation == Self::LessEqual && word_constant(a) == Some(0) {
            return Some([
                order(Self::LessEqual, &wide(b)?, &signed_limit()),
                StoredConditionTerm::constant(true),
            ]);
        }
        let a = wide(a)?;
        if relation == Self::LessEqual
            && let Some(limit) = word_constant(b)
            && limit <= i32::MAX as u32
        {
            return Some([
                order(Self::LessEqual, &a, &literal(u64::from(limit))),
                StoredConditionTerm::constant(true),
            ]);
        }
        let b = wide(b)?;
        Some([
            order(relation, &a, &b),
            order(Self::LessEqual, &b, &signed_limit()),
        ])
    }
}

#[cfg(test)]
mod index_order_guard_tests {
    use super::*;

    #[test]
    fn retained_index_guards_keep_the_selected_read_and_unsigned_order() {
        use CompareRelation::{GreaterEqual, GreaterThan, LessEqual, LessThan};
        use MachineIntegerType::{Int32, UInt64};
        use MachineOperandView::Shared;

        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new());
        let cell = Address::symbolic(Variable(1_007_020));
        let narrow = |root: KernelTerm| {
            KernelTerm::machine_cast_shared(MachineCastSpelling::UInt32From64, UInt64, Int32, root)
        };
        let bound = OldMachineTerm::uint64_constant(i32::MAX as u64);
        let zero = KernelTerm::machine_word(Int32, 0);
        let max = KernelTerm::machine_word(Int32, i32::MAX as u128);
        let out_of_range = KernelTerm::machine_word(Int32, i32::MAX as u128 + 1);
        let wide_variable = KernelTerm::variable(
            KernelType::Program(ProgramType::UInt64),
            Variable(1_007_021),
        );
        let variable = wide_variable.retained_machine_leaf().unwrap();
        let low_variable = narrow(wide_variable);

        for selected in [
            point.clone().for_exact_read(),
            point.for_indexed_cell_read(),
        ] {
            let read =
                KernelTerm::scalar_read_descriptor(UInt64, &selected, &cell, LoadKind::Bits64)
                    .unwrap();
            let low_read = narrow(read.clone());
            let native_read =
                OldMachineTerm::read_named(selected.clone(), cell.clone(), LoadKind::Bits64);
            let strict = [
                StoredConditionTerm::uint64_less_than(native_read.clone(), variable.clone()),
                StoredConditionTerm::uint64_less_equal(variable.clone(), bound.clone()),
            ];
            let bounded = [
                StoredConditionTerm::uint64_less_equal(native_read.clone(), bound.clone()),
                StoredConditionTerm::constant(true),
            ];
            let exports = KernelTermExport::machine_export_count();
            for (relation, operands, expected) in [
                (LessThan, [&low_read, &low_variable], &strict),
                (GreaterThan, [&low_variable, &low_read], &strict),
                (LessEqual, [&zero, &low_read], &bounded),
                (GreaterEqual, [&max, &low_read], &bounded),
            ] {
                let guards = relation
                    .uint64_index_order_guards(operands.map(Shared))
                    .unwrap();
                assert!(guards.iter().zip(expected).all(|(actual, expected)| {
                    actual
                        .producer_view()
                        .syntax_equal(expected.producer_view())
                }));
                let (UInt64, _, [selected_operand, _]) =
                    guards[0].producer_view().comparison().unwrap()
                else {
                    panic!("unsigned guard");
                };
                let Shared(root) = selected_operand else {
                    panic!("retained read");
                };
                assert_eq!(root.id(), read.id());
                let (at, address, kind) = selected_operand.written_read_point().unwrap();
                assert!(at.written_read_key() == selected.written_read_key());
                assert_eq!((address, kind), (cell.clone(), LoadKind::Bits64));
            }
            assert!(
                LessEqual
                    .uint64_index_order_guards([&low_read, &out_of_range].map(Shared))
                    .is_none()
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn retained_index_guards_keep_written_addition_and_refuse_other_shapes() {
        use CompareRelation::{LessEqual, LessThan};
        use MachineIntegerType::{Int32, UInt32, UInt64};
        use MachineOperandView::Shared;

        let _session = crate::kernel::VerificationSession::enter();
        let root = KernelTerm::variable(
            KernelType::Program(ProgramType::UInt64),
            Variable(1_007_022),
        );
        let native = root.retained_machine_leaf().unwrap();
        let two = KernelTerm::machine_word(UInt64, 2);
        let subtraction = KernelTerm::machine_binary_shared(
            UInt64,
            MachineBinaryOp::Subtract,
            [root.clone(), two],
        );
        let low = |root| {
            KernelTerm::machine_cast_shared(MachineCastSpelling::UInt32From64, UInt64, Int32, root)
        };
        let narrow_two = KernelTerm::machine_word(Int32, 2);
        let limit = KernelTerm::machine_word(Int32, 7);
        let add = |format, left, right| {
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [left, right])
        };
        let exports = KernelTermExport::machine_export_count();
        for (source, expected) in [
            (
                root.clone(),
                OldMachineTerm::uint64_add(native.clone(), OldMachineTerm::uint64_constant(2)),
            ),
            (subtraction, native),
        ] {
            let order = add(Int32, low(source.clone()), narrow_two.clone());
            let guards = LessEqual
                .uint64_index_order_guards([&order, &limit].map(Shared))
                .unwrap();
            let native = StoredConditionTerm::uint64_less_equal(
                expected,
                OldMachineTerm::uint64_constant(7),
            );
            assert!(
                guards[0]
                    .producer_view()
                    .syntax_equal(native.producer_view())
            );
            assert_eq!(guards[1].producer_view().constant(), Some(true));
            for refused in [
                add(Int32, narrow_two.clone(), low(source.clone())),
                add(UInt32, low(source.clone()), narrow_two.clone()),
                add(Int32, low(source), low(root.clone())),
            ] {
                assert!(
                    LessThan
                        .uint64_index_order_guards([&refused, &limit].map(Shared))
                        .is_none()
                );
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_index_guard_keeps_the_written_name_of_a_registered_read() {
        use MachineIntegerType::{Int32, UInt64};
        use MachineOperandView::Old;

        let _session = crate::kernel::VerificationSession::enter();
        let read = OldMachineTerm::read_named(
            ProgramPoint::starting_at(&SymbolicMemory::new()),
            Address::symbolic(Variable(1_007_023)),
            LoadKind::Bits64,
        );
        let (name, _) = crate::kernel::eval::load_variable_for_term(&read).unwrap();
        let low = OldMachineTerm::cast_node(
            MachineCastSpelling::UInt32From64,
            UInt64,
            Int32,
            OldMachineTerm::var(name),
        );
        let limit = OldMachineTerm::constant(7);
        let guards = CompareRelation::LessEqual
            .uint64_index_order_guards([Old(&low), Old(&limit)])
            .unwrap();
        let (UInt64, CompareRelation::LessEqual, [operand, _]) =
            guards[0].producer_view().comparison().unwrap()
        else {
            panic!("unsigned bound");
        };
        assert_eq!(operand.variable(), Some(&name));
        assert_eq!(operand.read_kind(), None);
    }
}

impl AddressOffset {
    /// Regroup two exact pointer displacements by full-width unsigned
    /// indices, `(p + a) + b` and `p + (a + b)`, only when the `uint64`
    /// addition `a + b` does not wrap: the returned condition,
    /// `to_integer(a) + to_integer(b) <= 18446744073709551615`, for the
    /// sum the regrouped side holds. Each
    /// displacement is one scaled unsigned 64-bit scalar or a nonnegative
    /// representable constant, at one stride. A full-width displacement is
    /// exact, so its byte offset is the index times the stride with no
    /// wrap of its own. A shared pointer base may precede them; other
    /// nested sums are refused.
    pub(crate) fn uint64_association_guard(&self, other: &Self) -> Option<StoredConditionTerm> {
        fn scalar(offset: &AddressOffset, width: i64) -> Option<SharedMachineIntegerTerm> {
            match offset.view() {
                OffsetView::Int64Scaled {
                    index,
                    byte_width,
                    unsigned: true,
                } if byte_width == width => Some(index),
                OffsetView::Constant(value) if value >= 0 && value % width == 0 => {
                    Some(SharedMachineIntegerTerm::index(
                        MachineIntegerType::Int64,
                        OldMachineTerm::uint64_constant((value / width) as u64),
                    ))
                }
                _ => None,
            }
        }
        for (expanded, indexed) in [(self, other), (other, self)] {
            let OffsetView::Add(left, right) = expanded.view() else {
                continue;
            };
            let (left, indexed) = match (left.view(), indexed.view()) {
                (OffsetView::Add(base, index), OffsetView::Add(other_base, sum))
                    if base == other_base =>
                {
                    (index, sum)
                }
                _ => (left, indexed),
            };
            let OffsetView::Int64Scaled {
                index: value,
                byte_width,
                unsigned: true,
            } = indexed.view()
            else {
                continue;
            };
            if byte_width <= 0 {
                continue;
            }
            let (Some(left), Some(right)) = (scalar(left, byte_width), scalar(right, byte_width))
            else {
                continue;
            };
            let children = [left.operand_view(), right.operand_view()]
                .map(|view| KernelTerm::retained_machine_operand(MachineIntegerType::UInt64, view));
            let raw = KernelTerm::machine_binary_shared(
                MachineIntegerType::UInt64,
                MachineBinaryOp::Add,
                children.clone(),
            );
            let Some(sum) = crate::kernel::proof::equality_rewrite::rebuild_normalized_machine_node(
                &raw, &children,
            ) else {
                continue;
            };
            let expected = KernelTerm::retained_machine_operand(
                MachineIntegerType::UInt64,
                value.operand_view(),
            );
            if crate::kernel::shared_machine_syntax_equal(&sum, &expected) {
                // `to_integer(a) + to_integer(b) <= 18446744073709551615`:
                // the sum's integer value fits a `uint64`.
                let integer = |term: &SharedMachineIntegerTerm| {
                    term.written_root()
                        .map_or_else(|| term.operand_view(), MachineOperandView::Shared)
                        .observe(MachineIntegerType::UInt64)
                        .map(SharedIntegerTerm::from)
                };
                return Some(IntegerComparisonOperator::LessEqual.written_lookup(
                    &IntegerTerm::Add(integer(&left)?, integer(&right)?).into(),
                    &IntegerTerm::Constant(num_bigint::BigInt::from(u64::MAX)).into(),
                ));
            }
        }
        None
    }

    /// Regroup two exact pointer displacements into one signed-word index
    /// only when that index addition does not wrap. Each displacement is one
    /// scaled scalar or a representable constant. A shared pointer base may
    /// precede them; other nested sums and full-width indices are refused.
    pub(crate) fn int32_association_guard(
        &self,
        other: &Self,
    ) -> Option<[SharedMachineIntegerTerm; 2]> {
        fn scalar(offset: &AddressOffset, width: i64) -> Option<SharedMachineIntegerTerm> {
            match offset.view() {
                OffsetView::Int32Scaled { index, byte_width } if byte_width == width => Some(index),
                OffsetView::Constant(value) if value % width == 0 => {
                    i32::try_from(value / width).ok().map(|value| {
                        SharedMachineIntegerTerm::index(
                            MachineIntegerType::Int32,
                            OldMachineTerm::constant(value as u32),
                        )
                    })
                }
                _ => None,
            }
        }
        for (expanded, indexed) in [(self, other), (other, self)] {
            let OffsetView::Add(left, right) = expanded.view() else {
                continue;
            };
            // Source pointers can carry a symbolic byte offset before the
            // selected index. Cancel only an identical leading base, without
            // consulting aliases or traversing unrelated offset addends.
            let (left, indexed) = match (left.view(), indexed.view()) {
                (OffsetView::Add(base, index), OffsetView::Add(other_base, sum))
                    if base == other_base =>
                {
                    (index, sum)
                }
                _ => (left, indexed),
            };
            let OffsetView::Int32Scaled {
                index: value,
                byte_width,
            } = indexed.view()
            else {
                continue;
            };
            if !(byte_width > 0 && byte_width <= i64::from(u32::MAX)) {
                continue;
            }
            let (Some(left), Some(right)) = (scalar(left, byte_width), scalar(right, byte_width))
            else {
                continue;
            };
            let children = [left.operand_view(), right.operand_view()]
                .map(|view| KernelTerm::retained_machine_operand(MachineIntegerType::Int32, view));
            let raw = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                children.clone(),
            );
            let sum = crate::kernel::proof::equality_rewrite::rebuild_normalized_machine_node(
                &raw, &children,
            )?;
            let expected = KernelTerm::retained_machine_operand(value.ty(), value.operand_view());
            if crate::kernel::shared_machine_syntax_equal(&sum, &expected) {
                return Some([left, right]);
            }
        }
        None
    }
}

impl StoredConditionTerm {
    /// Compare the numeric words of two pointers with the ordinary word-equality folds.
    pub(in crate::kernel) fn numeric_pointer_address_equal(a: &Address, b: &Address) -> Self {
        Self::from_root(
            KernelTermImport::for_exact_field_inputs()
                .integer_address_equality(MachineIntegerType::Int64, [a.shared(), b.shared()]),
        )
        .expect("Boolean address comparison")
    }

    /// The program pointer reduction compares integer-derived addresses as unsigned words.
    pub(crate) fn reduced_pointer_equal(left: &Pointer, right: &Pointer) -> StoredConditionTerm {
        if matches!(
            left.equality_kind(right),
            PointerEqualityKind::IntegerAddress
        ) {
            return Self::numeric_pointer_address_equal(left.address(), right.address());
        }
        StoredConditionTerm::pointer_equal(left, right)
    }

    pub(crate) fn int64_equal(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        if left == right {
            return Self::constant(true);
        }
        match distinct_word64_equality(left, right) {
            Word64Equality::Constant(value) => Self::constant(value),
            Word64Equality::Null(address) => {
                StoredConditionTerm::address_equal(&address, &Address::null())
            }
            Word64Equality::Alignment(condition) => condition,
            Word64Equality::Words(left, right) => Self::written_word_comparison(
                MachineIntegerType::Int64,
                CompareRelation::Equal,
                &left,
                &right,
            ),
        }
    }

    /// The written zero test used by an LP64 integer-to-pointer cast.
    pub(in crate::kernel) fn pointer_word_is_zero(word: MachineOperandView<'_>) -> Self {
        let zero = OldMachineTerm::uint64_constant(0);
        if let MachineOperandView::Old(word) = word {
            return Self::uint64_equal(word.clone(), zero);
        }
        if let Some(address) = word
            .integer_address()
            .and_then(|address| address.written().ok())
        {
            return Self::address_equal(address, &Address::null());
        }
        if let Some(bits) = word
            .int64_constant()
            .map(|bits| bits as u64)
            .or_else(|| written_uint64_constant(word))
        {
            return Self::constant(bits == 0);
        }
        let zero = MachineOperandView::Old(&zero);
        if let Some((address, alignment)) = word64_alignment([word, zero]) {
            return Self::from_root(KernelTerm::word64_pointer_alignment(address, alignment))
                .expect("alignment is Boolean");
        }
        Self::written_machine_comparison(
            MachineIntegerType::Int64,
            CompareRelation::Equal,
            [word, zero],
        )
    }

    /// [`Self::int64_equal`] over operand views: a written pair takes the
    /// written constructor; otherwise the same null, constant and alignment
    /// folds read the views, and a remaining equality keeps both roots.
    pub(in crate::kernel) fn word64_equal_views(operands: [MachineOperandView<'_>; 2]) -> Self {
        if let [
            MachineOperandView::Old(left),
            MachineOperandView::Old(right),
        ] = operands
        {
            return Self::int64_equal(left.clone(), right.clone());
        }
        let [left, right] = operands;
        for (pointer, other) in [(left, right), (right, left)] {
            if let Some(address) = pointer
                .integer_address()
                .and_then(|address| address.written().ok())
                && other.uint64_constant() == Some(0)
            {
                return Self::address_equal(address, &Address::null());
            }
        }
        let bits = |word: MachineOperandView<'_>| {
            word.uint64_constant()
                .or_else(|| word.int64_constant().map(|value| value as u64))
        };
        if let (Some(a), Some(b)) = (bits(left), bits(right)) {
            return Self::constant(a == b);
        }
        if let Some((address, alignment)) = word64_alignment(operands) {
            return Self::from_root(KernelTerm::word64_pointer_alignment(address, alignment))
                .expect("alignment is Boolean");
        }
        Self::written_machine_comparison(
            MachineIntegerType::Int64,
            CompareRelation::Equal,
            operands,
        )
    }

    /// 64-bit equality reads no sign, so it is [`Self::int64_equal`].
    pub(crate) fn uint64_equal(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::int64_equal(left, right)
    }

    fn unsigned_word64_order(
        relation: CompareRelation,
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> Self {
        Self::unsigned_word64_order_views(
            relation,
            MachineOperandView::Old(&left),
            MachineOperandView::Old(&right),
        )
    }

    pub(crate) fn unsigned_word64_order_views(
        relation: CompareRelation,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> Self {
        Self::unsigned_word64_order_with(relation, left, right, MachineOperandView::uint64_constant)
    }

    /// Build a guard with the legacy written unsigned reading while retaining
    /// the original operands when the guard remains symbolic.
    pub(in crate::kernel) fn written_unsigned_word64_order_views(
        relation: CompareRelation,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> Self {
        Self::unsigned_word64_order_with(relation, left, right, written_uint64_constant)
    }

    fn unsigned_word64_order_with<'a>(
        relation: CompareRelation,
        left: MachineOperandView<'a>,
        right: MachineOperandView<'a>,
        constant: impl Fn(MachineOperandView<'a>) -> Option<u64>,
    ) -> Self {
        let b = constant(right.written_input_view());
        if relation.proved_by_unsigned_word64_mask(left.written_input_view(), b) {
            return Self::constant(true);
        }
        let a = constant(left.written_input_view());
        if let (Some(a), Some(b)) = (a, b) {
            return Self::constant(relation.holds(a, b));
        }
        if let Some(truth) = relation.unsigned_word64_endpoint(a, b) {
            return Self::constant(truth);
        }
        match (left, right) {
            (MachineOperandView::Old(a), MachineOperandView::Old(b)) => {
                Self::written_word_comparison(MachineIntegerType::UInt64, relation, a, b)
            }
            _ => Self::written_machine_comparison(
                MachineIntegerType::UInt64,
                relation,
                [left, right],
            ),
        }
    }

    pub(crate) fn uint64_less_than(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::unsigned_word64_order(CompareRelation::LessThan, left, right)
    }

    pub(crate) fn uint64_less_equal(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::unsigned_word64_order(CompareRelation::LessEqual, left, right)
    }

    pub(crate) fn uint64_greater_than(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::unsigned_word64_order(CompareRelation::GreaterThan, left, right)
    }

    pub(crate) fn uint64_greater_equal(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::unsigned_word64_order(CompareRelation::GreaterEqual, left, right)
    }
}

impl StoredConditionTerm {
    /// The pointer condition that decides an address comparison. Equal
    /// pointers have equal addresses, and an address is zero exactly when its
    /// pointer is null. Equal addresses do not make equal pointers (a pointer
    /// one past an object may have the next object's address), so this only
    /// decides the comparison and never replaces it as a fact
    /// (`StoredConditionTerm::int64_equal`). Any other address-versus-integer
    /// comparison stays undecided: an integer with no pointer origin never
    /// proves or refutes identity with an allocation.
    pub(crate) fn address_equality_as_pointer_equality(
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> Option<StoredConditionTerm> {
        match (left, right) {
            (OldMachineTerm::IntegerAddress(left, _), OldMachineTerm::IntegerAddress(right, _)) => {
                Some(StoredConditionTerm::address_equal(left, right))
            }
            (OldMachineTerm::IntegerAddress(pointer, _), other)
            | (other, OldMachineTerm::IntegerAddress(pointer, _))
                if other.uint64_as_const() == Some(0) =>
            {
                Some(StoredConditionTerm::address_equal(
                    pointer,
                    &Address::null(),
                ))
            }
            _ => None,
        }
    }

    /// `address(pointer) & (alignment - 1) == 0`: the low address bits are
    /// zero. This is the kernel form of the spec proposition
    /// `aligned(pointer, alignment)`; `alignment` must be a power of two.
    pub(crate) fn pointer_aligned(pointer: Address, alignment: u64) -> StoredConditionTerm {
        debug_assert!(alignment.is_power_of_two());
        if alignment == 1 || pointer == Address::null() {
            return StoredConditionTerm::constant(true);
        }
        StoredConditionTerm::from_root(KernelTerm::word64_pointer_alignment(&pointer, alignment))
            .expect("alignment is Boolean")
    }
}

impl ProgramType {
    #[cfg(test)]
    pub(crate) fn function_pointer_signature(
        return_type: Self,
        parameter_types: &[Self],
    ) -> CallbackSignature {
        Self::qualified_function_pointer_signature(
            return_type,
            false,
            &parameter_types
                .iter()
                .map(|&ty| (ty, false))
                .collect::<Vec<_>>(),
        )
    }

    pub(crate) fn qualified_function_pointer_signature(
        return_type: Self,
        return_constant: bool,
        parameters: &[(Self, bool)],
    ) -> CallbackSignature {
        Self::qualified_function_pointer_signature_with_exceptional_outcome(
            return_type,
            return_constant,
            parameters,
            ExceptionalSignature::None,
        )
    }

    pub(crate) fn qualified_function_pointer_signature_with_exceptional_outcome(
        return_type: Self,
        return_constant: bool,
        parameters: &[(Self, bool)],
        exceptional_signature: ExceptionalSignature,
    ) -> CallbackSignature {
        // Exact base-46 digits: twenty-three modeled types, each with a pointee-const
        // bit. The leading one distinguishes arities. Fourteen digits plus
        // the sentinel use fewer than 79 bits, preserving the 13-parameter
        // capacity without truncation or probabilistic identities.
        fn code(program_type: ProgramType, constant: bool) -> Option<u128> {
            if constant && !program_type.is_object_pointer() {
                return None;
            }
            Some(
                match program_type {
                    // A function pointer over an abstract type is not encoded.
                    ProgramType::Parameter(_) | ProgramType::ParameterPointer(_) => return None,
                    ProgramType::Void => 0,
                    ProgramType::Bool => 19,
                    ProgramType::VoidPointer => 20,
                    ProgramType::Int32 => 1,
                    ProgramType::UInt8 => 2,
                    ProgramType::UInt32 => 3,
                    ProgramType::Int32Pointer => 4,
                    ProgramType::UInt8Pointer => 5,
                    ProgramType::Int32PointerPointer => 6,
                    ProgramType::UInt8PointerPointer => 7,
                    ProgramType::Int8 => 21,
                    ProgramType::Int16 => 8,
                    ProgramType::UInt16 => 9,
                    ProgramType::Int64 => 10,
                    ProgramType::UInt64 => 11,
                    ProgramType::Int8Pointer => 22,
                    ProgramType::Int16Pointer => 12,
                    ProgramType::UInt16Pointer => 13,
                    ProgramType::UInt32Pointer => 14,
                    ProgramType::Int64Pointer => 15,
                    ProgramType::UInt64Pointer => 16,
                    ProgramType::Float32 => 17,
                    ProgramType::Float64 => 18,
                    ProgramType::Int128
                    | ProgramType::UInt128
                    | ProgramType::Int128Pointer
                    | ProgramType::UInt128Pointer
                    | ProgramType::Int8PointerPointer
                    | ProgramType::Int8Array(_) => {
                        return None;
                    }
                    ProgramType::Int16PointerPointer
                    | ProgramType::UInt16PointerPointer
                    | ProgramType::UInt32PointerPointer
                    | ProgramType::Int128PointerPointer
                    | ProgramType::Int64PointerPointer
                    | ProgramType::UInt128PointerPointer
                    | ProgramType::UInt64PointerPointer
                    | ProgramType::FunctionPointer(_)
                    | ProgramType::Int32Array(_)
                    | ProgramType::UInt8Array(_)
                    | ProgramType::Int16Array(_)
                    | ProgramType::UInt16Array(_)
                    | ProgramType::UInt32Array(_)
                    | ProgramType::Int128Array(_)
                    | ProgramType::Int64Array(_)
                    | ProgramType::UInt128Array(_)
                    | ProgramType::UInt64Array(_)
                    | ProgramType::Float32Pointer
                    | ProgramType::Float64Pointer
                    | ProgramType::Float32PointerPointer
                    | ProgramType::Float64PointerPointer
                    | ProgramType::Float32Array(_)
                    | ProgramType::Float64Array(_)
                    | ProgramType::PointerArray(_, _)
                    | ProgramType::VoidPointerPointer
                    // No C callback passes a wide pointer.
                    | ProgramType::SlicePointer(_)
                    // Click's untyped pointer is a specification type; no
                    // callback signature names it.
                    | ProgramType::Pointer => {
                        return None;
                    }
                } + if constant { 23 } else { 0 },
            )
        }

        if parameters.len() > 13 {
            return CallbackSignature::UNSPECIFIED;
        }
        let Some(return_code) = code(return_type, return_constant) else {
            return CallbackSignature::UNSPECIFIED;
        };
        let mut signature = 46 + return_code;
        for &(parameter_type, constant) in parameters {
            let Some(parameter_code) = code(parameter_type, constant) else {
                return CallbackSignature::UNSPECIFIED;
            };
            signature = signature * 46 + parameter_code;
        }
        // Ordinary callback signatures occupy fewer than 79 bits. Reserve a
        // high bit for the closed int32 exceptional channel so non-throwing
        // encodings cannot collide with it.
        let signature = match exceptional_signature {
            ExceptionalSignature::None => signature,
            ExceptionalSignature::Int32 => signature | (1u128 << 79),
            ExceptionalSignature::Opaque(_) => return CallbackSignature::UNSPECIFIED,
        };
        CallbackSignature::from_encoded(signature)
    }

    pub fn is_pointer(self) -> bool {
        self.pointee_type().is_some()
            || matches!(
                self,
                Self::VoidPointer | Self::Pointer | Self::FunctionPointer(_)
            )
    }

    pub(crate) fn is_object_pointer(self) -> bool {
        self.is_pointer() && !matches!(self, Self::FunctionPointer(_))
    }

    /// Whether a pointer of type `self` is a value of type `other`. `void *`
    /// converts to and from any object pointer type; so does Click's
    /// untyped [`Self::Pointer`], which states no pointee type at all.
    pub(crate) fn pointer_types_compatible(self, other: Self) -> bool {
        let untyped = |ty| matches!(ty, Self::VoidPointer | Self::Pointer);
        self == other
            || (self.is_object_pointer()
                && other.is_object_pointer()
                && (untyped(self) || untyped(other)))
    }

    pub(crate) fn pointer_to(self) -> Option<Self> {
        match self {
            Self::Parameter(parameter) => Some(Self::ParameterPointer(parameter)),
            Self::ParameterPointer(_) => None,
            Self::Bool => None,
            Self::Int8 => Some(Self::Int8Pointer),
            Self::Int16 => Some(Self::Int16Pointer),
            Self::Int32 => Some(Self::Int32Pointer),
            Self::UInt8 => Some(Self::UInt8Pointer),
            Self::UInt16 => Some(Self::UInt16Pointer),
            Self::UInt32 => Some(Self::UInt32Pointer),
            Self::Int64 => Some(Self::Int64Pointer),
            Self::Int128 => Some(Self::Int128Pointer),
            Self::UInt64 => Some(Self::UInt64Pointer),
            Self::UInt128 => Some(Self::UInt128Pointer),
            Self::Float32 => Some(Self::Float32Pointer),
            Self::Float64 => Some(Self::Float64Pointer),
            Self::Int8Pointer => Some(Self::Int8PointerPointer),
            Self::Int16Pointer => Some(Self::Int16PointerPointer),
            Self::UInt16Pointer => Some(Self::UInt16PointerPointer),
            Self::Int32Pointer => Some(Self::Int32PointerPointer),
            Self::UInt8Pointer => Some(Self::UInt8PointerPointer),
            Self::UInt32Pointer => Some(Self::UInt32PointerPointer),
            Self::Int64Pointer => Some(Self::Int64PointerPointer),
            Self::Int128Pointer => Some(Self::Int128PointerPointer),
            Self::UInt64Pointer => Some(Self::UInt64PointerPointer),
            Self::UInt128Pointer => Some(Self::UInt128PointerPointer),
            Self::Float32Pointer => Some(Self::Float32PointerPointer),
            Self::Float64Pointer => Some(Self::Float64PointerPointer),
            Self::VoidPointer => Some(Self::VoidPointerPointer),
            Self::Int8PointerPointer | Self::Int8Array(_) => None,
            // A pointer to a `Pointer` cell is itself a `Pointer`, not a
            // type of its own; no pointer-to-`Pointer` type exists.
            Self::Pointer => None,
            Self::Void
            | Self::VoidPointerPointer
            | Self::Int16PointerPointer
            | Self::UInt16PointerPointer
            | Self::Int32PointerPointer
            | Self::UInt8PointerPointer
            | Self::UInt32PointerPointer
            | Self::Int128PointerPointer
            | Self::Int64PointerPointer
            | Self::UInt128PointerPointer
            | Self::UInt64PointerPointer
            | Self::FunctionPointer(_)
            | Self::Int32Array(_)
            | Self::UInt8Array(_)
            | Self::Int16Array(_)
            | Self::UInt16Array(_)
            | Self::UInt32Array(_)
            | Self::Int128Array(_)
            | Self::Int64Array(_)
            | Self::UInt128Array(_)
            | Self::UInt64Array(_)
            | Self::Float32PointerPointer
            | Self::Float64PointerPointer
            | Self::Float32Array(_)
            | Self::Float64Array(_) => None,
            Self::PointerArray(_, _) => None,
            // No pointer-to-slice-pointer type exists yet.
            Self::SlicePointer(_) => None,
        }
    }

    /// Whether this is a wide pointer type, whose values carry an element
    /// count ([`ProgramType::SlicePointer`]).
    pub(crate) fn is_slice_pointer(self) -> bool {
        matches!(self, Self::SlicePointer(_))
    }

    /// `unsigned char *` or `signed char *` (plain `char *` is one of them).
    pub(crate) fn is_character_pointer(self) -> bool {
        matches!(self, Self::UInt8Pointer | Self::Int8Pointer)
    }

    /// Whether `self` and `other` are pointers to the two signednesses of
    /// one integer width, or the same pointer type: GCC and Clang convert
    /// between them with at most a `-Wpointer-sign` warning, and C11 6.5p7
    /// lets the signed or unsigned type corresponding to an object's type
    /// read it. A load through either reads the cell's bits in its own
    /// signedness ([`Self::read_cell`]).
    pub(crate) fn is_signedness_view_of(self, other: Self) -> bool {
        let width_class = |ty| match ty {
            Self::Int8Pointer | Self::UInt8Pointer => Some(1),
            Self::Int16Pointer | Self::UInt16Pointer => Some(2),
            Self::Int32Pointer | Self::UInt32Pointer => Some(4),
            Self::Int64Pointer | Self::UInt64Pointer => Some(8),
            _ => None,
        };
        self == other || width_class(self).is_some_and(|width| width_class(other) == Some(width))
    }

    /// The value a load of this type reads from a cell holding `stored`, or
    /// `None` when the cell holds nothing this load can read.
    ///
    /// A load reads a cell of its own kind as stored ([`Self::accepts`]).
    /// The one other read is through the integer type of the other
    /// signedness and the same width (C11 6.5p7), which GCC and Clang allow
    /// through a pointer conversion with at most a `-Wpointer-sign`
    /// warning: the load reads the cell's bits in its own signedness. A
    /// 32-bit read is the sign cast σ of the stored word (rule K5), as the
    /// kernel's own C conversion between `int` and `unsigned int` is; a
    /// 64-bit term uses the bit-preserving conversions between its two typed
    /// carriers. Narrower terms are their extended values, so
    /// the read is the modular conversion between the two types, as for
    /// bytes below.
    ///
    /// For bytes, a one-byte character load reads a one-byte integer cell
    /// of the other signedness as the same eight bits. An `unsigned char` load of a `signed char`
    /// cell holding `t` reads `t mod 256`; a `signed char` load of an
    /// `unsigned char` cell holding `u` reads the two's-complement value of
    /// `u`'s eight bits. Both are the modular conversion between the two
    /// byte types, so a constant is folded and a symbolic value keeps an
    /// explicit conversion term; nothing about the cell is guessed.
    pub(crate) fn read_cell(self, stored: &ProgramValue) -> Option<ProgramValue> {
        if self.accepts(stored) {
            return Some(stored.clone());
        }
        let reinterpret = |source, destination, term: &OldMachineTerm| {
            OldMachineTerm::machine_integer_cast(source, destination, term.clone())
        };
        match (self, stored) {
            (Self::UInt8, ProgramValue::Int8(_))
            | (Self::Int8, ProgramValue::UInt8(_))
            | (Self::UInt16, ProgramValue::Int16(_))
            | (Self::Int16, ProgramValue::UInt16(_)) => {
                let (source, operand) = stored.written_integer_operand()?;
                let destination = MachineIntegerType::from_program_type(self)?;
                let word = operand.written_predicate_operand();
                crate::kernel::wrap_exact_machine_value(
                    destination,
                    reinterpret(source, destination, &word),
                )
            }
            // Rule K5: the four bytes read in the other signedness are the
            // stored word under the sign cast σ.
            (Self::UInt32, ProgramValue::Int32(_)) | (Self::Int32, ProgramValue::UInt32(_)) => {
                let (source, operand) = stored.written_integer_operand()?;
                let destination = MachineIntegerType::from_program_type(self)?;
                let value = crate::kernel::ExecutionValue::Native(stored.clone());
                if let Some(root) = crate::kernel::spec::execution_machine_cast(
                    &value,
                    destination,
                    crate::kernel::IntegerCastMode::Modulo,
                ) && let Some(value) = ProgramValue::from_word32_root(&root)
                {
                    return Some(value);
                }
                let word = operand.try_written_predicate_operand().ok()?.into_owned();
                wrap_exact_machine_value(
                    destination,
                    OldMachineTerm::sign_cast32(source, destination, word),
                )
            }
            (Self::UInt64, ProgramValue::Int64(_)) => {
                crate::kernel::machine_integer::conversion::convert_value(
                    stored.clone(),
                    MachineIntegerType::UInt64,
                )
            }
            (Self::Int64, ProgramValue::UInt64(_)) => {
                let term = crate::kernel::spec::program_value_bitvector_term(stored)?;
                wrap_exact_machine_value(
                    MachineIntegerType::Int64,
                    OldMachineTerm::int64_from_uint64_bits(term),
                )
            }
            _ => None,
        }
    }

    pub(crate) fn accepts(self, value: &ProgramValue) -> bool {
        match (self, value.numeric_value()) {
            (Self::Int128, ProgramValue::Int128(term)) => MachineIntegerType::Int128
                .accepts_wide_operand(MachineOperandView::Shared(term.operand_root())),
            (Self::UInt128, ProgramValue::UInt128(term)) => MachineIntegerType::UInt128
                .accepts_wide_operand(MachineOperandView::Shared(term.operand_root())),
            (Self::Int8, ProgramValue::Int8(_)) => true,
            (Self::Parameter(name), ProgramValue::Parameter(term)) => {
                term.algebraic_type == name.algebraic_type()
            }
            (Self::Void, ProgramValue::Void)
            | (Self::Bool, ProgramValue::Bool(_))
            | (Self::Int16, ProgramValue::Int16(_))
            | (Self::Int32, ProgramValue::Int32(_))
            | (Self::UInt8, ProgramValue::UInt8(_))
            | (Self::UInt16, ProgramValue::UInt16(_))
            | (Self::Int64, ProgramValue::Int64(_))
            | (Self::UInt64, ProgramValue::UInt64(_))
            | (Self::Float32, ProgramValue::Float32(_))
            | (Self::Float64, ProgramValue::Float64(_))
            | (Self::UInt32, ProgramValue::UInt32(_)) => true,
            (target, ProgramValue::Pointer(pointer))
                if target.is_pointer() || target.is_slice_pointer() =>
            {
                target.accepts_pointer(pointer)
            }
            _ => false,
        }
    }

    /// Whether a value of this pointer type may hold `pointer`.
    pub(crate) fn accepts_pointer(self, pointer: &Pointer) -> bool {
        // A wide pointer is a value of its own slice pointer type only:
        // a thin pointer is never one, and a slice pointer never
        // converts implicitly to another type.
        if let Self::SlicePointer(_) = self {
            return pointer.is_wide() && pointer.program_type() == self;
        }
        pointer.is_null()
            || (pointer.program_type().pointer_types_compatible(self)
                && if self.is_function_pointer() {
                    pointer.base.is_function() || pointer.address().as_loaded_value().is_some()
                } else {
                    !pointer.base.is_function()
                })
    }

    /// The LP64 alignment of an object of this type: scalar and pointer
    /// widths, or the element width of an array.
    pub(crate) fn abi_alignment(self) -> u32 {
        match self {
            Self::Int32Array(_) | Self::UInt32Array(_) | Self::Float32Array(_) => 4,
            Self::UInt8Array(_) => 1,
            Self::Int8Array(_) => 1,
            Self::Int16Array(_) | Self::UInt16Array(_) => 2,
            Self::Int64Array(_) | Self::UInt64Array(_) | Self::Float64Array(_) => 8,
            Self::PointerArray(_, _) => 8,
            Self::Int128 | Self::UInt128 | Self::Int128Array(_) | Self::UInt128Array(_) => 16,
            scalar => scalar.byte_width().min(C_POINTER_BYTE_WIDTH),
        }
    }

    pub fn byte_width(self) -> u32 {
        match self {
            // An abstract value stored in memory, as a generic struct's
            // field, takes a word: no program reads its bytes, so its
            // width is the model's choice. A local holds one in its binding.
            Self::Parameter(_) => ABSTRACT_VALUE_WIDTH,
            Self::ParameterPointer(_) => C_POINTER_BYTE_WIDTH,
            Self::Void => 0,
            Self::Bool => 1,
            Self::VoidPointer => C_POINTER_BYTE_WIDTH,
            Self::VoidPointerPointer => C_POINTER_BYTE_WIDTH,
            Self::Pointer => C_POINTER_BYTE_WIDTH,
            Self::Int8 => 1,
            Self::Int16 => 2,
            Self::Int32 => 4,
            Self::UInt8 => 1,
            Self::UInt16 => 2,
            Self::UInt32 => 4,
            Self::Int64 => 8,
            Self::UInt64 => 8,
            Self::Int128 | Self::UInt128 => 16,
            Self::Float32 => 4,
            Self::Float64 => 8,
            Self::Int8Pointer => C_POINTER_BYTE_WIDTH,
            Self::Int16Pointer => C_POINTER_BYTE_WIDTH,
            Self::Int32Pointer => C_POINTER_BYTE_WIDTH,
            Self::UInt8Pointer => C_POINTER_BYTE_WIDTH,
            Self::UInt16Pointer => C_POINTER_BYTE_WIDTH,
            Self::UInt32Pointer => C_POINTER_BYTE_WIDTH,
            Self::Int64Pointer => C_POINTER_BYTE_WIDTH,
            Self::Int128Pointer => C_POINTER_BYTE_WIDTH,
            Self::UInt64Pointer => C_POINTER_BYTE_WIDTH,
            Self::UInt128Pointer => C_POINTER_BYTE_WIDTH,
            Self::Float32Pointer => C_POINTER_BYTE_WIDTH,
            Self::Float64Pointer => C_POINTER_BYTE_WIDTH,
            Self::Int8PointerPointer => C_POINTER_BYTE_WIDTH,
            Self::Int16PointerPointer => C_POINTER_BYTE_WIDTH,
            Self::Int32PointerPointer => C_POINTER_BYTE_WIDTH,
            Self::UInt8PointerPointer => C_POINTER_BYTE_WIDTH,
            Self::UInt16PointerPointer => C_POINTER_BYTE_WIDTH,
            Self::UInt32PointerPointer => C_POINTER_BYTE_WIDTH,
            Self::Int64PointerPointer => C_POINTER_BYTE_WIDTH,
            Self::Int128PointerPointer => C_POINTER_BYTE_WIDTH,
            Self::UInt64PointerPointer => C_POINTER_BYTE_WIDTH,
            Self::UInt128PointerPointer => C_POINTER_BYTE_WIDTH,
            Self::Float32PointerPointer => C_POINTER_BYTE_WIDTH,
            Self::Float64PointerPointer => C_POINTER_BYTE_WIDTH,
            Self::FunctionPointer(_) => C_POINTER_BYTE_WIDTH,
            Self::Int32Array(length) => length.saturating_mul(4),
            Self::UInt8Array(length) => length,
            Self::Int8Array(length) => length,
            Self::Int16Array(length) | Self::UInt16Array(length) => length.saturating_mul(2),
            Self::UInt32Array(length) => length.saturating_mul(4),
            Self::Int64Array(length) | Self::UInt64Array(length) => length.saturating_mul(8),
            Self::Float32Array(length) => length.saturating_mul(4),
            Self::Float64Array(length) => length.saturating_mul(8),
            Self::Int128Array(length) | Self::UInt128Array(length) => length.saturating_mul(16),
            Self::PointerArray(_, length) => length.saturating_mul(C_POINTER_BYTE_WIDTH),
            Self::SlicePointer(_) => WIDE_POINTER_BYTE_WIDTH,
        }
    }

    pub(crate) fn supports_scalar_array_write(self, copy: bool) -> bool {
        matches!(self, Self::Int32 | Self::UInt8 | Self::UInt32)
            || (!copy
                && (MachineIntegerType::from_program_type(self).is_some()
                    || matches!(self, Self::Float32 | Self::Float64)))
    }

    pub(crate) fn array_element_type(self) -> Option<Self> {
        Some(match self {
            Self::Int8Array(_) => Self::Int8,
            Self::UInt8Array(_) => Self::UInt8,
            Self::Int16Array(_) => Self::Int16,
            Self::UInt16Array(_) => Self::UInt16,
            Self::Int32Array(_) => Self::Int32,
            Self::UInt32Array(_) => Self::UInt32,
            Self::Int64Array(_) => Self::Int64,
            Self::UInt64Array(_) => Self::UInt64,
            Self::Int128Array(_) => Self::Int128,
            Self::UInt128Array(_) => Self::UInt128,
            Self::Float32Array(_) => Self::Float32,
            Self::Float64Array(_) => Self::Float64,
            Self::PointerArray(element, _) => element.pointer_type(),
            _ => return None,
        })
    }

    pub fn pointee_type(self) -> Option<Self> {
        match self {
            Self::VoidPointerPointer => Some(Self::VoidPointer),
            Self::ParameterPointer(parameter) => Some(Self::Parameter(parameter)),
            Self::Int8Pointer => Some(Self::Int8),
            Self::Int16Pointer => Some(Self::Int16),
            Self::Int32Pointer => Some(Self::Int32),
            Self::UInt8Pointer => Some(Self::UInt8),
            Self::UInt16Pointer => Some(Self::UInt16),
            Self::UInt32Pointer => Some(Self::UInt32),
            Self::Int64Pointer => Some(Self::Int64),
            Self::Int128Pointer => Some(Self::Int128),
            Self::UInt64Pointer => Some(Self::UInt64),
            Self::UInt128Pointer => Some(Self::UInt128),
            Self::Int8PointerPointer => Some(Self::Int8Pointer),
            Self::Int16PointerPointer => Some(Self::Int16Pointer),
            Self::Int32PointerPointer => Some(Self::Int32Pointer),
            Self::UInt8PointerPointer => Some(Self::UInt8Pointer),
            Self::UInt16PointerPointer => Some(Self::UInt16Pointer),
            Self::UInt32PointerPointer => Some(Self::UInt32Pointer),
            Self::Int64PointerPointer => Some(Self::Int64Pointer),
            Self::Int128PointerPointer => Some(Self::Int128Pointer),
            Self::UInt64PointerPointer => Some(Self::UInt64Pointer),
            Self::UInt128PointerPointer => Some(Self::UInt128Pointer),
            Self::Float32Pointer => Some(Self::Float32),
            Self::Float64Pointer => Some(Self::Float64),
            Self::Float32PointerPointer => Some(Self::Float32Pointer),
            Self::Float64PointerPointer => Some(Self::Float64Pointer),
            Self::PointerArray(element, _) => Some(element.pointer_type()),
            _ => None,
        }
    }

    fn is_function_pointer(self) -> bool {
        matches!(self, Self::FunctionPointer(_))
    }
}

/// The variable a scalar C value is, when it is exactly one: a symbolic
/// binder's or a call result's value, not an expression over one.
pub(crate) fn single_variable_of_program_value(value: &ProgramValue) -> Option<Variable> {
    let numeric = value.numeric_value();
    if let ProgramValue::Bool(word) = numeric {
        return word.written_variable().copied();
    }
    let (carrier, operand) = numeric.written_integer_operand()?;
    if carrier.format().bits() > 64 {
        return None;
    }
    match operand {
        MachineOperandView::Old(word) => word.written_variable().copied(),
        MachineOperandView::Shared(_) => operand.variable().copied(),
    }
}

impl ProgramValue {
    /// An unconstrained complete C word has identity but no pointer authority.
    pub(crate) fn complete_word(self, identity: Address) -> Self {
        if !matches!(self, Self::Int64(_) | Self::UInt64(_)) {
            return self;
        }
        Self::PointerInteger(PointerIntegerValue {
            numeric: Box::new(self),
            pointer: Box::new(Pointer::new(identity, ProgramType::VoidPointer)),
            kind: PointerIntegerKind::unchanged_word(),
        })
    }

    /// Canonicalize the C object-pointer conversions a resource's declared
    /// parameter type admits, preserving the pointer's provenance and bounds.
    pub(crate) fn resource_argument_at_type(self, expected: ProgramType) -> Self {
        match self {
            Self::Pointer(pointer) if pointer.program_type().pointer_types_compatible(expected) => {
                Self::Pointer(pointer.with_type(expected))
            }
            value => value,
        }
    }

    /// Borrow the written operand of an ordinary machine integer.
    /// A complete pointer word requires an explicit numeric projection.
    pub(crate) fn written_integer_operand(
        &self,
    ) -> Option<(MachineIntegerType, MachineOperandView<'_>)> {
        let (format, root) = match self {
            Self::UInt64(word) => (MachineIntegerType::UInt64, word.operand_root()),
            Self::Int64(word) => (MachineIntegerType::Int64, word.operand_root()),
            Self::Int128(word) => (MachineIntegerType::Int128, word.operand_root()),
            Self::UInt128(word) => (MachineIntegerType::UInt128, word.operand_root()),
            Self::Int16(word) => (MachineIntegerType::Int16, word.operand_root()),
            Self::UInt16(word) => (MachineIntegerType::UInt16, word.operand_root()),
            Self::Int8(word) => (MachineIntegerType::Int8, word.operand_root()),
            Self::UInt8(word) => (MachineIntegerType::UInt8, word.operand_root()),
            Self::Int32(word) => (MachineIntegerType::Int32, word.operand_root()),
            Self::UInt32(word) => (MachineIntegerType::UInt32, word.operand_root()),
            _ => return None,
        };
        Some((format, MachineOperandView::Shared(root)))
    }

    /// Mathematical observation, deliberately without a representation record.
    pub(crate) fn numeric_value(&self) -> &Self {
        match self {
            Self::PointerInteger(record) => record.numeric.numeric_value(),
            _ => self,
        }
    }

    /// Borrow a plain integer with its outer carrier and its written operand.
    /// A complete pointer-integer needs an explicit [`Self::numeric_value`] projection.
    pub(in crate::kernel) fn machine_operand(
        &self,
    ) -> Option<(MachineIntegerType, MachineOperandView<'_>)> {
        let (format, operand) = self.written_integer_operand()?;
        Some((
            format,
            match operand {
                MachineOperandView::Old(word) => word.into(),
                view => view,
            },
        ))
    }

    pub(crate) fn pointer(pointer: Address) -> Self {
        Self::typed_pointer(pointer, ProgramType::Int32Pointer)
    }

    pub(crate) fn typed_pointer(pointer: Address, program_type: ProgramType) -> Self {
        Self::Pointer(Pointer::new(pointer, program_type))
    }

    pub(crate) fn retag_pointer(self, program_type: ProgramType) -> Self {
        match self {
            Self::Pointer(pointer) => Self::Pointer(pointer.with_type(program_type)),
            value => value,
        }
    }

    /// Records the class of the object a pointer value designates; see
    /// [`Pointer::with_object_class`].
    pub(crate) fn with_pointer_object_class(
        self,
        object_class: Option<crate::kernel::effective_type::CAccessClass>,
    ) -> Self {
        match self {
            Self::Pointer(pointer) => Self::Pointer(pointer.with_object_class(object_class)),
            value => value,
        }
    }

    pub(crate) fn with_pointer_object_type_evidence(
        self,
        evidence: Option<ObjectTypeEvidence>,
    ) -> Self {
        match self {
            Self::Pointer(pointer) => Self::Pointer(pointer.with_object_type_evidence(evidence)),
            value => value,
        }
    }

    pub(crate) fn with_contract_pointer_object_class(
        self,
        declared: Option<crate::kernel::effective_type::CAccessClass>,
        required: Option<crate::kernel::effective_type::CAccessClass>,
        parameter: usize,
        scope: u64,
    ) -> Self {
        let checked = required.is_some();
        match required.or(declared) {
            Some(class) if super::super::object_types::nominal_class(&class) => self
                .with_pointer_object_type_evidence(Some(ObjectTypeEvidence::parameter(
                    class, parameter, scope, checked,
                ))),
            class => self.with_pointer_declared_object_class(class),
        }
    }

    pub(crate) fn with_pointer_declared_object_class(
        self,
        class: Option<crate::kernel::effective_type::CAccessClass>,
    ) -> Self {
        match self {
            Self::Pointer(pointer) => Self::Pointer(pointer.with_declared_object_class(class)),
            value => value,
        }
    }

    pub(crate) fn program_type(&self) -> ProgramType {
        match self {
            Self::PointerInteger(record) => record.numeric.program_type(),
            Self::Parameter(term) => {
                ProgramType::Parameter(TypeParameterName::of(&term.algebraic_type))
            }
            Self::Void => ProgramType::Void,
            Self::Bool(_) => ProgramType::Bool,
            Self::Int8(_) => ProgramType::Int8,
            Self::Int16(_) => ProgramType::Int16,
            Self::Int32(_) => ProgramType::Int32,
            Self::UInt8(_) => ProgramType::UInt8,
            Self::UInt16(_) => ProgramType::UInt16,
            Self::UInt32(_) => ProgramType::UInt32,
            Self::Int64(_) => ProgramType::Int64,
            Self::UInt64(_) => ProgramType::UInt64,
            Self::Int128(_) => ProgramType::Int128,
            Self::UInt128(_) => ProgramType::UInt128,
            Self::Float32(_) => ProgramType::Float32,
            Self::Float64(_) => ProgramType::Float64,
            Self::Pointer(pointer) => pointer.program_type(),
        }
    }

    pub(in crate::kernel) fn byte_width(&self) -> u32 {
        match self {
            Self::PointerInteger(_) => 8,
            Self::Parameter(_) => ABSTRACT_VALUE_WIDTH,
            Self::Void => 0,
            Self::Bool(_) => 1,
            Self::Int8(_) => 1,
            Self::Int16(_) => 2,
            Self::Int32(_) => 4,
            Self::UInt8(_) => 1,
            Self::UInt16(_) => 2,
            Self::UInt32(_) => 4,
            Self::Int64(_) => 8,
            Self::UInt64(_) => 8,
            Self::Int128(_) | Self::UInt128(_) => 16,
            Self::Float32(_) => 4,
            Self::Float64(_) => 8,
            Self::Pointer(pointer) if pointer.is_wide() => WIDE_POINTER_BYTE_WIDTH,
            Self::Pointer(_) => C_POINTER_BYTE_WIDTH,
        }
    }
}

impl LValue {
    pub(in crate::kernel) fn local(name: impl Into<BindingName>, value_type: ProgramType) -> Self {
        Self::local_with_qualifiers(name, value_type, false, false)
    }

    pub(in crate::kernel) fn local_with_qualifiers(
        name: impl Into<BindingName>,
        value_type: ProgramType,
        volatile: bool,
        pointee_volatile: bool,
    ) -> Self {
        Self {
            storage: LValueStorage::Local { name: name.into() },
            value_type,
            volatile,
            pointee_volatile,
            constant: false,
            pointee_constant: false,
            provenance: None,
            array: None,
            access_class: None,
            object_class: None,
        }
    }

    pub(in crate::kernel) fn memory_with_volatile(
        pointer: Address,
        value_type: ProgramType,
        volatile: bool,
    ) -> Self {
        Self::memory_with_qualifiers(pointer, value_type, volatile, false)
    }

    pub(in crate::kernel) fn memory_with_qualifiers(
        pointer: Address,
        value_type: ProgramType,
        volatile: bool,
        pointee_volatile: bool,
    ) -> Self {
        Self {
            storage: LValueStorage::Memory { pointer },
            value_type,
            volatile,
            pointee_volatile,
            constant: false,
            pointee_constant: false,
            provenance: None,
            array: None,
            access_class: None,
            object_class: None,
        }
    }

    pub(in crate::kernel) fn with_constant(mut self, constant: bool) -> Self {
        self.constant = constant;
        self
    }

    pub(in crate::kernel) fn with_pointee_constant(mut self, pointee_constant: bool) -> Self {
        self.pointee_constant = pointee_constant;
        self
    }

    /// The lvalue reached through `pointer`, which keeps its bounds and the
    /// class of the object it designates.
    pub(in crate::kernel) fn with_bounds_of(mut self, pointer: &Pointer) -> Self {
        self.provenance = Some(pointer.provenance().clone());
        self.array = Some(pointer.array_object().clone());
        self.object_class = pointer.object_class();
        self
    }

    pub(in crate::kernel) fn access_provenance(&self) -> Option<(&Address, Option<&Address>)> {
        self.provenance.as_ref().map(|root| {
            (
                root,
                if self.bounds_known() {
                    None
                } else {
                    self.bounds_owner()
                },
            )
        })
    }

    /// The class of the lvalue's type, which an access through it uses.
    pub(in crate::kernel) fn with_access_class(
        mut self,
        access_class: Option<crate::kernel::effective_type::CAccessClass>,
    ) -> Self {
        self.access_class = access_class;
        self
    }

    pub(in crate::kernel) fn access_class(
        &self,
    ) -> Option<crate::kernel::effective_type::CAccessClass> {
        self.access_class.clone()
    }

    pub(in crate::kernel) fn object_class(
        &self,
    ) -> Option<crate::kernel::effective_type::CAccessClass> {
        self.object_class.clone()
    }

    pub(in crate::kernel) fn bounds(&self) -> Option<&SubobjectBounds> {
        self.array.as_ref()?.bounds()
    }

    /// Whether the array object is known; false for a local lvalue, which
    /// was not reached through a pointer.
    pub(in crate::kernel) fn bounds_known(&self) -> bool {
        self.array.as_ref().is_some_and(ArrayObject::is_known)
    }

    pub(in crate::kernel) fn bounds_owner(&self) -> Option<&Address> {
        self.array.as_ref()?.owner()
    }

    pub fn value_type(&self) -> ProgramType {
        self.value_type
    }

    pub(in crate::kernel) fn is_volatile(&self) -> bool {
        self.volatile
    }

    pub(in crate::kernel) fn pointee_is_volatile(&self) -> bool {
        self.pointee_volatile
    }

    pub(in crate::kernel) fn is_constant(&self) -> bool {
        self.constant
    }

    pub(in crate::kernel) fn pointee_is_constant(&self) -> bool {
        self.pointee_constant
    }

    pub(in crate::kernel) fn pointer(&self, state: &ExecutionState) -> Option<Address> {
        match &self.storage {
            LValueStorage::Local { name } => {
                let pointer = state.locals.slot(name)?.clone();
                state
                    .state_at()
                    .memory
                    .has_block(&pointer.base)
                    .then_some(pointer)
            }
            LValueStorage::Memory { pointer } => Some(pointer.clone()),
        }
    }
}

impl SharedPureApplication {
    pub(in crate::kernel) fn integer_address_operand(
        &self,
    ) -> Option<&crate::kernel::RetainedProgramValue> {
        if self.name() != "$integer-address" || self.arity() != 1 {
            return None;
        }
        let word = self.written_machine_argument(0)?;
        (word.program_type() == ProgramType::UInt64).then_some(word)
    }

    /// Borrow the selected numeric word of an integer-reconstructed address.
    pub(in crate::kernel) fn integer_address_word(&self) -> Option<MachineOperandView<'_>> {
        let operand = self.integer_address_operand()?;
        if let Some(root) = operand.written_operand_root() {
            return Some(MachineOperandView::Shared(root));
        }
        operand.legacy_retained_word().map(MachineOperandView::Old)
    }

    pub(in crate::kernel) fn integer_address_bits(&self) -> Option<&OldMachineTerm> {
        self.integer_address_operand()?.legacy_retained_word()
    }
}

pub(crate) enum PointerEqualityKind {
    Complete,
    Address,
    IntegerAddress,
}

impl Pointer {
    pub(crate) fn equality_kind(&self, other: &Self) -> PointerEqualityKind {
        self.shared()
            .equality_kind_with(other.shared(), || self.same_provenance_as(other))
    }

    /// Comparing offsets decides complete pointer equality only when the base,
    /// provenance and element counts already agree.
    pub(crate) fn equality_offset_sides<'a>(
        &'a self,
        other: &'a Self,
    ) -> Option<(&'a AddressOffset, &'a AddressOffset)> {
        (self.base == other.base && self.same_provenance_as(other) && self.same_metadata_as(other))
            .then_some((&self.offset, &other.offset))
    }

    /// The selected word of the written conversion `(word) as (T *)`.
    pub(crate) fn integer_cast_operand(&self) -> Option<&crate::kernel::RetainedProgramValue> {
        self.shared().node().address.integer_address_operand()
    }
}

impl Address {
    pub(in crate::kernel) fn integer_address_bits(&self) -> Option<&OldMachineTerm> {
        self.shared().integer_address_bits()
    }

    /// The raw base address from which this pointer's object provenance came.
    ///
    /// External parameters share one memory block, so their leading offset is
    /// the only raw base address that survives parameter abstraction. Pointer
    /// arithmetic appends displacement terms; remove those displacements when
    /// deciding whether the originating object base may be null.
    pub(in crate::kernel) fn object_base(&self) -> Self {
        fn external_base(offset: &AddressOffset) -> &AddressOffset {
            match offset.view() {
                OffsetView::Add(base, _) => external_base(base),
                _ => offset,
            }
        }

        self.with_offset(if self.base == AddressBase::ExternalArgument {
            external_base(&self.offset).clone()
        } else {
            AddressOffset::constant(0)
        })
    }

    /// The C object identity carried by this pointer.
    ///
    /// Concrete blocks already are object identities. External parameters
    /// share one address-space block so memory operations remain conservatively
    /// alias-aware; the variable in their leading offset also names a separate
    /// opaque object block. Keeping that block separate from the raw offset is
    /// essential: address equality does not prove that adjacent C objects have
    /// the same provenance. Pointer arithmetic appends displacement terms and
    /// therefore preserves the leading identity.
    pub(in crate::kernel) fn object_identity(&self) -> Self {
        if self.base == AddressBase::ExternalArgument {
            let base = self.object_base();
            let variable = match base.offset.view() {
                OffsetView::Variable(variable) => Some(variable),
                OffsetView::Int32Scaled { index, .. } | OffsetView::Int64Scaled { index, .. } => {
                    index.operand_view().variable().copied()
                }
                OffsetView::Constant(_) | OffsetView::Add(_, _) => None,
            };
            if let Some(variable) = variable {
                return Address::new(
                    AddressBase::ExternalObject(variable),
                    AddressOffset::constant(0),
                );
            }
            return self.with_offset(base.offset.clone());
        }

        self.with_offset(AddressOffset::constant(0))
    }

    /// The null address. It is built once per thread: every call returns the
    /// same atom and interned block identity, so callers that need it per
    /// operand do not intern the null block again. The one build is a fixed
    /// constant and is not charged, so a call costs the same whether or not
    /// this thread built it before.
    pub(crate) fn null() -> Self {
        thread_local! {
            static NULL: Address = crate::instrumentation::without_charging(|| {
                Address::new("null".into(), AddressOffset::constant(0))
            });
        }
        NULL.with(Clone::clone)
    }

    /// Whether this pointer is in the null object's block, at any offset.
    ///
    /// Unlike a null test, this stays true for a pointer already displaced
    /// from null, so a second displacement is judged the same way as the
    /// first.
    pub(in crate::kernel) fn is_in_null_block(&self) -> bool {
        self.base == AddressBase::Concrete("null".to_string())
    }

    /// Numeric LP64 reconstruction. This application is only an address;
    /// a complete C word carries its independent provenance beside it.
    pub(crate) fn from_integer_address(bits: OldMachineTerm) -> Option<Self> {
        if bits.uint64_as_const() == Some(0) {
            return Some(Self::null());
        }
        RetainedUInt64::from_numeric_address_word(bits).map(Self::from_nonzero_word_address)
    }

    /// Reconstruct an execution word's numeric address while preserving the
    /// selected registered read. The caller still owns any pointer record.
    pub(in crate::kernel) fn from_numeric_program_word(value: &ProgramValue) -> Option<Self> {
        if let ProgramValue::UInt64(bits) = value.numeric_value() {
            if let Some(read) = bits.written_read() {
                return read
                    .is_registered_at_format(MachineIntegerType::UInt64)
                    .then(|| Self::from_registered_word_address(bits.clone()));
            }
            if bits.is_direct_numeric_address_operand() {
                if written_uint64_constant(MachineOperandView::Shared(bits.operand_root()))
                    == Some(0)
                {
                    return Some(Self::null());
                }
                return Some(Self::from_nonzero_word_address(bits.clone()));
            }
        }
        Self::from_integer_address(crate::kernel::spec::program_value_bitvector_term(value)?)
    }

    /// The address a `uint64` word names, valid by construction: null for
    /// the literal 0, otherwise the word's integer address. No admission
    /// rule and no fact selects the form.
    pub(in crate::kernel) fn from_word_address(bits: RetainedUInt64) -> Self {
        if written_uint64_constant(MachineOperandView::Shared(bits.operand_root())) == Some(0) {
            return Self::null();
        }
        Self::from_nonzero_word_address(bits)
    }

    pub(in crate::kernel) fn from_registered_word_address(bits: RetainedUInt64) -> Self {
        debug_assert!(bits.written_read().is_some());
        Self::from_nonzero_word_address(bits)
    }

    fn from_nonzero_word_address(bits: RetainedUInt64) -> Self {
        Address::new(
            AddressBase::PureFunctionApplication(SharedPureApplication::intern(
                "$integer-address".into(),
                vec![PureFunctionArgument::Value(ProgramValue::UInt64(bits))],
            )),
            AddressOffset::constant(0),
        )
    }

    pub(crate) fn symbolic(variable: Variable) -> Self {
        Address::new(AddressBase::Symbolic(variable), AddressOffset::constant(0))
    }

    /// The base of storage the verifier introduced for an object the C
    /// abstract machine creates but the program never names. The identity must
    /// come from the single kernel variable allocator, so that it is fresh.
    /// See [`AddressBase::Temporary`].
    pub(crate) fn verifier_temporary(identity: Variable) -> Self {
        Address::new(
            AddressBase::Temporary(identity.0),
            AddressOffset::constant(0),
        )
    }

    /// Name an eight-byte pointer read as a typed graph application. The
    /// caller supplies the assumption-free defining state and address.
    /// Access observations are retained separately from this identity.
    /// A test's pointer read of a bare memory, at that memory's point.
    /// A caller with a program point uses [`Self::loaded_value_at`].
    #[cfg(test)]
    pub(crate) fn loaded_value(memory: &SharedMemory, address: &Address) -> Self {
        crate::kernel::Load::at(ProgramPoint::unplaced(memory), address).address()
    }

    /// The pointer in the whole cell at this program point.
    pub(crate) fn loaded_value_at(point: &ProgramPoint, address: &Address) -> Self {
        crate::kernel::Load::at(point.pointer_read_point(address), address).address()
    }

    /// The pointer read at this point, or the complete pointer already stored there.
    pub(crate) fn canonical_loaded_value(at: &ProgramPoint, address: &Address) -> Self {
        if let Some(ProgramValue::Pointer(stored)) = at.seen_memory().memory().known_value(address)
        {
            return stored.address().clone();
        }
        Self::loaded_value_at(at, address)
    }

    /// Recover the load definition and any subsequent pointer displacement.
    /// The defining address is never reconstructed from this value's block or
    /// from its pointee width.
    pub(crate) fn as_loaded_value(&self) -> Option<LoadedPointerView> {
        let AddressBase::Load(load) = &self.base else {
            return None;
        };
        Some(LoadedPointerView {
            identity: load.clone(),
            point: load.point().clone(),
            defining_address: load.cell().clone(),
            displacement: self.offset.clone(),
        })
    }

    /// The pointer value a load of a pointer-typed cell denotes, where
    /// `bits` names what the cell holds: a raw `MemoryLoad` or the load
    /// variable minted for it. The value is the read's own name, whatever
    /// storage held it and whatever its pointee; `None` when `bits` is
    /// neither a load nor a registered load variable.
    #[cfg(test)]
    pub(crate) fn loaded(bits: &OldMachineTerm) -> Option<Self> {
        Self::loaded_from_operand(MachineOperandView::Old(bits))
    }

    /// Recover the complete pointer a load or registered load name denotes.
    pub(crate) fn loaded_from_operand(operand: MachineOperandView<'_>) -> Option<Self> {
        let read = crate::kernel::eval::written_read_operand(operand)?;
        Some(Self::loaded_from_written_read(&read))
    }

    /// Decode the whole pointer cell while retaining its selected observation.
    pub(in crate::kernel) fn loaded_from_written_read(read: &WrittenMachineRead) -> Self {
        let (point, address, _) = read.written_read_parts();
        let load = Load::at(point.pointer_read_point(address), address);
        crate::kernel::eval::record_pointer_load_source(&load, read);
        load.address()
    }

    pub(crate) fn symbolic_function(variable: Variable) -> Self {
        Address::new(
            AddressBase::FunctionSymbolic(variable),
            AddressOffset::constant(0),
        )
    }

    pub(crate) fn function(name: impl Into<String>) -> Self {
        Address::new(
            AddressBase::Function(name.into()),
            AddressOffset::constant(0),
        )
    }
    pub(in crate::kernel) fn has_symbolic_block(&self) -> bool {
        matches!(
            self.base,
            AddressBase::ExternalArgument
                | AddressBase::Symbolic(_)
                | AddressBase::Load(_)
                | AddressBase::SliceData(_)
                | AddressBase::PureFunctionApplication(_)
        )
    }

    pub(in crate::kernel) fn blocks_proven_distinct(&self, other: &Self) -> bool {
        self.base.proven_distinct(&other.base)
    }

    /// Whether the two addresses are proven to differ because their blocks
    /// do. Distinct blocks hold disjoint bytes, but a block that may be
    /// empty, a Rust box of a zero-sized type, can share its address with
    /// another: only nonempty blocks' addresses differ.
    pub(in crate::kernel) fn addresses_proven_distinct(&self, other: &Self) -> bool {
        self.blocks_proven_distinct(other)
            && !self.base.is_possibly_empty_heap()
            && !other.base.is_possibly_empty_heap()
    }
    pub(in crate::kernel) fn offset_by_int32_elements(&self, elements: OldMachineTerm) -> Self {
        self.offset_by_elements(elements, 4)
    }

    pub(crate) fn offset_by_bytes(&self, bytes: u32) -> Self {
        self.with_offset(AddressOffset::add(
            self.offset.clone(),
            AddressOffset::constant(i64::from(bytes)),
        ))
    }

    /// The address of a field `offset` into the object here: a byte count,
    /// or a symbolic layout's `offsetof` term added as a byte index.
    pub(crate) fn offset_by_layout(&self, offset: super::LayoutOffset) -> Self {
        match offset {
            super::LayoutOffset::Bytes(bytes) => self.offset_by_bytes(bytes),
            super::LayoutOffset::Field(..) => self.with_offset(AddressOffset::add(
                self.offset.clone(),
                AddressOffset::scaled_int64_node(offset.term(), 1, true),
            )),
        }
    }

    pub(in crate::kernel) fn offset_by_shared_elements(
        &self,
        elements: SharedMachineIntegerTerm,
        byte_width: u32,
    ) -> Self {
        let displacement = match elements.operand_view().word32_constant() {
            Some(value) => AddressOffset::constant(i64::from(value as i32) * i64::from(byte_width)),
            None => AddressOffset::int32_scaled(elements, i64::from(byte_width)),
        };
        self.with_offset(AddressOffset::add(self.offset.clone(), displacement))
    }

    pub(in crate::kernel) fn offset_by_elements(
        &self,
        elements: OldMachineTerm,
        byte_width: u32,
    ) -> Self {
        self.with_offset(AddressOffset::add(
            self.offset.clone(),
            AddressOffset::scale_int32(elements, i64::from(byte_width)),
        ))
    }

    pub(in crate::kernel) fn offset_by_typed_elements(
        &self,
        elements: OldMachineTerm,
        byte_width: u32,
        unsigned: bool,
        wide: bool,
    ) -> Self {
        self.with_offset(AddressOffset::add(
            self.offset.clone(),
            if wide {
                AddressOffset::scale_int64(elements, i64::from(byte_width), unsigned)
            } else {
                AddressOffset::scale_int32(elements, i64::from(byte_width))
            },
        ))
    }

    /// This pointer's offset less `base`'s, exactly, when both name one block
    /// and every non-constant summand of `base` occurs in this offset; see
    /// [`offset_less_base`].
    /// The non-constant summands of this pointer's offset, sorted. Two
    /// pointers into one block are a constant distance apart only when these
    /// agree, the split [`offset_less_base`] makes.
    pub(crate) fn symbolic_offset_summands(&self) -> Option<Vec<AddressOffset>> {
        let (summands, _) = offset_summands(&self.offset)?;
        let mut summands = summands.into_iter().cloned().collect::<Vec<_>>();
        summands.sort();
        Some(summands)
    }

    pub(crate) fn offset_from_base(&self, base: &Self) -> Option<AddressOffset> {
        if self.base != base.base {
            return None;
        }
        offset_less_base(&self.offset, &base.offset)
    }

    /// This pointer's exact unsigned 64-bit element index from `base`, for
    /// elements of `byte_width` bytes: the index of a wide offset `i *
    /// byte_width`, or a nonnegative constant offset divided out. No
    /// 32-bit reading of an index takes part.
    pub(crate) fn shared_wide_element_index_from_base(
        &self,
        base: &Self,
        byte_width: u32,
    ) -> Option<SharedMachineIntegerTerm> {
        let width = i64::from(byte_width);
        let offset = self.offset_from_base(base)?;
        match offset.view() {
            OffsetView::Int64Scaled {
                index,
                byte_width,
                unsigned: true,
            } if byte_width == width => Some(index),
            OffsetView::Constant(bytes) if bytes >= 0 && bytes % width == 0 => {
                let root = KernelTerm::retained_native_machine_operand(
                    MachineIntegerType::UInt64,
                    &OldMachineTerm::uint64_constant((bytes / width) as u64),
                );
                Some(MachineOperandView::Shared(&root).retain(MachineIntegerType::UInt64))
            }
            _ => None,
        }
    }

    pub(crate) fn element_index_from_base_with_width(
        &self,
        base: &Self,
        byte_width: u32,
    ) -> Option<OldMachineTerm> {
        if self.base != base.base {
            return None;
        }

        if self.offset == base.offset {
            return Some(OldMachineTerm::constant(0));
        }

        if matches!(base.offset.view(), OffsetView::Constant(0)) {
            return crate::kernel::reasoning::element_index_from_offset(&self.offset, byte_width);
        }

        match self.offset.view() {
            OffsetView::Add(left, right) if left == &base.offset => {
                crate::kernel::reasoning::element_index_from_offset(right, byte_width)
            }
            OffsetView::Add(left, right) if right == &base.offset => {
                crate::kernel::reasoning::element_index_from_offset(left, byte_width)
            }
            _ => {
                if let Some(rest) = offset_less_base(&self.offset, &base.offset)
                    && let Some(index) = native_element_index_of_difference(&rest, byte_width)
                {
                    return Some(index);
                }
                if let (Some(pointer_index), Some(base_index)) = (
                    crate::kernel::reasoning::element_index_from_offset(&self.offset, byte_width),
                    crate::kernel::reasoning::element_index_from_offset(&base.offset, byte_width),
                ) {
                    Some(OldMachineTerm::subtract(pointer_index, base_index))
                } else {
                    None
                }
            }
        }
    }

    pub(crate) fn shared_element_index_from_base_with_width(
        &self,
        base: &Self,
        byte_width: u32,
    ) -> Option<SharedMachineIntegerTerm> {
        if self.base != base.base {
            return None;
        }

        if self.offset == base.offset {
            return Some(
                MachineOperandView::Old(&OldMachineTerm::constant(0))
                    .retain(MachineIntegerType::Int32),
            );
        }

        if matches!(base.offset.view(), OffsetView::Constant(0)) {
            return crate::kernel::reasoning::shared_element_index_from_offset(
                &self.offset,
                byte_width,
            );
        }

        match self.offset.view() {
            OffsetView::Add(left, right) if left == &base.offset => {
                crate::kernel::reasoning::shared_element_index_from_offset(right, byte_width)
            }
            OffsetView::Add(left, right) if right == &base.offset => {
                crate::kernel::reasoning::shared_element_index_from_offset(left, byte_width)
            }
            _ => {
                if let Some(rest) = offset_less_base(&self.offset, &base.offset)
                    && let Some(index) = element_index_of_difference(&rest, byte_width)
                {
                    return Some(index);
                }
                if let (Some(pointer_index), Some(base_index)) = (
                    crate::kernel::reasoning::shared_element_index_from_offset(
                        &self.offset,
                        byte_width,
                    ),
                    crate::kernel::reasoning::shared_element_index_from_offset(
                        &base.offset,
                        byte_width,
                    ),
                ) {
                    Some(crate::kernel::assumptions::index_binary(
                        MachineBinaryOp::Subtract,
                        pointer_index.operand_view(),
                        base_index.operand_view(),
                    ))
                } else {
                    None
                }
            }
        }
    }

    /// [`Self::element_index_from_base_with_width`] for a caller that needs the
    /// delta's `i64` value rather than its residue.
    ///
    /// Same shapes, answered exactly. The index that function returns is a
    /// modular `OldMachineTerm`, so it names the delta only modulo `2^32`:
    /// the two byte offsets are exact `i64`, and every step that folds them
    /// into one 32-bit index — an `Add` of two displacements, the closing
    /// `OldMachineTerm::subtract` — can wrap. A rule concluding *membership*
    /// or *containment* is reading the delta as a number and needs this form;
    /// see [`crate::kernel::reasoning::ExactElementDelta`].
    pub(in crate::kernel) fn exact_element_delta_from_base(
        &self,
        base: &Self,
        byte_width: u32,
        assumptions: Option<&PureFactContext>,
    ) -> Option<crate::kernel::reasoning::ExactElementDelta> {
        use crate::kernel::reasoning::{ExactElementDelta, exact_element_delta_from_offset};

        if self.base != base.base {
            return None;
        }
        if self.offset == base.offset {
            return Some(ExactElementDelta::zero());
        }
        if matches!(base.offset.view(), OffsetView::Constant(0)) {
            return exact_element_delta_from_offset(&self.offset, byte_width);
        }
        match self.offset.view() {
            OffsetView::Add(left, right) if left == &base.offset => {
                exact_element_delta_from_offset(right, byte_width)
            }
            OffsetView::Add(left, right) if right == &base.offset => {
                exact_element_delta_from_offset(left, byte_width)
            }
            _ => {
                if let Some(rest) = offset_less_base(&self.offset, &base.offset)
                    && let Some(delta) = exact_element_delta_from_offset(&rest, byte_width)
                {
                    return Some(delta);
                }
                exact_element_delta_from_offset(&self.offset, byte_width)?.subtract(
                    exact_element_delta_from_offset(&base.offset, byte_width)?,
                    assumptions,
                )
            }
        }
    }
}

/// The element index of a difference [`offset_less_base`] returned, spelled
/// as the kernel spells an index less a constant: a negative trailing
/// constant is `index - c`, the form [`OldMachineTerm::subtract`] gives
/// `(b + i) - (b + c)`, rather than the residue `index + (2^32 - c)`.
fn native_element_index_of_difference(
    difference: &AddressOffset,
    byte_width: u32,
) -> Option<OldMachineTerm> {
    if let OffsetView::Add(symbolic, constant) = difference.view()
        && let OffsetView::Constant(bytes) = constant.view()
        && bytes < 0
    {
        let elements = crate::kernel::reasoning::element_index_from_offset(
            &AddressOffset::constant(-bytes),
            byte_width,
        )?;
        return Some(OldMachineTerm::subtract(
            crate::kernel::reasoning::element_index_from_offset(symbolic, byte_width)?,
            elements,
        ));
    }
    crate::kernel::reasoning::element_index_from_offset(difference, byte_width)
}

fn element_index_of_difference(
    difference: &AddressOffset,
    byte_width: u32,
) -> Option<SharedMachineIntegerTerm> {
    if let OffsetView::Add(symbolic, constant) = difference.view()
        && let OffsetView::Constant(bytes) = constant.view()
        && bytes < 0
    {
        let elements = crate::kernel::reasoning::shared_element_index_from_offset(
            &AddressOffset::constant(-bytes),
            byte_width,
        )?;
        return Some(crate::kernel::assumptions::index_binary(
            MachineBinaryOp::Subtract,
            crate::kernel::reasoning::shared_element_index_from_offset(symbolic, byte_width)?
                .operand_view(),
            elements.operand_view(),
        ));
    }
    crate::kernel::reasoning::shared_element_index_from_offset(difference, byte_width)
}

/// `offset - base`, exactly, as the summands of `offset` that `base` does not
/// account for: `((b + k) + 4) - b` is `k + 4`, and `(b + k + 12) - (b + 8)`
/// is `k + 4`.
///
/// A pointer offset is a mathematical `i64` sum, so removing a summand that
/// occurs on both sides and subtracting the constant parts is exact; nothing
/// here reads a residue. Every non-constant summand of `base` must occur
/// syntactically among those of `offset`, each occurrence matched once, or
/// there is no answer and the caller keeps its own. The walk is over the two
/// terms and nothing else.
/// An offset's non-constant summands, in written order, and the sum of its
/// constant ones.
fn offset_summands(term: &AddressOffset) -> Option<(Vec<&AddressOffset>, i64)> {
    let mut symbolic = Vec::new();
    let mut constant = 0i64;
    let mut pending = vec![term];
    while let Some(current) = pending.pop() {
        if let Some(value) = current.as_const() {
            constant = constant.checked_add(value)?;
            continue;
        }
        match current.view() {
            OffsetView::Add(left, right) => {
                // Right first, so `left` is walked first and the
                // summands keep their written order.
                pending.push(right);
                pending.push(left);
            }
            _ => symbolic.push(current),
        }
    }
    Some((symbolic, constant))
}

fn offset_less_base(offset: &AddressOffset, base: &AddressOffset) -> Option<AddressOffset> {
    let (mut rest, offset_constant) = offset_summands(offset)?;
    let (base_summands, base_constant) = offset_summands(base)?;
    for summand in base_summands {
        let position = rest.iter().position(|candidate| *candidate == summand)?;
        rest.remove(position);
    }
    let constant = offset_constant.checked_sub(base_constant)?;
    let difference = rest
        .into_iter()
        .cloned()
        .reduce(AddressOffset::add)
        .unwrap_or(AddressOffset::constant(0));
    Some(AddressOffset::add(
        difference,
        AddressOffset::constant(constant),
    ))
}

#[cfg(test)]
mod float_evaluator_differential_tests {
    use super::*;

    struct FloatCase {
        name: &'static str,
        a: u64,
        b: u64,
        operator: FloatBinaryOperator,
        exponent_bits: u32,
        fraction_bits: u32,
        expected: u64,
    }

    /// Differential guard for the integer-space IEEE-754 evaluator
    /// (the subnormal-division regression). A fixed vector of operand bit
    /// patterns spanning signed zeros, subnormals, infinities, NaNs, cancellation pairs, and
    /// normal/subnormal boundary results, checked against correctly rounded
    /// results. Expected values were computed with exact rational arithmetic
    /// and confirmed against a C compiler on this profile. NaN cases expect
    /// the evaluator's canonical NaN; payloads are not compared.
    #[test]
    fn float_binary_matches_reference() {
        use FloatBinaryOperator::{Add, Divide, Multiply, Subtract};
        let cases = [
            // Division: the subnormal-division regression is fixed. The first
            // case is the regression itself: the sticky bit collided with the
            // rounding bit and folded one ulp high (0x18, not 0x17).
            FloatCase {
                name: "s13 subnormal dividend",
                a: 0x00000003,
                b: 0x3e02b932,
                operator: Divide,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x00000017,
            },
            FloatCase {
                name: "div subnormal quotient drift",
                a: 0x00004d7f,
                b: 0x006b25e4,
                operator: Divide,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x3b3927b4,
            },
            FloatCase {
                name: "div subnormal dividend near tie",
                a: 0x000dae8f,
                b: 0x004f725d,
                operator: Divide,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x3e3058f7,
            },
            FloatCase {
                name: "div 1/3",
                a: 0x3f800000,
                b: 0x40400000,
                operator: Divide,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x3eaaaaab,
            },
            FloatCase {
                name: "div 2/3",
                a: 0x40000000,
                b: 0x40400000,
                operator: Divide,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x3f2aaaab,
            },
            FloatCase {
                name: "div 1/0",
                a: 0x3f800000,
                b: 0x00000000,
                operator: Divide,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x7f800000,
            },
            FloatCase {
                name: "div -1/0",
                a: 0xbf800000,
                b: 0x00000000,
                operator: Divide,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0xff800000,
            },
            FloatCase {
                name: "div 0/0",
                a: 0x00000000,
                b: 0x00000000,
                operator: Divide,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x7fc00000,
            },
            FloatCase {
                name: "div inf/inf",
                a: 0x7f800000,
                b: 0x7f800000,
                operator: Divide,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x7fc00000,
            },
            FloatCase {
                name: "div 5/inf",
                a: 0x40a00000,
                b: 0x7f800000,
                operator: Divide,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x00000000,
            },
            FloatCase {
                name: "div -0/5",
                a: 0x80000000,
                b: 0x40a00000,
                operator: Divide,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x80000000,
            },
            FloatCase {
                name: "div max/0.5 overflows",
                a: 0x7f7fffff,
                b: 0x3f000000,
                operator: Divide,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x7f800000,
            },
            FloatCase {
                name: "div 1/4 exact",
                a: 0x3f800000,
                b: 0x40800000,
                operator: Divide,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x3e800000,
            },
            FloatCase {
                name: "div min-subnormal/2 underflows",
                a: 0x00000001,
                b: 0x40000000,
                operator: Divide,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x00000000,
            },
            FloatCase {
                name: "div tiny-normal/16 subnormal",
                a: 0x00800000,
                b: 0x41800000,
                operator: Divide,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x00080000,
            },
            FloatCase {
                name: "div max-subnormal/1",
                a: 0x007fffff,
                b: 0x3f800000,
                operator: Divide,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x007fffff,
            },
            FloatCase {
                name: "div subnormal/subnormal",
                a: 0x00000002,
                b: 0x00000001,
                operator: Divide,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x40000000,
            },
            FloatCase {
                name: "div f64 1/3",
                a: 0x3ff0000000000000,
                b: 0x4008000000000000,
                operator: Divide,
                exponent_bits: 11,
                fraction_bits: 52,
                expected: 0x3fd5555555555555,
            },
            FloatCase {
                name: "div f64 min-subnormal/2 underflows",
                a: 0x0000000000000001,
                b: 0x4000000000000000,
                operator: Divide,
                exponent_bits: 11,
                fraction_bits: 52,
                expected: 0x0000000000000000,
            },
            FloatCase {
                name: "div f64 tiny-normal/2^24 subnormal",
                a: 0x0010000000000000,
                b: 0x4160000000000000,
                operator: Divide,
                exponent_bits: 11,
                fraction_bits: 52,
                expected: 0x0000000020000000,
            },
            FloatCase {
                name: "div f64 0/0",
                a: 0x0000000000000000,
                b: 0x0000000000000000,
                operator: Divide,
                exponent_bits: 11,
                fraction_bits: 52,
                expected: 0x7ff8000000000000,
            },
            FloatCase {
                name: "div f64 1/0",
                a: 0x3ff0000000000000,
                b: 0x0000000000000000,
                operator: Divide,
                exponent_bits: 11,
                fraction_bits: 52,
                expected: 0x7ff0000000000000,
            },
            // Addition/subtraction: cancellation, signed zeros, infinities.
            FloatCase {
                name: "sub cancellation",
                a: 0x3f800000,
                b: 0x3f780000,
                operator: Subtract,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x3d000000,
            },
            FloatCase {
                name: "add 1+(-1)",
                a: 0x3f800000,
                b: 0xbf800000,
                operator: Add,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x00000000,
            },
            FloatCase {
                name: "add -0+-0",
                a: 0x80000000,
                b: 0x80000000,
                operator: Add,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x80000000,
            },
            FloatCase {
                name: "add inf+-inf",
                a: 0x7f800000,
                b: 0xff800000,
                operator: Add,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x7fc00000,
            },
            FloatCase {
                name: "add max+max overflows",
                a: 0x7f7fffff,
                b: 0x7f7fffff,
                operator: Add,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x7f800000,
            },
            FloatCase {
                name: "add min-subnormal+min-subnormal",
                a: 0x00000001,
                b: 0x00000001,
                operator: Add,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x00000002,
            },
            FloatCase {
                name: "add 0.1f+0.2f",
                a: 0x3dcccccd,
                b: 0x3e4ccccd,
                operator: Add,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x3e99999a,
            },
            FloatCase {
                name: "add 1+2^-24 ties to even",
                a: 0x3f800000,
                b: 0x33800000,
                operator: Add,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x3f800000,
            },
            FloatCase {
                name: "sub 5-3",
                a: 0x40a00000,
                b: 0x40400000,
                operator: Subtract,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x40000000,
            },
            // Multiplication: zeros, infinities, subnormal boundaries.
            FloatCase {
                name: "mul 1.5*2.5",
                a: 0x3fc00000,
                b: 0x40200000,
                operator: Multiply,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x40700000,
            },
            FloatCase {
                name: "mul min-subnormal*2",
                a: 0x00000001,
                b: 0x40000000,
                operator: Multiply,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x00000002,
            },
            FloatCase {
                name: "mul max*2 overflows",
                a: 0x7f7fffff,
                b: 0x40000000,
                operator: Multiply,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x7f800000,
            },
            FloatCase {
                name: "mul 0*inf",
                a: 0x00000000,
                b: 0x7f800000,
                operator: Multiply,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x7fc00000,
            },
            FloatCase {
                name: "mul subnormal*subnormal underflows",
                a: 0x00000001,
                b: 0x00000001,
                operator: Multiply,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x00000000,
            },
            FloatCase {
                name: "mul -0*5",
                a: 0x80000000,
                b: 0x40a00000,
                operator: Multiply,
                exponent_bits: 8,
                fraction_bits: 23,
                expected: 0x80000000,
            },
            FloatCase {
                name: "add f64 1+(-1)",
                a: 0x3ff0000000000000,
                b: 0xbff0000000000000,
                operator: Add,
                exponent_bits: 11,
                fraction_bits: 52,
                expected: 0x0000000000000000,
            },
            FloatCase {
                name: "mul f64 1.5*2.5",
                a: 0x3ff8000000000000,
                b: 0x4004000000000000,
                operator: Multiply,
                exponent_bits: 11,
                fraction_bits: 52,
                expected: 0x400e000000000000,
            },
        ];
        for case in cases {
            let got = float_binary_bits(
                case.a,
                case.b,
                case.exponent_bits,
                case.fraction_bits,
                case.operator,
            );
            assert_eq!(
                got, case.expected,
                "float evaluator mismatch for {}: {:#x} op {:#x} gave {:#x}, expected {:#x}",
                case.name, case.a, case.b, got, case.expected,
            );
        }
    }
}

#[cfg(test)]
mod written_uint64_order_tests {
    use super::*;
    use CompareRelation::{GreaterEqual, GreaterThan, LessEqual, LessThan};
    use MachineOperandView as V;

    #[test]
    fn retained_written_uint64_order_matches_native_guards() {
        let _session = crate::kernel::VerificationSession::enter();
        use MachineCastSpelling as Cast;
        use MachineIntegerType::{Int32, Int64, UInt32, UInt64};

        let word = |bits| KernelTerm::machine_word(UInt64, bits);
        let unmasked = KernelTerm::written_machine_literal(UInt64, (1u128 << 64) + 1);
        let variable = |ty, id| KernelTerm::variable(KernelType::Program(ty), Variable(id));
        let unknown = variable(ProgramType::UInt64, 998_101);
        let guard = KernelTerm::variable(KernelType::Bool, Variable(998_102));
        let conditional =
            |guard| KernelTerm::machine_if_shared(UInt64, [guard, unmasked.clone(), word(7)]);
        let extend = |spelling, source, bits| {
            KernelTerm::machine_cast_shared(
                spelling,
                source,
                UInt64,
                KernelTerm::written_machine_literal(source, bits),
            )
        };
        let binary =
            |format, op, left, right| KernelTerm::machine_binary_shared(format, op, [left, right]);
        let mask = binary(
            UInt64,
            MachineBinaryOp::BitwiseAnd,
            unknown.clone(),
            word(7),
        );
        let signed_mask = binary(
            Int64,
            MachineBinaryOp::BitwiseAnd,
            variable(ProgramType::Int64, 998_103),
            KernelTerm::machine_word(Int64, 7),
        );
        let shift = |count| {
            binary(
                UInt64,
                MachineBinaryOp::ShiftLeft,
                word(1),
                KernelTerm::written_machine_literal(Int32, count),
            )
        };
        let selected = conditional(KernelTerm::boolean_literal(true));
        assert_eq!(V::Shared(&selected).uint64_constant(), None);
        let max = u128::from(u64::MAX);

        let cases = [
            ("low bits", unmasked.clone(), LessEqual, word(1), Some(true)),
            ("true arm", selected.clone(), LessEqual, word(1), Some(true)),
            (
                "true arm strict",
                selected.clone(),
                LessThan,
                word(1),
                Some(false),
            ),
            (
                "false arm",
                conditional(KernelTerm::boolean_literal(false)),
                GreaterThan,
                word(1),
                Some(true),
            ),
            (
                "symbolic guard",
                conditional(guard),
                LessEqual,
                word(1),
                None,
            ),
            (
                "zero extension",
                extend(Cast::UInt64From32, UInt32, (1u128 << 32) + 5),
                LessEqual,
                word(5),
                Some(true),
            ),
            (
                "sign extension",
                extend(Cast::UInt64FromInt32, Int32, (1u128 << 32) + 0xffff_fffe),
                GreaterThan,
                word(max - 2),
                Some(true),
            ),
            (
                "signed 64-bit bits",
                extend(Cast::UInt64FromInt64, Int64, max - 1),
                LessEqual,
                word(max - 2),
                Some(false),
            ),
            (
                "generic cast",
                extend(Cast::Generic, Int32, 5),
                LessEqual,
                word(5),
                None,
            ),
            (
                "mask below bound",
                mask.clone(),
                LessThan,
                word(8),
                Some(true),
            ),
            ("mask at bound", mask, LessThan, word(7), None),
            ("signed mask", signed_mask, LessThan, word(8), None),
            (
                "checked mask child",
                binary(
                    UInt64,
                    MachineBinaryOp::BitwiseAnd,
                    unknown.clone(),
                    selected,
                ),
                LessThan,
                word(2),
                None,
            ),
            ("valid shift", shift(63), GreaterThan, word(1), Some(true)),
            ("invalid shift", shift(64), GreaterThan, word(1), None),
            (
                "unary bits",
                KernelTerm::machine_unary_shared(UInt64, MachineUnaryOp::BitwiseNot, word(1)),
                GreaterThan,
                word(max - 2),
                Some(true),
            ),
            (
                "zero lower bound",
                word(0),
                LessEqual,
                unknown.clone(),
                Some(true),
            ),
            (
                "zero strict bound",
                unknown.clone(),
                LessThan,
                word(0),
                Some(false),
            ),
            (
                "max lower bound",
                word(max),
                GreaterEqual,
                unknown.clone(),
                Some(true),
            ),
            (
                "max strict bound",
                unknown,
                GreaterThan,
                word(max),
                Some(false),
            ),
        ];

        for (name, left, relation, right, expected) in cases {
            let operands = [&left, &right];
            let [a, b] = operands.map(V::Shared);
            let exports = KernelTermExport::machine_export_count();
            let retained = StoredConditionTerm::written_unsigned_word64_order_views(relation, a, b);
            assert_eq!(retained.producer_view().constant(), expected, "{name}");
            if expected.is_none() {
                let (format, written_relation, views) =
                    retained.producer_view().comparison().unwrap();
                assert_eq!((format, written_relation), (UInt64, relation), "{name}");
                for (view, original) in views.into_iter().zip(operands) {
                    assert!(
                        matches!(view, V::Shared(root) if root.id() == original.id()),
                        "{name}"
                    );
                }
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports, "{name}");

            let [a, b] =
                operands.map(|root| KernelTermExport::condition_machine_operand(root).unwrap());
            let native = StoredConditionTerm::unsigned_word64_order(relation, a, b);
            assert_eq!(
                native.producer_view().constant(),
                expected,
                "{name} (native)"
            );
            assert!(retained.matches_written_field(&native), "{name}");
        }
    }
}

#[cfg(test)]
mod shift_overflow_refusal_tests {
    use super::*;

    #[test]
    fn out_of_range_shift_count_does_not_fold_to_no_overflow() {
        let left = OldMachineTerm::constant(1);
        let right = OldMachineTerm::constant(40);

        assert_eq!(
            signed_shift_left_overflows_const(1, 40),
            None,
            "the helper must refuse to decide an out-of-range count"
        );
        assert_eq!(
            crate::kernel::StoredConditionTerm::signed_shift_left_overflows(
                left.clone(),
                right.clone()
            ),
            StoredConditionTerm::written_overflow(
                MachineIntegerType::Int32,
                OverflowOperation::ShiftLeft,
                [&left, &right].map(MachineOperandView::Old),
            ),
            "an out-of-range shift must not become the safe constant false"
        );
    }
}

/// Whether a proposition holds with no facts at all, by a constant structural
/// check: a condition that is the ground constant it asserts, a closed native
/// comparison, or a comparison of a term with itself whose value
/// ([`StoredConditionTerm::reflexive_value`]) is the one asserted.
///
/// Every `using` list consults this one rule, so a premise that states such a
/// fact needs no fact behind it wherever it is listed, and the kernel's
/// condition decision answers the same comparisons the same way.
pub(crate) fn proposition_holds_without_facts(proposition: &Proposition) -> bool {
    match proposition {
        p if let Some((actual, expected)) = p.literal_condition() => actual == expected,
        Proposition::ConditionIs(condition, value)
            if let Some(pair) = condition.pointer_equality() =>
        {
            *value && pair.is_reflexive()
        }
        Proposition::ConditionIs(condition, value)
            if let Some((format, relation, [left, right])) =
                condition.producer_view().comparison() =>
        {
            let constant = |operand: MachineOperandView<'_>| {
                operand
                    .written_literal()
                    .and_then(|literal| literal.constant_at(format))
                    .is_some()
            };
            let actual = if constant(left) && constant(right) {
                PureFactContext::decide_intrinsic_operand(condition.producer_view())
            } else {
                left.same_predicate_operand(right)
                    .then(|| relation.holds(0, 0))
            };
            actual == Some(*value)
        }
        Proposition::ConditionIs(condition, value) => {
            let operand = condition.producer_view();
            if let Some([left, right]) = operand.equality() {
                return *value && left.syntax_equal(right);
            }
            if operand.overflow().is_some() {
                return false;
            }
            if operand.float_identity_operands().is_some() {
                return operand.closed_float_predicate_value() == Some(*value);
            }
            if let Some((format, op, [left, right])) = operand.float_comparison() {
                return left
                    .literal_bits()
                    .zip(right.literal_bits())
                    .is_some_and(|(a, b)| format.compare_bits(a, b, op) == *value);
            }
            condition.reflexive_value() == Some(*value)
        }
        _ => false,
    }
}

/// Whether `proposition` holds by the range of its operand's format alone:
/// a comparison of one machine value with a constant that every value of
/// the format meets (maintainer direction, 2026-10-31). The value's range is
/// its own format's, or for the 32-bit widening of an 8- or 16-bit value
/// its source's: `widen(x) >= -128` for an `int8` `x`, `0 <= to_integer(b)`
/// for a `uint8` `b`. A bound past the range is not implied, and a fact the
/// context states is not consulted. One match on the root and its operands.
pub(crate) fn holds_by_format_range(proposition: &Proposition) -> bool {
    use CompareRelation as R;
    let Proposition::ConditionIs(condition, value) = proposition else {
        return false;
    };
    if condition.pointer_equality().is_some() {
        return false;
    }
    // The range of a machine operand read at `format`.
    fn machine_range(
        term: MachineOperandView<'_>,
        format: MachineIntegerType,
    ) -> Option<(i128, i128)> {
        let bounds = |ty: MachineIntegerType| {
            let (lo, hi) = ty.format().bounds();
            Some((i128::try_from(lo).ok()?, i128::try_from(hi).ok()?))
        };
        match term.narrow_widening32_operand() {
            // A 32-bit comparison reads a widened narrow value as its source
            // value, except an `int8`/`int16` value read unsigned.
            Some((source, _)) if format.format().bits() == 32 => (format.format().is_signed()
                || !source.format().is_signed())
            .then(|| bounds(source))
            .flatten(),
            _ if format.format().bits() < 32 && format.format().bits() > 0 => bounds(format),
            _ => None,
        }
    }
    let decide = |(lo, hi): (i128, i128), relation: R, constant: i128, flipped: bool| {
        // `x REL c`, or `c REL x` when `flipped`.
        let (low_true, high_true) = match (relation, flipped) {
            (R::LessThan, false) | (R::GreaterThan, true) => (hi < constant, lo >= constant),
            (R::LessEqual, false) | (R::GreaterEqual, true) => (hi <= constant, lo > constant),
            (R::GreaterThan, false) | (R::LessThan, true) => (lo > constant, hi <= constant),
            (R::GreaterEqual, false) | (R::LessEqual, true) => (lo >= constant, hi < constant),
            (R::Equal, _) => (
                lo == constant && hi == constant,
                constant < lo || constant > hi,
            ),
        };
        // `low_true`: every value meets it; `high_true`: none does.
        if low_true {
            Some(true)
        } else if high_true {
            Some(false)
        } else {
            None
        }
    };
    let view = condition.producer_view();
    let truth = if let Some((format, relation, [left, right])) = view.comparison() {
        let constant = |term: MachineOperandView<'_>| {
            match term {
                MachineOperandView::Old(term) => format.constant_from_term(term),
                MachineOperandView::Shared(term) => term.machine_literal()?.constant_at(format),
            }
            .and_then(MachineIntegerConstant::to_i128)
        };
        match (constant(left), constant(right)) {
            (None, Some(c)) => {
                machine_range(left, format).and_then(|range| decide(range, relation, c, false))
            }
            (Some(c), None) => {
                machine_range(right, format).and_then(|range| decide(range, relation, c, true))
            }
            _ => None,
        }
    } else if let Some((operator, [left, right])) =
        crate::kernel::machine_integer::comparison::written_integer_comparison(view)
    {
        use IntegerComparisonOperator as Op;
        let relation = match operator {
            Op::LessThan => R::LessThan,
            Op::LessEqual => R::LessEqual,
            Op::GreaterThan => R::GreaterThan,
            Op::GreaterEqual => R::GreaterEqual,
            Op::Equal | Op::NotEqual => return false,
        };
        let range = |term: &IntegerTerm| match term {
            IntegerTerm::Machine(machine) => machine
                .operand_view()
                .narrow_widening32_operand()
                .map_or(machine.ty(), |(source, _)| source)
                .format()
                .bounds(),
            _ => (num_bigint::BigInt::from(1), num_bigint::BigInt::from(0)),
        };
        let constant = |term: &IntegerTerm| term.as_const().and_then(|c| i128::try_from(c).ok());
        let in_range = |(lo, hi): (num_bigint::BigInt, num_bigint::BigInt)| {
            Some((i128::try_from(lo).ok()?, i128::try_from(hi).ok()?)).filter(|(lo, hi)| lo <= hi)
        };
        match (constant(&left), constant(&right)) {
            (None, Some(c)) => {
                in_range(range(&left)).and_then(|range| decide(range, relation, c, false))
            }
            (Some(c), None) => {
                in_range(range(&right)).and_then(|range| decide(range, relation, c, true))
            }
            _ => None,
        }
    } else {
        None
    };
    truth == Some(*value)
}

impl StoredConditionTerm {
    /// Reverse an exact shared equality without normalizing its written format.
    pub(in crate::kernel) fn mirrored_shared_equality(&self) -> Option<Self> {
        if let Some(reversed) = self.mirrored_pointer_equality() {
            return Some(reversed);
        }
        let root = self.root()?;
        if let Some(mirror) = root.mirrored_float_identity() {
            return Self::from_root(mirror);
        }
        let KernelTermNode::BoolCompare {
            format:
                format @ (MachineIntegerType::Int32
                | MachineIntegerType::UInt32
                | MachineIntegerType::Int64),
            relation: CompareRelation::Equal,
            arguments: [left, right],
        } = root.node()
        else {
            return None;
        };
        let reversed = KernelTerm::boolean_comparison_raw(
            *format,
            CompareRelation::Equal,
            [right.clone(), left.clone()],
        );
        Self::from_root(reversed)
    }
}

/// An equality or disequality with its sides swapped. `have a == b` and
/// `have b == a` establish one fact, so a `using` premise may name either spelling of the
/// fact the proof holds.
pub(crate) fn mirrored_equality(proposition: &Proposition) -> Option<Proposition> {
    let Proposition::ConditionIs(condition, value) = proposition else {
        return None;
    };
    if let Some([left, right]) = condition.operand_view().algebraic_equality() {
        let mirrored =
            StoredConditionTerm::from_root(KernelTerm::algebraic_equal_raw([right, left]))?;
        return Some(Proposition::condition_is(mirrored, *value));
    }
    if let Some(mirrored) = condition.mirrored_shared_equality() {
        return Some(Proposition::condition_is(mirrored, *value));
    }
    if let Some((op, [left, right])) =
        crate::kernel::machine_integer::comparison::written_integer_comparison(
            condition.producer_view(),
        )
    {
        if !matches!(
            op,
            IntegerComparisonOperator::Equal | IntegerComparisonOperator::NotEqual
        ) {
            return None;
        }
        let reversed = op.written_lookup(&right, &left);
        return Some(Proposition::condition_is(reversed, *value));
    }
    // A machine equality was mirrored by `mirrored_shared_equality` above.
    None
}

/// The one availability rule for a premise a `using` list names, over the
/// lookup `available` the site already owns: the premise holds with no facts
/// ([`proposition_holds_without_facts`]), or it or its mirrored equality
/// ([`mirrored_equality`]) is available. Every using list, and every checker
/// that matches a theorem requirement against listed evidence, asks this and
/// nothing else, so no site accepts a spelling another refuses.
pub(crate) fn listed_premise_holds(
    premise: &Proposition,
    available: impl Fn(&Proposition) -> bool,
) -> bool {
    if listed_premise_holds_with(premise, &available) {
        return true;
    }
    crate::kernel::arithmetic_comparison_form(premise)
        .is_some_and(|comparison| listed_premise_holds_with(&comparison, &available))
}

fn listed_premise_holds_with(
    premise: &Proposition,
    available: &impl Fn(&Proposition) -> bool,
) -> bool {
    proposition_holds_without_facts(premise)
        // Instantiating an Integer theorem preserves a constant arithmetic
        // DAG such as `0 == 0 + 0`, while a written citation may lower to
        // `true`. Both denote the same ground fact. The evaluator rejects
        // symbolic operands from cached shape flags and uses only the named
        // expression's shared DAG, never the available-fact collection.
        || matches!(premise, Proposition::ConditionIs(condition, expected)
            if crate::kernel::proof::integer_arithmetic::literal_integer_comparison_value(condition.operand_view())
                == Some(*expected))
        || holds_by_format_range(premise)
        || available(premise)
        || mirrored_equality(premise).is_some_and(|mirrored| available(&mirrored))
        // A conjunction holds when each conjunct does. A theorem's
        // `defined((t + pos) + 4)`, instantiated at `pos := r - x`, is the
        // two no-overflow conditions of its own sums; the fact written at
        // the call also carries `r - x`'s, nested differently.
        || matches!(premise, Proposition::And(left, right)
            if listed_premise_holds_with(left, available)
                && listed_premise_holds_with(right, available))
}

#[cfg(test)]
mod integer_equality_citation_tests {
    use super::*;

    #[test]
    fn listed_pointer_equalities_use_stored_operands_in_both_orders() {
        let _session = crate::kernel::VerificationSession::enter();
        let addresses = [Variable(709421), Variable(709422)].map(Address::symbolic);
        let offsets = [Variable(709423), Variable(709424)].map(AddressOffset::variable);
        let pointers = [3, 7].map(|count| {
            Pointer::new(addresses[0].clone(), ProgramType::Int32Pointer)
                .with_element_count(OldMachineTerm::uint64_constant(count))
        });
        let roots = |i: usize, j: usize| {
            [
                KernelTerm::address_equal_raw([
                    addresses[i].shared().clone(),
                    addresses[j].shared().clone(),
                ]),
                KernelTerm::address_offset_equal_raw([
                    offsets[i].shared().clone(),
                    offsets[j].shared().clone(),
                ]),
                KernelTerm::pointer_equal_raw([
                    pointers[i].shared().clone(),
                    pointers[j].shared().clone(),
                ]),
            ]
        };
        for ((root, reverse), reflexive) in
            roots(0, 1).into_iter().zip(roots(1, 0)).zip(roots(0, 0))
        {
            for truth in [true, false] {
                let premise = |term: &KernelTerm| {
                    Proposition::condition_is(
                        StoredConditionTerm::from_root(term.clone()).unwrap(),
                        truth,
                    )
                };
                assert_eq!(proposition_holds_without_facts(&premise(&reflexive)), truth);
                assert!(!proposition_holds_without_facts(&premise(&root)));
                assert!(listed_premise_holds(&premise(&root), |fact| matches!(fact,
                    Proposition::ConditionIs(term, polarity) if *polarity == truth && term.root() == Some(&reverse))));
            }
            assert!(
                [root, reverse, reflexive]
                    .iter()
                    .all(|term| !term.has_cached_native_argument())
            );
        }
    }

    #[test]
    fn listed_closed_native_order_is_checked_without_facts() {
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let condition = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                format,
                CompareRelation::LessThan,
                [
                    &crate::kernel::machine_integer::range::constant_word(format, &0.into())
                        .unwrap(),
                    &crate::kernel::machine_integer::range::constant_word(format, &2.into())
                        .unwrap(),
                ],
            );
            assert!(listed_premise_holds(
                &Proposition::condition_is(condition.clone(), true),
                |_| false
            ));
            assert!(!listed_premise_holds(
                &Proposition::condition_is(condition, false),
                |_| false
            ));
        }
    }

    #[test]
    fn listed_integer_constant_arithmetic_is_available_without_facts() {
        let zero: SharedIntegerTerm = IntegerTerm::constant_i64(0).into();
        let sum: SharedIntegerTerm = IntegerTerm::Add(zero.clone(), zero.clone()).into();
        let equality = IntegerComparisonOperator::Equal.written(zero.clone(), sum);
        assert!(listed_premise_holds(
            &Proposition::condition_is(equality.clone(), true),
            |_| false
        ));
        assert!(!listed_premise_holds(
            &Proposition::condition_is(equality, false),
            |_| false
        ));
        let symbolic = IntegerComparisonOperator::Equal.written(
            zero.clone(),
            IntegerTerm::Variable(Variable(931_001)).into(),
        );
        assert!(!listed_premise_holds(
            &Proposition::condition_is(symbolic, true),
            |_| false
        ));
        let undefined = IntegerComparisonOperator::Equal.written(
            IntegerTerm::truncating_quotient(
                IntegerTerm::constant_i64(1),
                IntegerTerm::constant_i64(0),
            )
            .into(),
            zero,
        );
        assert!(!listed_premise_holds(
            &Proposition::condition_is(undefined, true),
            |_| false
        ));
    }

    #[test]
    fn integer_equality_mirroring_preserves_polarity_and_exact_operands() {
        let left: SharedIntegerTerm = IntegerTerm::Variable(Variable(931_011)).into();
        let right: SharedIntegerTerm = IntegerTerm::Variable(Variable(931_012)).into();
        for polarity in [true, false] {
            let source = Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::Equal
                    .written(left.clone(), right.clone()),
                polarity,
            );
            let target = Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::Equal
                    .written(right.clone(), left.clone()),
                polarity,
            );
            assert_eq!(mirrored_equality(&source), Some(target.clone()));
            assert_eq!(mirrored_equality(&target), Some(source.clone()));
            assert!(listed_premise_holds(&target, |fact| fact == &source));
            let wrong_polarity = Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::Equal
                    .written(right.clone(), left.clone()),
                !polarity,
            );
            assert!(!listed_premise_holds(&wrong_polarity, |fact| fact == &source));
        }
        let ordered = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessThan.written(left, right),
            true,
        );
        assert!(mirrored_equality(&ordered).is_none());
    }
}

#[cfg(test)]
mod connective_walk_tests {
    use super::*;

    /// A right side whose left sibling already decides the connective is
    /// not asked, and the answer is the one asking it would give.
    #[test]
    fn a_decided_connective_does_not_ask_its_right_side() {
        let side = |name: u64| {
            Proposition::condition_is(
                StoredConditionTerm::signed_less_than(
                    OldMachineTerm::var(Variable(name)),
                    OldMachineTerm::constant(0),
                ),
                true,
            )
        };
        let (held, missing, other) = (side(1), side(2), side(3));
        let or = |left: &Proposition, right: &Proposition| {
            Proposition::Or(Box::new(left.clone()), Box::new(right.clone()))
        };
        let and = |left: &Proposition, right: &Proposition| {
            Proposition::And(Box::new(left.clone()), Box::new(right.clone()))
        };
        let walk = |root: &Proposition| {
            let asked = std::cell::RefCell::new(Vec::new());
            let result = first_unavailable_connective_side(root, &|side| {
                asked.borrow_mut().push(side.clone());
                side == &held
            })
            .cloned();
            (result, asked.into_inner())
        };
        // `held or missing` holds without asking `missing`.
        let (result, asked) = walk(&or(&held, &missing));
        assert_eq!(result, None);
        assert!(!asked.contains(&missing), "{asked:?}");
        // `missing or held` asks both and holds.
        let (result, asked) = walk(&or(&missing, &held));
        assert_eq!(result, None);
        assert!(asked.contains(&held));
        // `missing or other` names the disjunction.
        let root = or(&missing, &other);
        assert_eq!(walk(&root).0, Some(root.clone()));
        // `missing and held` names `missing` without asking `held`.
        let (result, asked) = walk(&and(&missing, &held));
        assert_eq!(result, Some(missing.clone()));
        assert!(!asked.contains(&held), "{asked:?}");
        // `held and missing` asks both and names `missing`.
        assert_eq!(walk(&and(&held, &missing)).0, Some(missing.clone()));
        // Nested: the decided disjunction skips its right side, and the
        // enclosing conjunction still asks its own.
        let (result, asked) = walk(&and(&or(&held, &missing), &other));
        assert_eq!(result, Some(other.clone()));
        assert!(
            !asked.contains(&missing) && asked.contains(&other),
            "{asked:?}"
        );
    }
}

/// Whether `root` follows from facts through its own `and`/`or` structure:
/// a side holds when `available` says so, a conjunction when both sides do,
/// a disjunction when either does. Returns the first side that fails, or
/// `None` when the goal holds. The walk is iterative because conjunction
/// spines are long, and it visits each side of the goal at most once. A
/// right side is not visited when its left side already decides the
/// connective: a disjunction whose left side holds, or a conjunction whose
/// left side fails.
pub(crate) fn first_unavailable_connective_side<'a>(
    root: &'a Proposition,
    available: &impl Fn(&Proposition) -> bool,
) -> Option<&'a Proposition> {
    enum Task<'a> {
        Visit(&'a Proposition),
        // The right side of a connective, visited only when the left side's
        // result, on top of the result stack, leaves the connective open.
        VisitRight(&'a Proposition, &'a Proposition),
        Join(&'a Proposition),
    }
    let mut tasks = vec![Task::Visit(root)];
    // Each finished side leaves the first unavailable side beneath it.
    let mut results: Vec<Option<&'a Proposition>> = Vec::new();
    while let Some(task) = tasks.pop() {
        crate::instrumentation::record_deterministic_work(1);
        match task {
            // Conjunction facts are admitted as their conjuncts. Do not
            // query a whole subtree again at every point along a spine.
            Task::Visit(side) if !matches!(side, Proposition::And(..)) && available(side) => {
                results.push(None);
            }
            Task::Visit(side @ (Proposition::And(left, right) | Proposition::Or(left, right))) => {
                tasks.push(Task::Join(side));
                tasks.push(Task::VisitRight(side, right));
                tasks.push(Task::Visit(left));
            }
            // The join reads the right side only when the left side leaves
            // the connective open: an available left disjunct joins to
            // `None`, and an unavailable left conjunct joins to itself,
            // whatever the right side gives. So the placeholder pushed for
            // an unread right side leaves every result unchanged, and the
            // right side is not asked. Asking it was not free: `available`
            // runs frozen atomic checkers, and the right disjunct of a
            // null-guarded requirement, `p == 0 or separate(memory(q),
            // memory(p->f))` with `p == 0` known, is a separation nothing
            // can establish, refused only after every route had asked the
            // owned members of its block to contain each side.
            Task::VisitRight(parent, right) => {
                let left = *results
                    .last()
                    .expect("a right side follows its left side's result");
                match (parent, left) {
                    (Proposition::Or(..), None) | (Proposition::And(..), Some(_)) => {
                        results.push(None);
                    }
                    _ => tasks.push(Task::Visit(right)),
                }
            }
            Task::Visit(side) => results.push(Some(side)),
            Task::Join(side) => {
                let right = results.pop().expect("a joined side has a right result");
                let left = results.pop().expect("a joined side has a left result");
                results.push(match side {
                    Proposition::And(..) => left.or(right),
                    // A disjunction needs one side; when neither holds, the
                    // disjunction itself is what is missing.
                    _ => left.and(right).map(|_| side),
                });
            }
        }
    }
    results.pop().expect("the root leaves one result")
}

#[cfg(test)]
mod format_range_premise_tests {
    use super::*;

    fn widen(source: MachineIntegerType, id: u64) -> OldMachineTerm {
        OldMachineTerm::machine_integer_cast(
            source,
            MachineIntegerType::Int32,
            OldMachineTerm::var(Variable(id)),
        )
    }

    fn holds(relation: CompareRelation, left: OldMachineTerm, bound: i32) -> bool {
        holds_by_format_range(&Proposition::condition_is(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                relation,
                [&left, &OldMachineTerm::constant(bound as u32)],
            ),
            true,
        ))
    }

    /// A premise its operand's format range implies is available at every
    /// narrow width; a bound one step past the range is not.
    #[test]
    fn a_premise_within_the_format_range_holds_and_one_past_it_does_not() {
        use CompareRelation::{GreaterEqual, LessEqual};
        for (source, lo, hi) in [
            (MachineIntegerType::Int8, -128, 127),
            (MachineIntegerType::UInt8, 0, 255),
            (MachineIntegerType::Int16, -32768, 32767),
            (MachineIntegerType::UInt16, 0, 65535),
        ] {
            assert!(holds(GreaterEqual, widen(source, 7), lo), "{source:?}");
            assert!(holds(LessEqual, widen(source, 7), hi), "{source:?}");
            assert!(!holds(GreaterEqual, widen(source, 7), lo + 1), "{source:?}");
            assert!(!holds(LessEqual, widen(source, 7), hi - 1), "{source:?}");
            // The Integer reading of the narrow value has the same range.
            let observed: SharedIntegerTerm =
                IntegerTerm::from_machine(source, OldMachineTerm::var(Variable(8)))
                    .unwrap()
                    .into();
            let at_least = |bound: i64| {
                holds_by_format_range(&Proposition::condition_is(
                    crate::kernel::IntegerComparisonOperator::LessEqual
                        .written(IntegerTerm::constant_i64(bound).into(), observed.clone()),
                    true,
                ))
            };
            assert!(at_least(lo as i64), "{source:?}");
            assert!(!at_least(lo as i64 + 1), "{source:?}");
        }
        // A 32-bit value's word has no narrower range to lend.
        assert!(!holds(GreaterEqual, OldMachineTerm::var(Variable(9)), -128));
    }
    #[test]
    fn shared_format_ranges_preserve_true_false_and_unknown_without_exports() {
        use crate::kernel::{KernelTerm, KernelTermExport, KernelType, VerificationSession};
        use MachineIntegerType as T;
        let cases = [
            (T::Int32, None),
            (T::UInt32, None),
            (T::Int64, None),
            (T::UInt64, None),
            (T::Int32, Some(T::Int8)),
            (T::Int32, Some(T::UInt8)),
            (T::Int32, Some(T::Int16)),
            (T::Int32, Some(T::UInt16)),
            (T::UInt32, Some(T::UInt8)),
            (T::UInt32, Some(T::UInt16)),
        ];
        for (index, (format, narrow)) in cases.into_iter().enumerate() {
            let _session = VerificationSession::enter();
            let variable = Variable(994000 + index as u64);
            let root = if let Some(source) = narrow {
                KernelTerm::machine_cast_shared(
                    MachineCastSpelling::Generic,
                    source,
                    format,
                    KernelTerm::variable(KernelType::Program(source.program_type()), variable),
                )
            } else {
                let leaf =
                    KernelTerm::variable(KernelType::Program(format.program_type()), variable);
                KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Add,
                    [leaf.clone(), leaf],
                )
            };
            let machine = SharedMachineIntegerTerm::from_shared(format, root).unwrap();
            assert!(!machine.has_boxed_operand());
            let observed: SharedIntegerTerm = IntegerTerm::Machine(machine).into();
            let (lo, hi) = narrow.unwrap_or(format).format().bounds();
            let (lo, hi) = (i128::try_from(lo).unwrap(), i128::try_from(hi).unwrap());
            let exports = KernelTermExport::machine_export_count();
            for bound in [lo - 1, lo, 1, hi, hi + 1] {
                for relation in [
                    CompareRelation::LessThan,
                    CompareRelation::LessEqual,
                    CompareRelation::GreaterThan,
                    CompareRelation::GreaterEqual,
                ] {
                    for flipped in [false, true] {
                        let constant: SharedIntegerTerm =
                            IntegerTerm::constant(bound.into()).into();
                        let (left, right) = if flipped {
                            (constant, observed.clone())
                        } else {
                            (observed.clone(), constant)
                        };
                        let operator = match relation {
                            CompareRelation::LessThan => IntegerComparisonOperator::LessThan,
                            CompareRelation::LessEqual => IntegerComparisonOperator::LessEqual,
                            CompareRelation::GreaterThan => IntegerComparisonOperator::GreaterThan,
                            CompareRelation::GreaterEqual => {
                                IntegerComparisonOperator::GreaterEqual
                            }
                            CompareRelation::Equal => unreachable!(),
                        };
                        let condition = operator.written(left, right);
                        let at = |value| {
                            let (a, b) = if flipped {
                                (bound, value)
                            } else {
                                (value, bound)
                            };
                            match relation {
                                CompareRelation::LessThan => a < b,
                                CompareRelation::LessEqual => a <= b,
                                CompareRelation::GreaterThan => a > b,
                                CompareRelation::GreaterEqual => a >= b,
                                _ => unreachable!(),
                            }
                        };
                        for truth in [true, false] {
                            assert_eq!(
                                holds_by_format_range(&Proposition::condition_is(
                                    condition.clone(),
                                    truth
                                )),
                                at(lo) == truth && at(hi) == truth,
                                "{format:?}/{narrow:?}, {relation:?} {bound}, flipped={flipped}, truth={truth}"
                            );
                        }
                    }
                }
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn shared_narrow_widening_view_matches_the_written_cast() {
        use crate::kernel::{KernelTermExport, KernelTermImport, VerificationSession};
        use MachineIntegerType as T;
        let _session = VerificationSession::enter();
        for (source, destination) in [
            (T::Int8, T::Int32),
            (T::UInt16, T::UInt32),
            (T::Int32, T::Int64),
            (T::UInt8, T::UInt64),
            (T::Int32, T::UInt32),
        ] {
            let variable = Variable(994101);
            let native = OldMachineTerm::Cast {
                spelling: MachineCastSpelling::Generic,
                from: source,
                to: destination,
                value: Box::new(OldMachineTerm::var(variable)),
            };
            let root = KernelTermImport::default()
                .machine_arithmetic(destination, &native)
                .unwrap();
            let exports = KernelTermExport::machine_export_count();
            let read = MachineOperandView::Shared(&root).narrow_widening32_operand();
            assert_eq!(
                read.map(|(ty, _)| ty),
                native.narrow_widening32_operand().map(|(ty, _)| ty)
            );
            if let Some((_, value)) = read {
                assert_eq!(value.variable(), Some(&variable));
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[cfg(test)]
    mod scaling_tests {
        use super::*;
        include!(
            "../../scaling_tests/kernel/primitives/term_operations/format_range_premise_tests.rs"
        );
        include!("../../scaling_tests/kernel/primitives/term_operations/null_address_tests.rs");
    }
}

#[cfg(test)]
mod untyped_pointer_type_tests {
    use super::*;
    use crate::kernel::effective_type::CAccessClass;

    /// Click's untyped `Pointer` is a pointer-width object pointer with no
    /// pointee, compatible with every object pointer type and with no C
    /// `void *` meaning of its own.
    #[test]
    fn every_program_type_query_answers_for_the_untyped_pointer() {
        let pointer = ProgramType::Pointer;
        assert!(pointer.is_pointer());
        assert!(pointer.is_object_pointer());
        assert!(!pointer.is_function_pointer());
        assert!(!pointer.is_character_pointer());
        assert_eq!(pointer.pointee_type(), None);
        assert_eq!(pointer.pointer_to(), None);
        assert_eq!(pointer.array_element_type(), None);
        assert_eq!(pointer.byte_width(), C_POINTER_BYTE_WIDTH);
        assert_eq!(pointer.abi_alignment(), C_POINTER_BYTE_WIDTH);
        assert!(!pointer.supports_scalar_array_write(false));
        assert!(pointer.is_signedness_view_of(pointer));
        assert!(!pointer.is_signedness_view_of(ProgramType::VoidPointer));
        for object_pointer in [
            ProgramType::VoidPointer,
            ProgramType::Int32Pointer,
            ProgramType::UInt8Pointer,
            ProgramType::Int8PointerPointer,
            ProgramType::Float64Pointer,
        ] {
            assert!(pointer.pointer_types_compatible(object_pointer));
            assert!(object_pointer.pointer_types_compatible(pointer));
        }
        let function = ProgramType::FunctionPointer(CallbackSignature::from_encoded(1));
        assert!(!pointer.pointer_types_compatible(function));
        assert!(!function.pointer_types_compatible(pointer));
        assert!(!pointer.pointer_types_compatible(ProgramType::UInt64));
        // A callback signature names no `Pointer`.
        assert_eq!(
            ProgramType::function_pointer_signature(ProgramType::Pointer, &[]),
            CallbackSignature::UNSPECIFIED
        );
        assert_eq!(
            ProgramType::function_pointer_signature(ProgramType::Void, &[ProgramType::Pointer]),
            CallbackSignature::UNSPECIFIED
        );
        // A load or store at `Pointer` may access any pointer cell, as one
        // at `void *` may.
        assert_eq!(
            CAccessClass::of_kernel_type(pointer),
            Some(CAccessClass::VOID_POINTER)
        );
        assert_eq!(crate::kernel::program_type_spelling(pointer), "Pointer");
    }

    /// A `Pointer` accepts and reads any object pointer value and a null one,
    /// and keeps it as stored; it accepts no integer and no function address.
    #[test]
    fn the_untyped_pointer_accepts_object_pointer_values() {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = ProgramType::Pointer;
        let typed = ProgramValue::typed_pointer(
            Address::symbolic(Variable(4_321)),
            ProgramType::Int32Pointer,
        );
        assert!(pointer.accepts(&typed));
        assert_eq!(pointer.read_cell(&typed), Some(typed.clone()));
        assert!(ProgramType::Int32Pointer.accepts(&typed.clone().retag_pointer(pointer)));
        assert!(pointer.accepts(&ProgramValue::typed_pointer(
            Address::null(),
            ProgramType::Int32Pointer
        )));
        assert!(!pointer.accepts(&ProgramValue::uint64_literal(0)));
        assert!(!pointer.accepts(&ProgramValue::typed_pointer(
            Address::symbolic_function(Variable(4_322)),
            ProgramType::Pointer
        )));
        assert_eq!(
            typed.clone().resource_argument_at_type(pointer),
            typed.retag_pointer(pointer)
        );
    }
}

#[cfg(test)]
mod word32_compare_view_parity_tests {
    use super::*;
    use crate::kernel::{
        KernelTerm, KernelTermExport, KernelType, MachineBinaryOp, MachineOperandView,
        VerificationSession,
    };

    fn roots(format: MachineIntegerType) -> Vec<KernelTerm> {
        let ty = KernelType::Program(format.program_type());
        let x = KernelTerm::variable(ty.clone(), Variable(990_200));
        let y = KernelTerm::variable(ty, Variable(990_201));
        let remainder = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Remainder,
            [x.clone(), KernelTerm::machine_word(format, 10)],
        );
        let sum =
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [x.clone(), y.clone()]);
        vec![
            x,
            y,
            remainder,
            sum,
            KernelTerm::machine_word(format, 0),
            KernelTerm::machine_word(format, 7),
            KernelTerm::machine_word(format, 10),
            KernelTerm::machine_word(format, u128::from(u32::MAX)),
        ]
    }

    /// The typed comparison applies the same folds as the exported route and
    /// builds the same condition.
    #[test]
    fn typed_word32_comparisons_match_the_exported_route() {
        let _session = VerificationSession::enter();
        let relations = [
            CompareRelation::LessThan,
            CompareRelation::LessEqual,
            CompareRelation::GreaterThan,
            CompareRelation::GreaterEqual,
            CompareRelation::Equal,
        ];
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
            let roots = roots(format);
            for left in &roots {
                for right in &roots {
                    for relation in relations {
                        let typed = StoredConditionTerm::word32_compare_views(
                            format,
                            relation,
                            [
                                MachineOperandView::Shared(left),
                                MachineOperandView::Shared(right),
                            ],
                        );
                        let exported = StoredConditionTerm::word32_compare(
                            format,
                            relation,
                            KernelTermExport::machine(left).expect("machine export"),
                            KernelTermExport::machine(right).expect("machine export"),
                        );
                        assert_eq!(
                            typed, exported,
                            "{format:?} {relation:?} {left:?} {right:?}"
                        );
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod folded_arithmetic_tests {
    use super::*;

    type Written = fn(MachineIntegerType, OldMachineTerm, OldMachineTerm) -> OldMachineTerm;
    type Viewed = fn(MachineIntegerType, [MachineOperandView<'_>; 2]) -> KernelTerm;

    fn assert_view_parity(
        written: Written,
        viewed: Viewed,
        operands: &[(OldMachineTerm, OldMachineTerm)],
    ) {
        use MachineIntegerType::{Int32, UInt32};
        for format in [Int32, UInt32] {
            for (left, right) in operands {
                let expected =
                    StoredMachineTerm::new(format, written(format, left.clone(), right.clone()));
                let [left, right] = [left, right].map(|operand| {
                    StoredMachineTerm::new(
                        format,
                        OldMachineTerm::operand32(format, operand.clone()),
                    )
                });
                let root = viewed(format, [left.operand_view(), right.operand_view()]);
                let actual = StoredMachineTerm::from_root(root).expect("32-bit word");
                assert_eq!(actual, expected, "{format:?}: {left:?}, {right:?}");
                assert_eq!(format!("{actual:?}"), format!("{expected:?}"));
            }
        }
    }

    /// Sums and differences over views take every fold and cancellation of
    /// the written constructors at both 32-bit formats. The `int32` operators
    /// read at `uint32` check that an operator of another format is not folded.
    #[test]
    fn add_and_subtract_over_views_match_the_written_constructors() {
        let _session = crate::kernel::VerificationSession::enter();
        let x = OldMachineTerm::var(Variable(1_017_011));
        let y = OldMachineTerm::var(Variable(1_017_012));
        let z = OldMachineTerm::var(Variable(1_017_013));
        let c = OldMachineTerm::constant;
        let node = |op, a: &OldMachineTerm, b: &OldMachineTerm| {
            OldMachineTerm::written_binary(MachineIntegerType::Int32, op, a.clone(), b.clone())
        };
        let sum = |a, b| node(MachineBinaryOp::Add, a, b);
        let difference = |a, b| node(MachineBinaryOp::Subtract, a, b);
        let sums = [
            (c(6), c(7)),
            (c(0xffff_ffff), c(3)),
            (x.clone(), c(0)),
            (c(0), x.clone()),
            (x.clone(), difference(&y, &x)),
            (difference(&y, &x), x.clone()),
            (difference(&c(0), &x), sum(&x, &y)),
            (difference(&c(0), &x), sum(&y, &x)),
            (sum(&x, &y), difference(&c(0), &x)),
            (x.clone(), y.clone()),
            (sum(&x, &y), z.clone()),
        ];
        assert_view_parity(
            OldMachineTerm::add_at,
            KernelTerm::machine_add_folded32,
            &sums,
        );
        let differences = [
            (c(6), c(7)),
            (x.clone(), c(0)),
            (x.clone(), x.clone()),
            (sum(&x, &y), sum(&x, &z)),
            (sum(&y, &x), sum(&z, &x)),
            (sum(&x, &y), sum(&z, &y)),
            (sum(&x, &y), x.clone()),
            (sum(&x, &y), y.clone()),
            (x.clone(), sum(&x, &y)),
            (y.clone(), sum(&x, &y)),
            (sum(&x, &y), sum(&x, &y)),
            (x.clone(), y.clone()),
            (c(0), x.clone()),
        ];
        assert_view_parity(
            OldMachineTerm::subtract_at,
            KernelTerm::machine_subtract_folded32,
            &differences,
        );
    }

    /// The view constructor builds the stored word that the written
    /// constructor builds, for every fold and for the unfolded product, at
    /// both 32-bit formats and for variable, literal and read operands.
    #[test]
    fn multiply_over_views_matches_the_written_constructor() {
        use MachineIntegerType::{Int32, UInt32};

        let _session = crate::kernel::VerificationSession::enter();
        let memory = SymbolicMemory::new().with_block("folded-product", 8);
        let read = OldMachineTerm::read_named(
            ProgramPoint::at(&(crate::kernel::intern_memory(memory))),
            Box::new(Address::new(
                "folded-product".into(),
                AddressOffset::constant(0),
            )),
            crate::kernel::LoadKind::Int32,
        );
        let x = OldMachineTerm::var(Variable(1_017_001));
        let y = OldMachineTerm::var(Variable(1_017_002));
        let c = OldMachineTerm::constant;
        let operands = [
            (c(6), c(7)),
            (c(0xffff_ffff), c(3)),
            (x.clone(), c(1)),
            (c(1), x.clone()),
            (x.clone(), c(0)),
            (c(0), read.clone()),
            (x.clone(), c(4)),
            (read.clone(), c(4)),
            (x.clone(), y.clone()),
            (read, x),
        ];
        for format in [Int32, UInt32] {
            for (left, right) in &operands {
                let written = StoredMachineTerm::new(
                    format,
                    OldMachineTerm::multiply_at(format, left.clone(), right.clone()),
                );
                let [left, right] = [left, right].map(|operand| {
                    StoredMachineTerm::new(
                        format,
                        OldMachineTerm::operand32(format, operand.clone()),
                    )
                });
                let root = KernelTerm::machine_multiply_folded32(
                    format,
                    [left.operand_view(), right.operand_view()],
                );
                let viewed = StoredMachineTerm::from_root(root).expect("32-bit product");
                assert_eq!(viewed, written, "{format:?}: {left:?} * {right:?}");
                assert_eq!(format!("{viewed:?}"), format!("{written:?}"));
            }
        }
    }
}

#[cfg(test)]
mod comparison_view_reader_parity_tests {
    use super::*;
    use crate::kernel::{KernelTerm, KernelType, MachineBinaryOp, MachineOperandView};

    fn roots(format: MachineIntegerType) -> [KernelTerm; 6] {
        let ty = KernelType::Program(format.program_type());
        let x = KernelTerm::variable(ty.clone(), Variable(993_520));
        let y = KernelTerm::variable(ty, Variable(993_521));
        [
            x.clone(),
            y.clone(),
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [x, y]),
            KernelTerm::machine_word(format, 0),
            KernelTerm::machine_word(format, 5),
            KernelTerm::machine_word(format, format.format().mask()),
        ]
    }

    const FORMATS: [MachineIntegerType; 5] = [
        MachineIntegerType::Int8,
        MachineIntegerType::Int32,
        MachineIntegerType::UInt32,
        MachineIntegerType::Int64,
        MachineIntegerType::UInt64,
    ];
    const RELATIONS: [CompareRelation; 5] = [
        CompareRelation::LessThan,
        CompareRelation::LessEqual,
        CompareRelation::GreaterThan,
        CompareRelation::GreaterEqual,
        CompareRelation::Equal,
    ];

    /// A comparison holds without facts on the typed operands exactly when it
    /// did on the exported written operands.
    #[test]
    fn typed_fact_free_comparisons_match_the_exported_route() {
        let _session = crate::kernel::VerificationSession::enter();
        let exported = |condition: &StoredConditionTerm, value: bool| {
            let (format, relation, [left, right]) = condition.written_comparison_operands()?;
            let actual = if format.constant_from_term(left).is_some()
                && format.constant_from_term(right).is_some()
            {
                PureFactContext::decide_intrinsic_operand(condition.producer_view())
            } else {
                (left == right).then(|| relation.holds(0, 0))
            };
            Some(actual == Some(value))
        };
        let mut holding = 0;
        for format in FORMATS {
            let roots = roots(format);
            for left in &roots {
                for right in &roots {
                    for relation in RELATIONS {
                        let condition = StoredConditionTerm::machine_compare_views(
                            format,
                            relation,
                            [
                                MachineOperandView::Shared(left),
                                MachineOperandView::Shared(right),
                            ],
                        );
                        for value in [true, false] {
                            let Some(expected) = exported(&condition, value) else {
                                continue;
                            };
                            holding += usize::from(expected);
                            let proposition = Proposition::condition_is(condition.clone(), value);
                            assert_eq!(
                                proposition_holds_without_facts(&proposition),
                                expected,
                                "{format:?} {relation:?} {value} {left:?} {right:?}"
                            );
                        }
                    }
                }
            }
        }
        assert!(holding > 0);
    }

    /// Every machine equality the exported fallback accepted is mirrored by
    /// its typed root.
    #[test]
    fn machine_equalities_mirror_through_their_typed_root() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in FORMATS {
            let roots = roots(format);
            for left in &roots {
                for right in &roots {
                    let condition = StoredConditionTerm::machine_compare_views(
                        format,
                        CompareRelation::Equal,
                        [
                            MachineOperandView::Shared(left),
                            MachineOperandView::Shared(right),
                        ],
                    );
                    let Some((_, _, [a, b])) = condition.producer_view().comparison() else {
                        continue;
                    };
                    let mirrored =
                        mirrored_equality(&Proposition::condition_is(condition.clone(), true));
                    let accepted = matches!(
                        format,
                        MachineIntegerType::Int32
                            | MachineIntegerType::UInt32
                            | MachineIntegerType::Int64
                    );
                    if !accepted {
                        continue;
                    }
                    let Some(Proposition::ConditionIs(mirrored, true)) = mirrored else {
                        panic!("{format:?} equality is mirrored: {left:?} {right:?}");
                    };
                    let (_, _, [c, d]) = mirrored.producer_view().comparison().unwrap();
                    assert!(c.same_predicate_operand(b) && d.same_predicate_operand(a));
                }
            }
        }
    }
}
