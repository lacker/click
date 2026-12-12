//! Local arithmetic rules used by selected-input normalization, and internal
//! plans selecting those rules for ordinary proof expansion.
#[cfg(test)]
use super::super::StoredConditionTerm;
use super::super::{
    Address, AddressBase, AddressOffset, ComparisonOperator, FloatClassification, FloatOperandView,
    KernelFloatType, OldMachineTerm, Pointer, Proposition, SignedDefinedWidth,
};
use crate::kernel::execution_value::storage_keys::ScalarStorageKey;

use crate::kernel::binary_term;
use crate::kernel::machine_integer::{Relation, comparison::directed_machine_comparison};
use crate::kernel::{
    CompareRelation, MachineOperandView as View, OffsetTree, OffsetView, OverflowOperation,
};
use crate::kernel::{IntegerTerm, MachineIntegerConstant, MachineIntegerType, PureFactContext};
use crate::kernel::{MachineBinaryOp, MachineUnaryOp};
use crate::kernel::{MachineCastSpelling, cast_term};
use crate::kernel::{constant_i64, constant_u32, constant_u64};
use std::collections::hash_map::DefaultHasher;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::sync::Arc;

mod word_view;
use word_view::{Key as WordKey, Node as WordNode, Word};

const SIGNED_MIN: i64 = i32::MIN as i64;
const SIGNED_MAX: i64 = i32::MAX as i64;
const MAX_TERM_PAYLOAD: usize = 256;

fn charge_payload(payload: usize) -> bool {
    payload <= MAX_TERM_PAYLOAD
        && !crate::instrumentation::deadline_exceeded_with_work(payload.max(1))
}

fn address_base_payload(block: &AddressBase) -> Option<usize> {
    let payload = match block {
        AddressBase::ContractResult
        | AddressBase::ContractException
        | AddressBase::AggregateReturn { .. }
        | AddressBase::StaticObject { .. }
        | AddressBase::AutomaticLocal { .. }
        | AddressBase::ReferenceCarrier { .. } => 1,
        AddressBase::Concrete(name) | AddressBase::Function(name) => {
            1usize.checked_add(name.len())?
        }
        AddressBase::StringLiteral { identity, bytes } => 1usize
            .checked_add(identity.payload_bytes())?
            .checked_add(bytes.len())?,
        AddressBase::PureFunctionApplication(_)
        | AddressBase::FunctionSymbolic(_)
        | AddressBase::ExternalArgument
        | AddressBase::ExternalObject(_)
        | AddressBase::Symbolic(_)
        | AddressBase::Load(_)
        | AddressBase::SliceData(_)
        | AddressBase::Heap(_)
        | AddressBase::Temporary(_) => 1,
    };
    (payload <= MAX_TERM_PAYLOAD).then_some(payload)
}

fn pointer_payload(pointer: &Address) -> Option<usize> {
    address_base_payload(&pointer.base)?.checked_add(pointer_offset_payload(&pointer.offset)?)
}

fn pointer_offset_payload(root: &AddressOffset) -> Option<usize> {
    let mut pending = vec![root];
    let mut payload = 0usize;
    while let Some(offset) = pending.pop() {
        payload = payload.checked_add(1)?;
        if payload > MAX_TERM_PAYLOAD {
            return None;
        }
        match offset.view() {
            OffsetView::Constant(_) | OffsetView::Variable(_) => {}
            OffsetView::Add(left, right) => {
                pending.push(left);
                pending.push(right);
            }
            OffsetView::Int32Scaled { index: value, .. }
            | OffsetView::Int64Scaled { index: value, .. } => {
                payload = payload.checked_add(pointer_index_payload(value.operand_view())?)?;
            }
        }
        if payload > MAX_TERM_PAYLOAD {
            return None;
        }
    }
    Some(payload)
}

// Preserve the certificate's occurrence budget and supported native syntax.
// The bounded walk never materializes the potentially much larger native tree.
fn pointer_index_payload(root: crate::kernel::MachineOperandView<'_>) -> Option<usize> {
    use crate::kernel::{MachineCastSpelling as E, MachineOperandView as V};
    let mut pending = vec![root];
    let mut total = 0usize;
    while let Some(view) = pending.pop() {
        if let Some(leaf) = operand_identity::pointer_leaf(view) {
            total = total.checked_add(leaf.payload()?)?;
        } else if let Some(leaf) = view
            .literal()
            .map(std::borrow::Cow::Owned)
            .or_else(|| view.read_source())
        {
            total = total.checked_add(bitvector_payload(&leaf)?)?;
        } else if let Some((format, op, operands)) = view.binary() {
            if !operand_identity::binary_supported(format, op) {
                return None;
            }
            total = total.checked_add(1)?;
            pending.extend(operands);
        } else if let Some((encoding, _, _, operand)) = view.cast() {
            if !matches!(
                encoding,
                E::Generic | E::Int64FromUInt32 | E::UInt64From32 | E::UInt32From64
            ) {
                return None;
            }
            total = total.checked_add(1)?;
            pending.push(operand);
        } else if let V::Old(term) = view {
            total = total.checked_add(bitvector_payload(term)?)?;
        } else {
            return None;
        }
        if total > MAX_TERM_PAYLOAD {
            return None;
        }
    }
    Some(total)
}

fn bitvector_payload(root: &OldMachineTerm) -> Option<usize> {
    let mut pending = vec![root];
    let mut payload = 0usize;
    while let Some(term) = pending.pop() {
        payload = payload.checked_add(1)?;
        if payload > MAX_TERM_PAYLOAD {
            return None;
        }
        match term {
            OldMachineTerm::RetainedLiteral(_) | OldMachineTerm::RetainedVariable(_) => {}
            // Integer operands are already interned by shallow identity.
            OldMachineTerm::IntegerToMachine { .. } => {}
            OldMachineTerm::FloatArithmetic(operation) => {
                pending.extend(operation.written_operands())
            }
            OldMachineTerm::RetainedBinary {
                format: MachineIntegerType::Int64,
                op: MachineBinaryOp::Add,
                left,
                right,
            }
            | binary_term!(Int32, BitwiseXor, left, right)
            | binary_term!(Int32, Add, left, right)
            | binary_term!(Int32, Subtract, left, right)
            | OldMachineTerm::RetainedBinary {
                format: MachineIntegerType::UInt64,
                op:
                    MachineBinaryOp::Add
                    | MachineBinaryOp::Subtract
                    | MachineBinaryOp::Multiply
                    | MachineBinaryOp::Divide
                    | MachineBinaryOp::Remainder
                    | MachineBinaryOp::BitwiseAnd
                    | MachineBinaryOp::BitwiseOr,
                left,
                right,
            }
            | binary_term!(Int32, BitwiseAnd, left, right)
            | binary_term!(Int32, BitwiseOr, left, right) => {
                pending.push(left);
                pending.push(right);
            }
            cast_term!(Int64FromUInt32, value)
            | cast_term!(UInt64From32, value)
            | cast_term!(UInt32From64, value) => pending.push(value),
            OldMachineTerm::Cast {
                spelling: MachineCastSpelling::Generic,
                value,
                ..
            } => pending.push(value),
            OldMachineTerm::PureFunctionApplication { name, arguments } => {
                payload = payload.checked_add(name.len())?;
                pending.extend(arguments.iter());
            }
            OldMachineTerm::IntegerAddress(pointer, _) => {
                payload = payload.checked_add(pointer_payload(pointer)?)?;
            }
            OldMachineTerm::MemoryLoad(_, pointer, _) => {
                // A read owns an interned state; only its written address
                // contributes syntax payload, never the state contents.
                payload = payload.checked_add(pointer_payload(pointer.address())?)?;
            }
            _ => return None,
        }
        if payload > MAX_TERM_PAYLOAD {
            return None;
        }
    }
    Some(payload)
}

fn charge_pointer_offset(offset: &AddressOffset) -> bool {
    pointer_offset_payload(offset).is_some_and(charge_payload)
}

fn charge_pointer(pointer: &Address) -> bool {
    pointer_payload(pointer).is_some_and(charge_payload)
}

fn charge_address_base(block: &AddressBase) -> bool {
    address_base_payload(block).is_some_and(charge_payload)
}

fn charge_bitvector(term: &OldMachineTerm) -> bool {
    bitvector_payload(term).is_some_and(charge_payload)
}

fn charge_map_insert(offset: &AddressOffset, map_len: usize) -> bool {
    let comparisons = (usize::BITS - map_len.max(1).leading_zeros()) as usize;
    pointer_offset_payload(offset).is_some_and(|payload| {
        !crate::instrumentation::deadline_exceeded_with_work(
            payload.saturating_mul(comparisons).max(1),
        )
    })
}

/// Bounds over plain words can use the existing bounded shared walker. Keep
/// the written reader for other shapes whose certificate payload rules still
/// depend on compatibility fields.
enum BoundOperand<'a> {
    Plain(View<'a>),
    Written(std::borrow::Cow<'a, OldMachineTerm>),
}

impl<'a> BoundOperand<'a> {
    fn new(operand: View<'a>, format: MachineIntegerType) -> Option<Self> {
        if let View::Shared(root) = operand
            && root.plain_word_depth().is_some()
            && (format == MachineIntegerType::UInt64
                || root.is_machine_variable()
                || operand.written_literal().is_some())
        {
            return Some(Self::Plain(operand));
        }
        Some(Self::Written(operand.try_written_predicate_operand().ok()?))
    }

    fn view(&self) -> View<'_> {
        match self {
            Self::Plain(view) => *view,
            Self::Written(word) => View::Old(word),
        }
    }

    fn payload(&self) -> Option<usize> {
        match self {
            Self::Plain(view)
                if view.written_literal_bits().is_some() || view.variable().is_some() =>
            {
                Some(1)
            }
            Self::Plain(view) => pointer_index_payload(*view),
            Self::Written(word) => bitvector_payload(word),
        }
    }

    fn word32_constant(&self) -> Option<u32> {
        // The compatibility reader also truncates an unsized literal.
        self.view()
            .written_word32()
            .or_else(|| self.view().word32_constant())
    }

    fn uint64_constant(&self) -> Option<u64> {
        self.view().written_unsigned64_constant()
    }
}

fn written_order_premise(
    proposition: &Proposition,
    accepts_format: impl FnOnce(MachineIntegerType) -> bool,
) -> Option<(MachineIntegerType, CompareRelation, [View<'_>; 2])> {
    let Proposition::ConditionIs(condition, true) = proposition else {
        return None;
    };
    let (format, relation, operands) = condition.producer_view().comparison()?;
    (relation != CompareRelation::Equal && accepts_format(format))
        .then_some((format, relation, operands))
}

fn checked_bounds(
    format: MachineIntegerType,
    operands: [View<'_>; 2],
) -> Option<[BoundOperand<'_>; 2]> {
    let [Some(left), Some(right)] = operands.map(|operand| BoundOperand::new(operand, format))
    else {
        return None;
    };
    (left.payload().is_some_and(charge_payload) && right.payload().is_some_and(charge_payload))
        .then_some([left, right])
}

/// Read and charge a word order premise in written operand order.
fn charged_signed_bound(
    proposition: &Proposition,
) -> Option<(MachineIntegerType, CompareRelation, [BoundOperand<'_>; 2])> {
    // Rule K8 files native narrow orders alongside the orders of their
    // widened operands.
    let (format, relation, operands) = written_order_premise(proposition, |format| {
        matches!(
            format,
            MachineIntegerType::Int32
                | MachineIntegerType::UInt32
                | MachineIntegerType::Int8
                | MachineIntegerType::UInt8
                | MachineIntegerType::Int16
                | MachineIntegerType::UInt16
        )
    })?;
    Some((format, relation, checked_bounds(format, operands)?))
}

fn address_base_equal(left: &AddressBase, right: &AddressBase) -> bool {
    match (left, right) {
        (AddressBase::Concrete(left), AddressBase::Concrete(right))
        | (AddressBase::Function(left), AddressBase::Function(right)) => left == right,
        (
            AddressBase::StringLiteral {
                identity: left_identity,
                bytes: left_bytes,
            },
            AddressBase::StringLiteral {
                identity: right_identity,
                bytes: right_bytes,
            },
        ) => left_identity == right_identity && left_bytes == right_bytes,
        (AddressBase::FunctionSymbolic(left), AddressBase::FunctionSymbolic(right))
        | (AddressBase::Symbolic(left), AddressBase::Symbolic(right)) => left == right,
        (AddressBase::ExternalArgument, AddressBase::ExternalArgument)
        | (AddressBase::Heap(_), AddressBase::Heap(_))
        | (AddressBase::Temporary(_), AddressBase::Temporary(_))
        | (
            AddressBase::ContractResult
            | AddressBase::ContractException
            | AddressBase::AggregateReturn { .. }
            | AddressBase::StaticObject { .. }
            | AddressBase::AutomaticLocal { .. }
            | AddressBase::ReferenceCarrier { .. },
            AddressBase::ContractResult
            | AddressBase::ContractException
            | AddressBase::AggregateReturn { .. }
            | AddressBase::StaticObject { .. }
            | AddressBase::AutomaticLocal { .. }
            | AddressBase::ReferenceCarrier { .. },
        ) => left == right,
        _ => false,
    }
}

fn pointer_index_equal(
    left: crate::kernel::MachineOperandView<'_>,
    right: crate::kernel::MachineOperandView<'_>,
) -> bool {
    if !pointer_index_payload(left).is_some_and(charge_payload)
        || !pointer_index_payload(right).is_some_and(charge_payload)
    {
        return false;
    }
    let mut pending = vec![(left, right)];
    while let Some((left, right)) = pending.pop() {
        if let (Some(left), Some(right)) = (
            operand_identity::pointer_leaf(left),
            operand_identity::pointer_leaf(right),
        ) {
            if !left.equal(&right) {
                return false;
            }
            continue;
        }
        let a = left
            .literal()
            .map(std::borrow::Cow::Owned)
            .or_else(|| left.read_source());
        let b = right
            .literal()
            .map(std::borrow::Cow::Owned)
            .or_else(|| right.read_source());
        if let (Some(a), Some(b)) = (a, b) {
            if !legacy_bitvector_equal_after_payload_check(&a, &b) {
                return false;
            }
        } else if let (Some((af, ao, [al, ar])), Some((bf, bo, [bl, br]))) =
            (left.binary(), right.binary())
        {
            if (af, ao) != (bf, bo) || !operand_identity::binary_supported(af, ao) {
                return false;
            }
            pending.push((al, bl));
            pending.push((ar, br));
        } else if let (Some((ae, af, at, av)), Some((be, bf, bt, bv))) = (left.cast(), right.cast())
        {
            if (ae, af, at) != (be, bf, bt) {
                return false;
            }
            pending.push((av, bv));
        } else {
            return false;
        }
    }
    true
}

fn address_offset_equal(left: &AddressOffset, right: &AddressOffset) -> bool {
    let mut pending = vec![(left, right)];
    while let Some((left, right)) = pending.pop() {
        match (left.view(), right.view()) {
            (OffsetView::Constant(left), OffsetView::Constant(right)) => {
                if left != right {
                    return false;
                }
            }
            (OffsetView::Variable(left), OffsetView::Variable(right)) => {
                if left != right {
                    return false;
                }
            }
            (
                OffsetView::Add(left_first, left_second),
                OffsetView::Add(right_first, right_second),
            ) => {
                pending.push((left_first, right_first));
                pending.push((left_second, right_second));
            }
            (
                OffsetView::Int32Scaled {
                    index: left,
                    byte_width: left_width,
                },
                OffsetView::Int32Scaled {
                    index: right,
                    byte_width: right_width,
                },
            ) if left_width == right_width => {
                if !pointer_index_equal(left.operand_view(), right.operand_view()) {
                    return false;
                }
            }
            (
                OffsetView::Int64Scaled {
                    index: left,
                    byte_width: left_width,
                    unsigned: left_unsigned,
                },
                OffsetView::Int64Scaled {
                    index: right,
                    byte_width: right_width,
                    unsigned: right_unsigned,
                },
            ) if left_width == right_width && left_unsigned == right_unsigned => {
                if !pointer_index_equal(left.operand_view(), right.operand_view()) {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

fn address_equal(left: &Address, right: &Address) -> bool {
    charge_pointer(left)
        && charge_pointer(right)
        && address_base_equal(&left.base, &right.base)
        && address_offset_equal(&left.offset, &right.offset)
}

mod operand_identity;

/// Compare only the bounded structural fragment accepted by `bitvector_payload`.
/// This avoids recursive equality on attacker-controlled expression depth after
/// the payload has already been charged.
fn bitvector_equal(left: &OldMachineTerm, right: &OldMachineTerm) -> bool {
    operand_identity::equal(
        crate::kernel::MachineOperandView::Old(left),
        crate::kernel::MachineOperandView::Old(right),
    )
}

fn legacy_bitvector_equal(left: &OldMachineTerm, right: &OldMachineTerm) -> bool {
    if !charge_bitvector(left) || !charge_bitvector(right) {
        return false;
    }
    legacy_bitvector_equal_after_payload_check(left, right)
}

fn legacy_bitvector_equal_after_payload_check(
    left: &OldMachineTerm,
    right: &OldMachineTerm,
) -> bool {
    let mut pending = vec![(left, right)];
    while let Some((left, right)) = pending.pop() {
        if let (Some(left), Some(right)) = (
            operand_identity::pointer_leaf(View::Old(left)),
            operand_identity::pointer_leaf(View::Old(right)),
        ) {
            if !left.equal(&right) {
                return false;
            }
            continue;
        }
        if let (Some(left), Some(right)) =
            (left.written_literal_bits(), right.written_literal_bits())
        {
            if !operand_identity::literal_equal(left, right) {
                return false;
            }
            continue;
        }
        match (left, right) {
            (cast_term!(Int64FromUInt32, left), cast_term!(Int64FromUInt32, right))
            | (cast_term!(UInt64From32, left), cast_term!(UInt64From32, right))
            | (cast_term!(UInt32From64, left), cast_term!(UInt32From64, right)) => {
                pending.push((left, right));
            }
            (
                OldMachineTerm::IntegerToMachine {
                    value: left,
                    destination: left_destination,
                },
                OldMachineTerm::IntegerToMachine {
                    value: right,
                    destination: right_destination,
                },
            ) => {
                if left_destination != right_destination || left != right {
                    return false;
                }
            }
            (
                OldMachineTerm::Cast {
                    spelling: MachineCastSpelling::Generic,
                    value: left,
                    from: left_source,
                    to: left_destination,
                },
                OldMachineTerm::Cast {
                    spelling: MachineCastSpelling::Generic,
                    value: right,
                    from: right_source,
                    to: right_destination,
                },
            ) => {
                if left_source != right_source || left_destination != right_destination {
                    return false;
                }
                pending.push((left, right));
            }
            (
                OldMachineTerm::PureFunctionApplication {
                    name: left_name,
                    arguments: left_arguments,
                },
                OldMachineTerm::PureFunctionApplication {
                    name: right_name,
                    arguments: right_arguments,
                },
            ) if left_name == right_name && left_arguments.len() == right_arguments.len() => {
                pending.extend(left_arguments.iter().zip(right_arguments.iter()));
            }
            _ => {
                use crate::kernel::BitvectorBinaryOp as Op;
                let (
                    Some((operator, left_first, left_second)),
                    Some((other, right_first, right_second)),
                ) = (left.as_binary(), right.as_binary())
                else {
                    return false;
                };
                let compared = matches!(
                    operator,
                    Op::Machine(
                        crate::kernel::MachineIntegerType::Int32,
                        crate::kernel::MachineBinaryOp::Add
                    ) | Op::Machine(
                        crate::kernel::MachineIntegerType::Int32,
                        crate::kernel::MachineBinaryOp::Subtract
                    ) | Op::Machine(
                        crate::kernel::MachineIntegerType::Int32,
                        crate::kernel::MachineBinaryOp::BitwiseAnd
                    ) | Op::Machine(
                        crate::kernel::MachineIntegerType::Int32,
                        crate::kernel::MachineBinaryOp::BitwiseOr
                    ) | Op::Machine(
                        crate::kernel::MachineIntegerType::Int32,
                        crate::kernel::MachineBinaryOp::BitwiseXor
                    ) | Op::Machine(MachineIntegerType::Int64, MachineBinaryOp::Add)
                        | Op::Machine(
                            MachineIntegerType::UInt64,
                            MachineBinaryOp::Add
                                | MachineBinaryOp::Subtract
                                | MachineBinaryOp::Multiply
                                | MachineBinaryOp::Divide
                                | MachineBinaryOp::Remainder
                                | MachineBinaryOp::BitwiseAnd
                                | MachineBinaryOp::BitwiseOr
                        )
                        | Op::Float32(_)
                        | Op::Float64(_)
                );
                if operator != other || !compared {
                    return false;
                }
                pending.push((left_first, right_first));
                pending.push((left_second, right_second));
            }
        }
    }
    true
}

/// The canonical mask-and-zero spelling can be charged without exporting
/// either predicate operand. Other constant expressions keep their legacy
/// reading and admission checks.
fn literal_alignment_parts([left, right]: [View<'_>; 2]) -> Option<(&Address, u64)> {
    let zero = |operand: View<'_>| {
        operand.written_literal().is_some_and(|literal| {
            matches!(
                literal.written_bits(),
                (MachineIntegerType::Int64 | MachineIntegerType::UInt64, 0)
            )
        })
    };
    let masked = if zero(right) {
        left
    } else if zero(left) {
        right
    } else {
        return None;
    };
    let (MachineIntegerType::UInt64, MachineBinaryOp::BitwiseAnd, [left, right]) =
        masked.binary()?
    else {
        return None;
    };
    let (address, mask) = if let Some(address) = left.written_integer_address() {
        (address, right)
    } else {
        (right.written_integer_address()?, left)
    };
    Some((address, mask.written_literal()?.unsigned64()?))
}

/// Recognize the kernel's alignment proposition only after its complete
/// bitvector payload has been walked and charged.  `as_pointer_alignment`
/// uses the convenience `uint64_as_const` recognizer, whose implementation is
/// recursive for constant expressions; keeping it behind this bounded walk
/// makes attacker-controlled depth fail before that helper is reached.
pub(crate) fn checked_pointer_alignment(
    field: &crate::kernel::StoredConditionTerm,
) -> Option<(&Address, u64)> {
    use crate::kernel::MachineOperandView;
    let is_mask = |operand: MachineOperandView<'_>| {
        matches!(
            operand.binary(),
            Some((MachineIntegerType::UInt64, MachineBinaryOp::BitwiseAnd, _))
        )
    };
    if let Some(sides) = field.integer_alignment_sides() {
        fn word(side: &crate::kernel::KernelTerm) -> Option<crate::kernel::MachineOperandView<'_>> {
            crate::kernel::primitives::observed_word_view(side).map(|(_, view)| view)
        }
        if !sides
            .into_iter()
            .any(|side| word(side).is_some_and(is_mask))
        {
            return None;
        }
        for side in sides {
            match side.node() {
                crate::kernel::KernelTermNode::IntegerLiteral(_) => {}
                _ if word(side).is_some_and(|view| word_view::charge(Word(view))) => {}
                _ => return None,
            }
        }
        return crate::kernel::primitives::integer_root_pointer_alignment(sides);
    }
    let (MachineIntegerType::Int64, CompareRelation::Equal, operands) =
        field.producer_view().comparison()?
    else {
        return None;
    };
    if let Some((address, mask)) = literal_alignment_parts(operands) {
        if !operands
            .into_iter()
            .all(|operand| word_view::charge(Word(operand)))
        {
            return None;
        }
        let alignment = mask.checked_add(1)?;
        return alignment.is_power_of_two().then_some((address, alignment));
    }
    let (_, [left, right]) = field.written_machine_predicate_operands()?;
    if !(is_mask(MachineOperandView::Old(left)) || is_mask(MachineOperandView::Old(right)))
        || !charge_bitvector(left)
        || !charge_bitvector(right)
    {
        return None;
    }
    crate::kernel::primitives::word64_alignment([left, right].map(MachineOperandView::Old))
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum SpecialArithmeticNode {
    IntegerCastIdentity {
        bounds: Vec<usize>,
        result: Proposition,
    },

    UnsignedSumBound {
        bounds: Vec<usize>,
        result: Proposition,
    },
    /// Translate one exact pointer equality using explicitly listed scalar
    /// bounds.  The relation premise is one of `premises`; every bound index
    /// must name a scalar signed comparison in that same premise slice.
    PointerTranslation {
        relation: usize,
        bounds: Vec<usize>,
        result: Proposition,
    },
    /// Establish one alignment proposition from one exact alignment premise.
    /// `None` is reserved for intrinsic allocator/static alignment and is
    /// checked structurally, never by searching a context.
    PointerAlignment {
        premise: Option<usize>,
        result: Proposition,
    },
    /// Establish a tagged pointer-word equality from one exact recorded word
    /// equality and any exact alignment premises needed by tag operations.
    PointerWordEquality {
        relation: usize,
        alignments: Vec<usize>,
        result: Proposition,
    },
    /// Establish a tagged pointer-word equality directly from exact
    /// alignment facts.  Unlike `PointerWordEquality`, this rule is for a
    /// word expression produced by the current execution rather than an
    /// explicitly recorded word-equality relation.
    PointerWordFromAlignment {
        alignments: Vec<usize>,
        result: Proposition,
    },
    /// Prove a reflexive IEEE comparison from one exact finite classification.
    FloatReflexive {
        finite: usize,
        result: Proposition,
    },
    FloatBound {
        premise: usize,
        result: Proposition,
    },
    /// Establish `defined(left + right)` or `defined(left - right)` over
    /// `width` (`int32` or `int64`) from each operand's range: the width
    /// range of its root constructor (a constant, or for `int64` a value
    /// widened from 32 bits), narrowed by the listed premises. Each listed
    /// premise is a constant order or equality fact of that width on one
    /// operand; the checker reads it directly, so its work is one lookup per
    /// listed bound and never a context scan.
    SignedDefined {
        width: SignedDefinedWidth,
        bounds: Vec<usize>,
        result: Proposition,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct SpecialArithmeticPlan {
    pub(crate) nodes: Vec<SpecialArithmeticNode>,
    pub(crate) conclusion: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ArithmeticRuleError {
    InvalidIntegerProductBounds(usize),
    InvalidIntegerDivisionBounds(usize),
    InvalidIntegerMultiplyOrder(usize),
    InvalidIntegerQuotientBound(usize),
    InvalidIntegerBoundExclusion(usize),
    InvalidIntegerRelationTransport(usize),
    InvalidIntegerQuotientShift(usize),
    InvalidIntegerCastIdentity(usize),
    InvalidIntegerOperationIdentity(usize),
    InvalidPremise(usize),
    InvalidOperator(usize),
    NodeResultMismatch(usize),
    WorkLimitExceeded,
}

/// The signed operation and ordered operands named by an explicit nonoverflow guard.
pub(crate) fn signed_definedness_operands(
    proposition: &Proposition,
) -> Option<SignedDefinedOperation<'_>> {
    use crate::kernel::machine_integer::comparison::ComparisonOperand;
    use crate::kernel::{KernelTermExport, MachineOperandView};
    let Proposition::ConditionIs(condition, false) = proposition else {
        return None;
    };
    let (format, operation, operands) = condition.producer_view().overflow()?;
    let width = match format {
        MachineIntegerType::Int32 => SignedDefinedWidth::Int32,
        MachineIntegerType::Int64 => SignedDefinedWidth::Int64,
        _ => return None,
    };
    let subtract = match operation {
        OverflowOperation::Add => false,
        OverflowOperation::Subtract => true,
        _ => return None,
    };
    let [left, right] = operands.map(|side| match side {
        MachineOperandView::Old(value) => Some(ComparisonOperand::Written(value)),
        MachineOperandView::Shared(root) => side
            .try_retain(format)
            .map(ComparisonOperand::Observation)
            .or_else(|| {
                KernelTermExport::condition_machine_operand(root)
                    .ok()
                    .map(ComparisonOperand::Owned)
            }),
    });
    Some((width, [left?, right?], subtract))
}

/// The signed value of a borrowed constant at this width.
pub(crate) fn signed_width_constant_view(
    width: SignedDefinedWidth,
    term: crate::kernel::MachineOperandView<'_>,
) -> Option<i64> {
    match width {
        SignedDefinedWidth::Int32 => term.word32_constant().map(|bits| i64::from(bits as i32)),
        SignedDefinedWidth::Int64 => term.int64_constant(),
    }
}

/// A constant fixed by a true machine equality of the requested width.
pub(crate) fn exact_signed_equality_constant<'a>(
    width: SignedDefinedWidth,
    fact: &Proposition,
    term: impl Into<crate::kernel::MachineOperandView<'a>>,
) -> Option<i64> {
    use crate::kernel::{CompareRelation, machine_operand_syntax_cmp};
    let Proposition::ConditionIs(condition, true) = fact else {
        return None;
    };
    let (format, CompareRelation::Equal, [left, right]) = condition.producer_view().comparison()?
    else {
        return None;
    };
    if !matches!(
        (width, format),
        (
            SignedDefinedWidth::Int32,
            MachineIntegerType::Int32 | MachineIntegerType::UInt32
        ) | (SignedDefinedWidth::Int64, MachineIntegerType::Int64)
    ) {
        return None;
    }
    let term = term.into();
    if machine_operand_syntax_cmp(term, left).is_eq() {
        signed_width_constant_view(width, right)
    } else if machine_operand_syntax_cmp(term, right).is_eq() {
        signed_width_constant_view(width, left)
    } else {
        None
    }
}

/// What one explicitly supplied constant fact says about an operand.
/// The source fact remains the witness; matching reads only its two endpoints.
pub(crate) fn signed_constant_bound_on_view(
    width: SignedDefinedWidth,
    premise: &Proposition,
    term: crate::kernel::MachineOperandView<'_>,
) -> Option<(Option<i64>, Option<i64>)> {
    let format = match width {
        SignedDefinedWidth::Int32 => MachineIntegerType::Int32,
        SignedDefinedWidth::Int64 => MachineIntegerType::Int64,
    };
    let key = crate::kernel::equality_graph::MachineAtom::from_operand(format, term);
    signed_constant_bound_on_key(width, premise, &key)
}

fn signed_constant_bound_on_key(
    width: SignedDefinedWidth,
    premise: &Proposition,
    key: &crate::kernel::equality_graph::MachineAtom,
) -> Option<(Option<i64>, Option<i64>)> {
    use crate::kernel::equality_graph::MachineAtom;
    use crate::kernel::machine_integer::{Relation, comparison::comparison_field_view};
    let Proposition::ConditionIs(condition, value) = premise else {
        return None;
    };
    let view = comparison_field_view(condition.producer_view(), *value)?;
    let format = match width {
        SignedDefinedWidth::Int32 => MachineIntegerType::Int32,
        SignedDefinedWidth::Int64 => MachineIntegerType::Int64,
    };
    if view.format != format
        && !(format == MachineIntegerType::Int32
            && view.format == MachineIntegerType::UInt32
            && view.relation == Relation::Equal)
    {
        return None;
    }
    let [left, right] =
        [&view.operands[0], &view.operands[1]].map(|operand| operand.operand_view());
    let same = |operand| &MachineAtom::from_operand(format, operand) == key;
    if view.relation == Relation::Equal {
        let constant = if same(left) {
            signed_width_constant_view(width, right)?
        } else if same(right) {
            signed_width_constant_view(width, left)?
        } else {
            return None;
        };
        return Some((Some(constant), Some(constant)));
    }
    let strict = match view.relation {
        Relation::Less => true,
        Relation::LessEqual => false,
        _ => return None,
    };
    let step = i64::from(strict);
    let (minimum, maximum) = width.range();
    if same(left)
        && let Some(constant) = signed_width_constant_view(width, right)
    {
        let bound = constant
            .checked_sub(step)
            .filter(|bound| *bound >= minimum)?;
        return Some((None, Some(bound)));
    }
    if same(right)
        && let Some(constant) = signed_width_constant_view(width, left)
    {
        let bound = constant
            .checked_add(step)
            .filter(|bound| *bound <= maximum)?;
        return Some((Some(bound), None));
    }
    None
}

/// The range `term` has from its width and the listed bounds on it.
/// The operation a `defined(a + b)` or `defined(a - b)` result checks. A
/// result whose operands carry definedness of their own, such as a read
/// through a resource view or an inner sum, lowers to a conjunction: its
/// operation is the one overflow conjunct no other conjunct takes as an
/// operand, and every other conjunct must be a conjunct of a cited premise,
/// which marks that premise used.
pub(crate) type SignedDefinedOperation<'a> = (
    SignedDefinedWidth,
    [crate::kernel::machine_integer::comparison::ComparisonOperand<'a>; 2],
    bool,
);

enum IntervalLeaf<'a> {
    Written(&'a Proposition),
    Arithmetic(crate::kernel::machine_integer::definedness::OverflowQueryView),
}

impl<'a> IntervalLeaf<'a> {
    fn operation(&self) -> Option<SignedDefinedOperation<'a>> {
        use crate::kernel::machine_integer::Operation;
        match self {
            Self::Arithmetic(query) => {
                let width = match query.format {
                    MachineIntegerType::Int32 => SignedDefinedWidth::Int32,
                    MachineIntegerType::Int64 => SignedDefinedWidth::Int64,
                    _ => return None,
                };
                let subtract = match query.operation {
                    Operation::Add => false,
                    Operation::Subtract => true,
                    Operation::Multiply => return None,
                };
                Some((width, query.operands.clone(), subtract))
            }
            Self::Written(proposition) => signed_definedness_operands(proposition),
        }
    }
}

/// Read one complete signed addition/subtraction domain without constructing
/// an overflow proposition or exporting its shared operands. Compound domains
/// remain the responsibility of the certificate's outer-operation selection.
pub(crate) fn signed_definedness_query(
    proposition: &Proposition,
) -> Option<SignedDefinedOperation<'_>> {
    if let Some(query) =
        crate::kernel::machine_integer::definedness::ordinary_arithmetic_guard_view(proposition)
    {
        IntervalLeaf::Arithmetic(query).operation()
    } else {
        IntervalLeaf::Written(proposition).operation()
    }
}

impl SpecialArithmeticNode {}

fn pointer_sides(
    proposition: &Proposition,
) -> Option<(
    &AddressOffset,
    &AddressOffset,
    Option<(&AddressBase, &AddressBase)>,
)> {
    let Proposition::ConditionIs(field, true) = proposition else {
        return None;
    };
    match field.pointer_equality()? {
        crate::kernel::PointerEquality::Pointer([left, right]) => {
            let left = left.node().address.written().ok()?;
            let right = right.node().address.written().ok()?;
            Some((&left.offset, &right.offset, Some((&left.base, &right.base))))
        }
        crate::kernel::PointerEquality::Address([left, right]) => {
            let left = left.written().ok()?;
            let right = right.written().ok()?;
            Some((&left.offset, &right.offset, Some((&left.base, &right.base))))
        }
        crate::kernel::PointerEquality::Offset([left, right]) => Some((
            AddressOffset::try_from_ref(left).ok()?,
            AddressOffset::try_from_ref(right).ok()?,
            None,
        )),
    }
}

fn scalar_bounds(premises: &[&Proposition]) -> Option<BTreeMap<ScalarStorageKey, (i64, i64)>> {
    let mut bounds = BTreeMap::new();
    for premise in premises {
        let (format, relation, operands) = charged_signed_bound(premise)?;
        if format == MachineIntegerType::UInt32 {
            // An unsigned order bounds no signed word.
            continue;
        }
        if format != MachineIntegerType::Int32 {
            return None;
        }
        let (relation, [left, right]) = directed_machine_comparison(relation, operands, true);
        let strict = relation == Relation::Less;
        // These bounds are over signed words. A native-width or floating
        // operation cannot supply a signed-word interval merely by being
        // embedded in a syntactically signed comparison.
        if super::signed_arithmetic::SignedArithmeticAtom::from_operand(left.view()).is_none()
            || super::signed_arithmetic::SignedArithmeticAtom::from_operand(right.view()).is_none()
        {
            return None;
        }
        let left_constant = left.word32_constant().map(|bits| i64::from(bits as i32));
        let right_constant = right.word32_constant().map(|bits| i64::from(bits as i32));
        let key_payload = left.payload()?.max(right.payload()?);
        let comparisons = (usize::BITS - bounds.len().max(1).leading_zeros()) as usize;
        if crate::instrumentation::deadline_exceeded_with_work(
            key_payload.saturating_mul(comparisons).max(1),
        ) {
            return None;
        }
        match (left_constant, right_constant) {
            (None, Some(right)) => {
                let entry = bounds
                    .entry(left.view().written_scalar_key())
                    .or_insert((SIGNED_MIN, SIGNED_MAX));
                entry.1 = entry.1.min(right - i64::from(strict));
            }
            (Some(left), None) => {
                let entry = bounds
                    .entry(right.view().written_scalar_key())
                    .or_insert((SIGNED_MIN, SIGNED_MAX));
                entry.0 = entry.0.max(left + i64::from(strict));
            }
            (None, None) if strict => {
                let entry = bounds
                    .entry(left.view().written_scalar_key())
                    .or_insert((SIGNED_MIN, SIGNED_MAX));
                entry.1 = entry.1.min(SIGNED_MAX - 1);
            }
            _ => {}
        }
    }
    Some(bounds)
}

/// The two sides of an unsigned 64-bit order premise, lower side first,
/// and whether the order is strict.
fn unsigned64_order(proposition: &Proposition) -> Option<(View<'_>, View<'_>, bool)> {
    let (_, relation, operands) =
        written_order_premise(proposition, |format| format == MachineIntegerType::UInt64)?;
    let (relation, [left, right]) = directed_machine_comparison(relation, operands, true);
    Some((left, right, relation == Relation::Less))
}

/// The interval each cited unsigned 64-bit order premise gives its
/// non-constant side. A strict order between two symbolic values keeps the
/// lower one below the type's largest value.
fn unsigned64_bounds(premises: &[&Proposition]) -> Option<BTreeMap<ScalarStorageKey, (u64, u64)>> {
    let mut bounds = BTreeMap::new();
    for premise in premises {
        let (lower, upper, strict) = unsigned64_order(premise)?;
        let [lower, upper] = checked_bounds(MachineIntegerType::UInt64, [lower, upper])?;
        let strict = u64::from(strict);
        match (lower.uint64_constant(), upper.uint64_constant()) {
            (None, Some(limit)) => {
                let Some(limit) = limit.checked_sub(strict) else {
                    continue;
                };
                let entry = bounds
                    .entry(lower.view().written_scalar_key())
                    .or_insert((0, u64::MAX));
                entry.1 = entry.1.min(limit);
            }
            (Some(limit), None) => {
                let Some(limit) = limit.checked_add(strict) else {
                    continue;
                };
                let entry = bounds
                    .entry(upper.view().written_scalar_key())
                    .or_insert((0, u64::MAX));
                entry.0 = entry.0.max(limit);
            }
            (None, None) if strict == 1 => {
                let entry = bounds
                    .entry(lower.view().written_scalar_key())
                    .or_insert((0, u64::MAX));
                entry.1 = entry.1.min(u64::MAX - 1);
            }
            _ => {}
        }
    }
    Some(bounds)
}

/// A part of one scaled index, borrowed from the index an offset view owns.
enum OffsetPart<'a> {
    Scaled(crate::kernel::MachineOperandView<'a>, i64),
    /// An unsigned 64-bit index scaled by an element width.
    Scaled64(crate::kernel::MachineOperandView<'a>, i64),
}

/// Count `sign` once more for `atom`, charging the map insertion.
fn add_offset_atom(
    terms: &mut BTreeMap<AddressOffset, i128>,
    atom: AddressOffset,
    sign: i128,
) -> bool {
    if !charge_map_insert(&atom, terms.len()) {
        return false;
    }
    let entry = terms.entry(atom).or_default();
    let Some(next) = entry.checked_add(sign) else {
        return false;
    };
    *entry = next;
    true
}

/// An Integer rule's result as the rule derives it: a native comparison
/// result is the Integer comparison of its exact observations, in whichever
/// of its readings the rule's inputs name. The first reading that checks is
/// the node's.
fn integer_rule_holds(
    result: &Proposition,
    check: impl Fn(&Proposition) -> Result<(), ArithmeticRuleError>,
) -> Result<(), ArithmeticRuleError> {
    let negated;
    let native = match result {
        Proposition::Not(inner) => match inner.as_ref() {
            Proposition::ConditionIs(condition, value) => {
                negated = Proposition::condition_is(condition.clone(), !value);
                &negated
            }
            _ => result,
        },
        _ => result,
    };
    let readings =
        crate::kernel::machine_integer::comparison::integer_observations_of_native_comparison(
            native,
        );
    if readings.is_empty() {
        return check(result);
    }
    let mut first_error = None;
    for reading in &readings {
        match check(reading) {
            Ok(()) => return Ok(()),
            Err(error) => {
                first_error.get_or_insert(error);
            }
        }
    }
    Err(first_error.expect("a reading was checked"))
}

/// Fixed local rules over the goal and the caller's ordered explicit inputs.
/// Polynomial search and signed-domain planning deliberately do not live here.
fn matches_selected_guards(premises: &[Proposition], required: &[Proposition]) -> bool {
    use super::fact_reasoning::order_claim_equivalent;
    premises.len() == required.len()
        && required.iter().all(|goal| {
            premises.iter().any(|premise| {
                order_claim_equivalent(premise, goal)
                    || crate::kernel::machine_integer::comparison::integer_readings_with_promotions(
                        premise,
                    )
                    .iter()
                    .any(|reading| order_claim_equivalent(reading, goal))
            })
        })
}

fn int32_order(
    proposition: &Proposition,
) -> Option<crate::kernel::machine_integer::comparison::NativeComparisonView<'_>> {
    use crate::kernel::machine_integer::comparison::structural_comparison_field_view;
    let Proposition::ConditionIs(condition, truth) = proposition else {
        return None;
    };
    let view = structural_comparison_field_view(condition.producer_view(), *truth)?;
    (view.format == MachineIntegerType::Int32
        && matches!(view.relation, Relation::LessEqual | Relation::Less))
    .then_some(view)
}

fn int32_literal(operand: crate::kernel::MachineOperandView<'_>) -> Option<i32> {
    operand
        .literal()
        .and_then(|term| term.constant32())
        .map(|bits| bits as i32)
}

/// Walk the written signed additions and require each intermediate range to fit.
fn signed_addition_bounds(
    goal: &Proposition,
    interval: impl FnOnce(crate::kernel::MachineOperandView<'_>) -> Option<(i32, i32)>,
) -> Option<()> {
    let goal = int32_order(goal)?;
    let [left, right] = goal
        .operands
        .each_ref()
        .map(|operand| operand.operand_view());
    let (goal_lower, target, mut base) = match (int32_literal(left), int32_literal(right)) {
        (Some(value), None) => (true, value, right),
        (None, Some(value)) => (false, value, left),
        _ => return None,
    };
    let mut addends = Vec::new();
    while let Some((child, addend)) = base.int32_add_const_parts() {
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return None;
        }
        addends.push(addend as i32);
        base = child;
    }
    if addends.is_empty() {
        return None;
    }

    let (mut lower, mut upper) = interval(base)?;
    if lower > upper {
        return None;
    }
    for addend in addends.into_iter().rev() {
        lower = lower.checked_add(addend)?;
        upper = upper.checked_add(addend)?;
    }
    let (left, right) = if goal_lower {
        (target, lower)
    } else {
        (upper, target)
    };
    (left < right || (left == right && goal.relation == Relation::LessEqual)).then_some(())
}

pub(crate) fn known_signed_addition_bound(goal: &Proposition, facts: &PureFactContext) -> bool {
    signed_addition_bounds(goal, |base| {
        let (lo, hi) = facts.indexed_constant_interval_view(base, false)?;
        Some((lo.try_into().ok()?, hi.try_into().ok()?))
    })
    .is_some()
}

pub(crate) fn checks_signed_addition_bounds(goal: &Proposition, premises: &[Proposition]) -> bool {
    let [first, second] = premises else {
        return false;
    };
    signed_addition_bounds(goal, |base| {
        let mut lower = None;
        let mut upper = None;
        for premise in [first, second] {
            let premise = int32_order(premise)?;
            let [left, right] = premise
                .operands
                .each_ref()
                .map(|operand| operand.operand_view());
            let strict = i32::from(premise.relation == Relation::Less);
            match (int32_literal(left), int32_literal(right)) {
                (Some(value), None) if operand_identity::equal(base, right) => {
                    lower = value.checked_add(strict);
                }
                (None, Some(value)) if operand_identity::equal(base, left) => {
                    upper = value.checked_sub(strict);
                }
                _ => return None,
            }
        }
        Some((lower?, upper?))
    })
    .is_some()
}

pub(crate) fn checks_signed_product_guards(goal: &Proposition, premises: &[Proposition]) -> bool {
    matches!(premises.len(), 2 | 3)
        && signed_product_guard_candidates(goal)
            .any(|required| matches_selected_guards(premises, &required))
}

pub(super) fn normalizes_selected(goal: &Proposition, premises: &[Proposition]) -> bool {
    if !matches!(goal, Proposition::ConditionIs(..) | Proposition::Not(..)) {
        return false;
    }
    if let Proposition::ConditionIs(condition, _) = goal
        && condition.producer_view().float_predicate().is_some()
    {
        return matches!(premises, [finite] if float_reflexive(finite, goal));
    }
    let selected = |required: &[Proposition]| matches_selected_guards(premises, required);
    if signed_quotient_bridge_requirement(goal).is_some_and(|guard| selected(&[guard]))
        || (matches!(premises, [wide] if shifted_one_widened_count_bound(goal).as_ref() == Some(wide)))
        || (matches!(premises.len(), 1 | 2)
            && shifted_one_bounds(goal, premises.len() == 2)
                .is_some_and(|bounds| selected(&bounds)))
        || (matches!(premises.len(), 1 | 2)
            && shift_count_mask_requirements(goal).is_some_and(|required| selected(&required)))
        || checks_signed_product_guards(goal, premises)
    {
        return true;
    }
    if let [bound, count] = premises
        && signed_max_shift_count_bound(goal)
            .is_some_and(|needed| super::fact_reasoning::order_claim_equivalent(count, &needed))
        && same_signed_max_shift_bound(bound, goal)
    {
        return true;
    }
    if premises.is_empty() {
        return pointer_alignment(None, goal);
    }
    // Reject impossible arities before reading native operands. Convert each
    // explicit input once, shared by the fixed rule family, rather than once
    // per rejected checker (important for long native expression spines).
    if matches!(premises.len(), 1 | 2 | 4) {
        let indices = (0..premises.len()).collect::<Vec<_>>();
        let cited = premises
            .iter()
            .map(|premise| {
                crate::kernel::machine_integer::comparison::integer_readings_with_promotions(
                    premise,
                )
                .into_iter()
                .next()
                .unwrap_or_else(|| premise.clone())
            })
            .collect::<Vec<_>>();
        type Check =
            fn(usize, &[usize], &[Proposition], &Proposition) -> Result<(), ArithmeticRuleError>;
        let checks: [(usize, Check); 9] = [
            (4, super::integer_product_bounds::check),
            (4, super::integer_division_bounds::check),
            (2, super::integer_multiply_order::check),
            (2, super::integer_quotient_bound::check),
            (1, super::integer_bound_exclusion::check),
            (2, super::integer_relation_transport::check),
            (2, super::integer_quotient_shift::check),
            (2, super::integer_cast_identity::check),
            (2, super::integer_operation_identity::check),
        ];
        if integer_rule_holds(goal, |result| {
            checks
                .iter()
                .any(|(arity, check)| {
                    *arity == premises.len() && check(0, &indices, &cited, result).is_ok()
                })
                .then_some(())
                .ok_or(ArithmeticRuleError::NodeResultMismatch(0))
        })
        .is_ok()
        {
            return true;
        }
    }
    let inputs = premises.iter().collect::<Vec<_>>();
    if pointer_alignment(
        if premises.len() == 1 {
            premises.first()
        } else {
            None
        },
        goal,
    ) && premises.len() <= 1
    {
        return true;
    }
    if let Some((first, rest)) = inputs.split_first()
        && (pointer_translation(first, rest, goal)
            || pointer_word_equality(first, rest, goal)
            || pointer_word_from_alignment(&inputs, goal))
    {
        return true;
    }
    if let Proposition::ConditionIs(condition, truth) = goal
        && let Some((MachineIntegerType::Int64, CompareRelation::LessEqual, _)) =
            condition.producer_view().comparison()
    {
        let mut context = crate::kernel::PureFactContext::new();
        for premise in premises {
            if charged_signed_bound(premise).is_none() {
                return false;
            }
            context = context.assume_proposition(premise.clone());
        }
        return context.decide_widened_sum_bound(condition.producer_view()) == Some(*truth);
    }
    false
}

fn pointer_translation(
    relation: &Proposition,
    bound_propositions: &[&Proposition],
    goal: &Proposition,
) -> bool {
    if let Some(([left, right], true)) = (goal).written_pointer_equality() {
        let same_domain =
            |a: &Pointer, b: &Pointer| a.same_provenance_as(b) && a.same_metadata_as(b);
        let linked = match relation {
            condition_source_0 @ Proposition::ConditionIs(_, true)
                if let Some(([a, b], _)) = condition_source_0.written_pointer_equality() =>
            {
                (same_domain(&left, &a) && same_domain(&right, &b))
                    || (same_domain(&left, &b) && same_domain(&right, &a))
            }
            _ => same_domain(&left, &right),
        };
        if !linked {
            return false;
        }
    }
    let Some((goal_left, goal_right, goal_blocks)) = pointer_sides(goal) else {
        return false;
    };
    let Some((premise_left, premise_right, premise_blocks)) = pointer_sides(relation) else {
        return false;
    };
    if !charge_pointer_offset(goal_left)
        || !charge_pointer_offset(goal_right)
        || !charge_pointer_offset(premise_left)
        || !charge_pointer_offset(premise_right)
    {
        return false;
    }
    if let Some((goal_l, goal_r)) = goal_blocks
        && (!charge_address_base(goal_l) || !charge_address_base(goal_r))
    {
        return false;
    }
    if let Some((premise_l, premise_r)) = premise_blocks
        && (!charge_address_base(premise_l) || !charge_address_base(premise_r))
    {
        return false;
    }
    let (left, right) = match (goal_blocks, premise_blocks) {
        (None, None) => (goal_left, goal_right),
        (Some((goal_l, goal_r)), Some((premise_l, premise_r)))
            if address_base_equal(goal_l, premise_l) && address_base_equal(goal_r, premise_r) =>
        {
            (goal_left, goal_right)
        }
        (Some((goal_l, goal_r)), Some((premise_l, premise_r)))
            if address_base_equal(goal_l, premise_r) && address_base_equal(goal_r, premise_l) =>
        {
            (goal_right, goal_left)
        }
        _ => return false,
    };
    // The cited bounds are of two kinds: signed 32-bit ones, which keep a
    // 32-bit index sum defined, and unsigned 64-bit ones, which keep a
    // 64-bit index sum from wrapping.
    let (wide_bounds, signed_bounds): (Vec<&Proposition>, Vec<&Proposition>) = bound_propositions
        .iter()
        .copied()
        .partition(|premise| unsigned64_order(premise).is_some());
    let Some(bounds) = scalar_bounds(&signed_bounds) else {
        return false;
    };
    let Some(wide_bounds) = unsigned64_bounds(&wide_bounds) else {
        return false;
    };
    use crate::kernel::MachineOperandView as V;
    fn lookup<T: Copy>(bounds: &BTreeMap<ScalarStorageKey, T>, value: V<'_>) -> Option<T> {
        let key = match value {
            V::Old(word) => ScalarStorageKey::native(word),
            V::Shared(root) => root.scalar_storage_key(),
        };
        bounds.get(&key).copied()
    }
    let wide_range = |value: V<'_>| match value.uint64_constant() {
        Some(value) => (value, value),
        None => lookup(&wide_bounds, value).unwrap_or((0, u64::MAX)),
    };
    let wide_sum_is_exact = |x: V<'_>, y: V<'_>| {
        if !pointer_index_payload(x).is_some_and(charge_payload)
            || !pointer_index_payload(y).is_some_and(charge_payload)
        {
            return false;
        }
        u128::from(wide_range(x).1) + u128::from(wide_range(y).1) <= u128::from(u64::MAX)
    };
    let atom_range = |value: V<'_>| {
        if let Some(bits) = value.word32_constant() {
            let value = i64::from(bits as i32);
            return Some((value, value));
        }
        if value.variable().is_some() {
            return Some(lookup(&bounds, value).unwrap_or((SIGNED_MIN, SIGNED_MAX)));
        }
        let payload = pointer_index_payload(value)?;
        let comparisons = (usize::BITS - bounds.len().max(1).leading_zeros()) as usize;
        if crate::instrumentation::deadline_exceeded_with_work(
            payload.saturating_mul(comparisons).max(1),
        ) {
            return None;
        }
        lookup(&bounds, value)
    };
    let sum_is_defined = |x: V<'_>, y: V<'_>| {
        let (Some((xmin, xmax)), Some((ymin, ymax))) = (atom_range(x), atom_range(y)) else {
            return false;
        };
        xmin + ymin >= SIGNED_MIN && xmax + ymax <= SIGNED_MAX
    };
    let mut terms = BTreeMap::<AddressOffset, i128>::new();
    let mut constant = 0i128;
    for (offset, sign) in [
        (left, 1i128),
        (premise_left, -1),
        (right, -1),
        (premise_right, 1),
    ] {
        let mut pending = vec![offset];
        while let Some(offset) = pending.pop() {
            // A scaled index's parts are split by a nested walk over the
            // index the view owns, run where its first part would have been
            // popped, so parts are counted in the same order.
            let parts = match offset.view() {
                OffsetView::Constant(value) => {
                    let Some(next) = constant.checked_add(sign * i128::from(value)) else {
                        return false;
                    };
                    constant = next;
                    continue;
                }
                OffsetView::Add(left, right) => {
                    pending.push(left);
                    pending.push(right);
                    continue;
                }
                OffsetView::Int32Scaled { index, byte_width } => Some((index, byte_width, false)),
                OffsetView::Int64Scaled {
                    index,
                    byte_width,
                    unsigned: true,
                } => Some((index, byte_width, true)),
                OffsetView::Variable(_) | OffsetView::Int64Scaled { .. } => None,
            };
            let Some((index, byte_width, wide)) = parts else {
                if !add_offset_atom(&mut terms, offset.clone(), sign) {
                    return false;
                }
                continue;
            };
            let mut parts = vec![if wide {
                OffsetPart::Scaled64(index.operand_view(), byte_width)
            } else {
                OffsetPart::Scaled(index.operand_view(), byte_width)
            }];
            while let Some(part) = parts.pop() {
                let atom = match part {
                    OffsetPart::Scaled(value, width) => {
                        if let Some((crate::kernel::MachineIntegerType::Int32, bits)) =
                            value.written_literal_bits()
                        {
                            let value = i128::from(constant_u32(bits) as i32) * i128::from(width);
                            let Some(next) = constant.checked_add(sign * value) else {
                                return false;
                            };
                            constant = next;
                            continue;
                        }
                        if let Some((
                            MachineIntegerType::Int32,
                            MachineBinaryOp::Add,
                            [left, right],
                        )) = value.binary()
                            && sum_is_defined(left, right)
                        {
                            parts.push(OffsetPart::Scaled(left, width));
                            parts.push(OffsetPart::Scaled(right, width));
                            continue;
                        }
                        AddressOffset::int32_scaled(value.retain(MachineIntegerType::Int32), width)
                    }
                    OffsetPart::Scaled64(value, width) => {
                        if let Some(bits) = value.uint64_constant() {
                            let value = i128::from(bits) * i128::from(width);
                            let Some(next) = constant.checked_add(sign * value) else {
                                return false;
                            };
                            constant = next;
                            continue;
                        }
                        if let Some((
                            MachineIntegerType::UInt64,
                            MachineBinaryOp::Add,
                            [left, right],
                        )) = value.binary()
                            && wide_sum_is_exact(left, right)
                        {
                            parts.push(OffsetPart::Scaled64(left, width));
                            parts.push(OffsetPart::Scaled64(right, width));
                            continue;
                        }
                        AddressOffset::int64_scaled(
                            value.retain(MachineIntegerType::Int64),
                            width,
                            true,
                        )
                    }
                };
                if !add_offset_atom(&mut terms, atom, sign) {
                    return false;
                }
            }
        }
    }
    constant == 0 && terms.values().all(|coefficient| *coefficient == 0)
}

fn offset_difference(goal: &AddressOffset, premise: &AddressOffset) -> Option<i128> {
    if !charge_pointer_offset(goal) || !charge_pointer_offset(premise) {
        return None;
    }
    let mut terms = BTreeMap::<AddressOffset, i128>::new();
    let mut constant = 0i128;
    for (offset, sign) in [(goal, 1i128), (premise, -1)] {
        let mut pending = vec![offset];
        while let Some(offset) = pending.pop() {
            match offset.view() {
                OffsetView::Constant(value) => {
                    constant = constant.checked_add(sign * i128::from(value))?
                }
                OffsetView::Add(left, right) => {
                    pending.push(left);
                    pending.push(right);
                }
                _ => {
                    if !charge_map_insert(offset, terms.len()) {
                        return None;
                    }
                    let coefficient = terms.entry(offset.clone()).or_default();
                    *coefficient = coefficient.checked_add(sign)?;
                }
            }
        }
    }
    terms.retain(|_, coefficient| *coefficient != 0);
    terms.is_empty().then_some(constant)
}

/// Literal discovery over one explicit unsigned expression. The charged walk
/// precedes the legacy constant recognizers; no fact or memory state is read.
pub(crate) fn unsigned_word_constant_for_discovery(
    value: crate::kernel::MachineOperandView<'_>,
) -> Option<u64> {
    let word = Word(value);
    if !word_view::charge(word) {
        return None;
    }
    word_view::constants(&[word])
        .get(&word.key())
        .copied()
        .flatten()
}

/// A bounded discovery hint over two explicit pointers, with no fact context.
/// The caller still constructs its ordinary address identity and offset law.
pub(crate) fn constant_pointer_byte_difference(left: &Address, right: &Address) -> Option<i128> {
    if !charge_pointer(left)
        || !charge_pointer(right)
        || !address_base_equal(&left.base, &right.base)
    {
        return None;
    }
    offset_difference(&left.offset, &right.offset)
}

/// Goal-local alignment of null, heap, global and static addresses. This
/// reads only the named block's registration and the written byte offset;
/// symbolic offsets and facts about other pointers are deliberately excluded.
pub(crate) fn intrinsic_pointer_alignment(result: &Proposition) -> bool {
    pointer_alignment(None, result)
}

/// Select a formation premise by the written base, offset and alignment.
/// Replay validates the selected premise with the ordinary alignment rule.
pub(crate) fn known_pointer_alignment(result: &Proposition, facts: &PureFactContext) -> bool {
    let Proposition::ConditionIs(condition, expected) = result else {
        return false;
    };
    let Some((pointer, alignment)) = checked_pointer_alignment(condition) else {
        return false;
    };
    charge_pointer(pointer)
        && facts
            .pointer_alignment_certificate_decision(pointer, alignment)
            .is_some_and(|(truth, premise)| {
                truth == *expected && pointer_alignment(premise.as_ref(), result)
            })
}

fn pointer_alignment(premise: Option<&Proposition>, result: &Proposition) -> bool {
    let Proposition::ConditionIs(condition, expected) = result else {
        return false;
    };
    let Some((goal_pointer, goal_alignment)) = checked_pointer_alignment(condition) else {
        return false;
    };
    if !charge_pointer(goal_pointer) {
        return false;
    }
    let premise_alignment = premise.and_then(|proposition| {
        let Proposition::ConditionIs(condition, true) = proposition else {
            return None;
        };
        checked_pointer_alignment(condition)
    });
    if premise.is_some() && premise_alignment.is_none() {
        return false;
    }
    if !goal_alignment.is_power_of_two() {
        return false;
    }
    let aligned = if let Some((base, alignment)) = premise_alignment {
        if !charge_pointer(base) {
            return false;
        }
        if !address_base_equal(&base.base, &goal_pointer.base) || alignment % goal_alignment != 0 {
            return false;
        }
        let mut candidates = vec![goal_pointer.offset.clone()];
        if let Some(reduced) = drop_aligned_scaled_addends(&goal_pointer.offset, goal_alignment) {
            candidates.push(reduced);
        }
        let Some(aligned) = candidates.into_iter().find_map(|candidate| {
            offset_difference(&candidate, &base.offset)
                .map(|delta| delta.rem_euclid(goal_alignment as i128) == 0)
        }) else {
            return false;
        };
        aligned
    } else {
        let intrinsic_alignment = if address_equal(goal_pointer, &Address::null()) {
            // The null address is zero, so every valid power-of-two alignment
            // divides it; use the largest possible bound as an intrinsic
            // alignment sentinel.
            Some(u64::MAX)
        } else {
            match &goal_pointer.base {
                AddressBase::Heap(_) => Some(crate::kernel::primitives::HEAP_ALLOCATION_ALIGNMENT),
                block => {
                    let Some(payload) = address_base_payload(block) else {
                        return false;
                    };
                    crate::kernel::primitives::registered_block_alignment_charged(block, payload)
                }
            }
        };
        let Some(intrinsic) = intrinsic_alignment else {
            return false;
        };
        if goal_alignment > intrinsic {
            return false;
        }
        let Some(delta) = offset_difference(&goal_pointer.offset, &AddressOffset::constant(0))
        else {
            return false;
        };
        delta.rem_euclid(goal_alignment as i128) == 0
    };
    *expected == aligned
}

/// Remove symbolic scaled addends whose byte scale is divisible by the target
/// alignment.  Such an addend cannot change the pointer's residue.  The
/// traversal is iterative because this helper runs on source-shaped pointer
/// offsets and must not inherit their nesting depth.
fn drop_aligned_scaled_addends(offset: &AddressOffset, alignment: u64) -> Option<AddressOffset> {
    if !charge_pointer_offset(offset) {
        return None;
    }
    let alignment = i64::try_from(alignment).ok()?;
    let mut pending = vec![offset];
    let mut parts = Vec::new();
    while let Some(offset) = pending.pop() {
        match offset.view() {
            OffsetView::Add(left, right) => {
                pending.push(right);
                pending.push(left);
            }
            _ => parts.push(offset.clone()),
        }
    }
    fn constant_factor(term: crate::kernel::MachineOperandView<'_>) -> Option<i64> {
        let (MachineIntegerType::Int32, MachineBinaryOp::Multiply, [left, right]) =
            term.binary()?
        else {
            return None;
        };
        left.word32_constant()
            .or_else(|| right.word32_constant())
            .map(|value| i64::from(value as i32))
    }
    let divisible = |part: &AddressOffset| match part.view() {
        OffsetView::Int32Scaled {
            index: value,
            byte_width,
        }
        | OffsetView::Int64Scaled {
            index: value,
            byte_width,
            ..
        } => {
            let scale = constant_factor(value.operand_view())
                .and_then(|factor| factor.checked_mul(byte_width))
                .unwrap_or(byte_width);
            scale != 0 && scale % alignment == 0
        }
        _ => false,
    };
    if !parts.iter().any(divisible) {
        return None;
    }
    Some(
        parts
            .into_iter()
            .filter(|part| !divisible(part))
            .reduce(AddressOffset::add)
            .unwrap_or(AddressOffset::constant(0)),
    )
}

#[derive(Clone, Debug)]
enum TaggedTag<'a> {
    Constant(u64),
    Source(Word<'a>),
    Add(Arc<TaggedTag<'a>>, Word<'a>),
    Subtract(Arc<TaggedTag<'a>>, Word<'a>),
    BitwiseAnd(Arc<TaggedTag<'a>>, u64),
    BitwiseOr(Arc<TaggedTag<'a>>, u64),
}

#[derive(Clone, Debug)]
struct TaggedAddress<'a> {
    /// Pointer payloads can be large symbolic offset trees.  The iterative
    /// evaluator keeps one of these forms at every visited term, so sharing
    /// the payload is essential: cloning an `Address` here would turn a tag
    /// chain over a deep pointer into a payload-depth by tag-depth operation.
    pointer: Arc<Address>,
    tag: Arc<TaggedTag<'a>>,
    /// The tag's constant value, when it is known.  Keeping this alongside
    /// the term is important: a symbolic tag chain must not be recursively
    /// re-evaluated every time another address operation extends it.
    tag_constant: Option<u64>,
}

/// Compare compact tag expressions without materializing their nested
/// bitvector syntax.  Shared tag prefixes are discharged by pointer identity;
/// distinct source leaves use the bounded iterative term comparator.
fn tagged_tag_equal<'a>(left: &Arc<TaggedTag<'a>>, right: &Arc<TaggedTag<'a>>) -> bool {
    let mut pending = vec![(Arc::clone(left), Arc::clone(right))];
    while let Some((left, right)) = pending.pop() {
        if Arc::ptr_eq(&left, &right) {
            continue;
        }
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return false;
        }
        match (&*left, &*right) {
            (TaggedTag::Constant(left), TaggedTag::Constant(right)) => {
                if left != right {
                    return false;
                }
            }
            (TaggedTag::Source(left), TaggedTag::Source(right)) => {
                if !word_view::equal(*left, *right) {
                    return false;
                }
            }
            (TaggedTag::Add(left_tag, left_term), TaggedTag::Add(right_tag, right_term))
            | (
                TaggedTag::Subtract(left_tag, left_term),
                TaggedTag::Subtract(right_tag, right_term),
            ) => {
                if !word_view::equal(*left_term, *right_term) {
                    return false;
                }
                pending.push((Arc::clone(left_tag), Arc::clone(right_tag)));
            }
            (
                TaggedTag::BitwiseAnd(left_tag, left_mask),
                TaggedTag::BitwiseAnd(right_tag, right_mask),
            )
            | (
                TaggedTag::BitwiseOr(left_tag, left_mask),
                TaggedTag::BitwiseOr(right_tag, right_mask),
            ) => {
                if left_mask != right_mask {
                    return false;
                }
                pending.push((Arc::clone(left_tag), Arc::clone(right_tag)));
            }
            _ => return false,
        }
    }
    true
}

fn pointer_identity_hash(pointer: &Address) -> Option<u64> {
    let payload = pointer_payload(pointer)?;
    if crate::instrumentation::deadline_exceeded_with_work(payload.max(1)) {
        return None;
    }
    let mut hasher = DefaultHasher::new();
    pointer.base.hash(&mut hasher);
    let mut pending = vec![&pointer.offset];
    while let Some(offset) = pending.pop() {
        match offset.view() {
            OffsetView::Constant(value) => {
                0u8.hash(&mut hasher);
                value.hash(&mut hasher);
            }
            OffsetView::Variable(value) => {
                1u8.hash(&mut hasher);
                value.hash(&mut hasher);
            }
            OffsetView::Add(left, right) => {
                2u8.hash(&mut hasher);
                pending.push(right);
                pending.push(left);
            }
            OffsetView::Int32Scaled {
                index: value,
                byte_width,
            } => {
                3u8.hash(&mut hasher);
                byte_width.hash(&mut hasher);
                word_view::hash_index(Word(value.operand_view()))?.hash(&mut hasher);
            }
            OffsetView::Int64Scaled { .. } => return None,
        }
    }
    Some(hasher.finish())
}

/// An indexed view of the alignment evidence for one certificate node.  The
/// hash is only an index: a collision still goes through the bounded,
/// iterative pointer comparison before evidence is accepted.
struct AlignmentIndex<'a> {
    by_hash: HashMap<u64, Vec<AlignmentEntry<'a>>>,
}

struct AlignmentEntry<'a> {
    pointer: &'a Address,
    max_alignment: u64,
}

impl<'a> AlignmentIndex<'a> {
    fn new(alignments: &'a [(&'a Address, u64)]) -> Option<Self> {
        let mut by_hash: HashMap<u64, Vec<AlignmentEntry<'a>>> = HashMap::new();
        for (pointer, alignment) in alignments {
            if crate::instrumentation::deadline_exceeded_with_work(1) {
                return None;
            }
            let candidates = by_hash.entry(pointer_identity_hash(pointer)?).or_default();
            let mut matched = false;
            for candidate in candidates.iter_mut() {
                if crate::instrumentation::deadline_exceeded_with_work(1) {
                    return None;
                }
                if address_equal(pointer, candidate.pointer) {
                    candidate.max_alignment = candidate.max_alignment.max(*alignment);
                    matched = true;
                    break;
                }
            }
            if !matched {
                candidates.push(AlignmentEntry {
                    pointer,
                    max_alignment: *alignment,
                });
            }
        }
        Some(Self { by_hash })
    }

    fn supports(&self, pointer: &Address, required: u64) -> bool {
        let Some(hash) = pointer_identity_hash(pointer) else {
            return false;
        };
        self.by_hash.get(&hash).is_some_and(|candidates| {
            candidates.iter().any(|candidate| {
                if crate::instrumentation::deadline_exceeded_with_work(1) {
                    return false;
                }
                candidate.max_alignment >= required && address_equal(pointer, candidate.pointer)
            })
        })
    }
}

fn constant_value(term: Word<'_>, constants: &HashMap<WordKey, Option<u64>>) -> Option<u64> {
    constants.get(&term.key()).copied().flatten()
}

fn add_tag<'a>(
    form: TaggedAddress<'a>,
    right: Word<'a>,
    right_constant: Option<u64>,
) -> TaggedAddress<'a> {
    if form.tag_constant == Some(0) {
        TaggedAddress {
            pointer: form.pointer,
            tag: right_constant.map_or_else(
                || masked_source_tag(right),
                |value| Arc::new(TaggedTag::Constant(value)),
            ),
            tag_constant: right_constant,
        }
    } else if right_constant == Some(0) {
        form
    } else {
        TaggedAddress {
            pointer: form.pointer,
            tag: form.tag_constant.zip(right_constant).map_or_else(
                || Arc::new(TaggedTag::Add(form.tag, right)),
                |(left, right)| Arc::new(TaggedTag::Constant(left.wrapping_add(right))),
            ),
            tag_constant: form
                .tag_constant
                .zip(right_constant)
                .map(|(left, right)| left.wrapping_add(right)),
        }
    }
}

fn masked_source_tag<'a>(term: Word<'a>) -> Arc<TaggedTag<'a>> {
    if let Some((source, mask)) = masked_source(term) {
        Arc::new(TaggedTag::BitwiseAnd(
            Arc::new(TaggedTag::Source(source)),
            mask,
        ))
    } else {
        Arc::new(TaggedTag::Source(term))
    }
}

fn masked_source(term: Word<'_>) -> Option<(Word<'_>, u64)> {
    let WordNode::Binary {
        format: MachineIntegerType::UInt64,
        op: MachineBinaryOp::BitwiseAnd,
        left,
        right,
    } = term.node()
    else {
        return None;
    };
    match (left.uint64_as_const(), right.uint64_as_const()) {
        (None, Some(mask)) => Some((left, mask)),
        (Some(mask), None) => Some((right, mask)),
        _ => None,
    }
}
fn pointer_or_masked_tag<'a>(
    left: Word<'a>,
    right: Word<'a>,
) -> Option<(&'a Address, Word<'a>, u64)> {
    let (pointer, tag) = match (left.node(), right.node()) {
        (WordNode::IntegerAddress(pointer), _) => (pointer, right),
        (_, WordNode::IntegerAddress(pointer)) => (pointer, left),
        _ => return None,
    };
    let (_, mask) = masked_source(tag)?;
    let alignment = mask.checked_add(1).filter(|v| v.is_power_of_two())?;
    Some((pointer, tag, alignment))
}

fn tagged_form<'a>(
    term: Word<'a>,
    relation: (Word<'a>, Word<'a>),
    alignments: &AlignmentIndex<'_>,
) -> Option<TaggedAddress<'a>> {
    tagged_form_inner(term, Some(relation), alignments)
}

fn tagged_form_from_alignment<'a>(
    term: Word<'a>,
    alignments: &AlignmentIndex<'_>,
) -> Option<TaggedAddress<'a>> {
    tagged_form_inner(term, None, alignments)
}

fn tagged_form_inner<'a>(
    term: Word<'a>,
    relation: Option<(Word<'a>, Word<'a>)>,
    alignments: &AlignmentIndex<'_>,
) -> Option<TaggedAddress<'a>> {
    let identities = if let Some((left, right)) = relation {
        word_view::hashes(&[term, left, right])?
    } else {
        word_view::hashes(&[term])?
    };
    let constants = if let Some((left, right)) = relation {
        word_view::constants(&[term, left, right])
    } else {
        word_view::constants(&[term])
    };
    if constants.is_empty() {
        return None;
    }
    let relation_keys = relation.map(|(left, right)| {
        (
            identities.get(&left.key()).copied(),
            identities.get(&right.key()).copied(),
        )
    });
    enum Task<'a> {
        Visit(Word<'a>),
        FinishAdd {
            term: Word<'a>,
            left: Word<'a>,
            right: Word<'a>,
        },
        FinishAddRight {
            term: Word<'a>,
            left: Word<'a>,
        },
        FinishSubtract {
            term: Word<'a>,
            right: Word<'a>,
        },
        FinishAnd {
            term: Word<'a>,
            mask: u64,
            alignment: u64,
        },
        FinishOr {
            term: Word<'a>,
            constant: u64,
            alignment: u64,
        },
        FinishPointerOr {
            term: Word<'a>,
            pointer: &'a Address,
            tag: Word<'a>,
            alignment: u64,
        },
        FinishRelation {
            term: Word<'a>,
        },
    }

    fn store<'a>(
        identity: WordKey,
        result: Option<TaggedAddress<'a>>,
        active: &mut HashSet<WordKey>,
        results: &mut HashMap<WordKey, Option<TaggedAddress<'a>>>,
        values: &mut Vec<Option<TaggedAddress<'a>>>,
    ) {
        active.remove(&identity);
        values.push(result.clone());
        results.insert(identity, result);
    }

    let mut tasks = vec![Task::Visit(term)];
    let mut values = Vec::new();
    let mut active = HashSet::new();
    let mut results: HashMap<WordKey, Option<TaggedAddress<'a>>> = HashMap::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Visit(current) => {
                let identity = current.key();
                if let Some(result) = results.get(&identity) {
                    values.push(result.clone());
                    continue;
                }
                if active.contains(&identity) {
                    values.push(None);
                    continue;
                }
                active.insert(identity);
                match current.node() {
                    WordNode::IntegerAddress(pointer) => store(
                        identity,
                        Some(TaggedAddress {
                            pointer: Arc::new(pointer.clone()),
                            tag: Arc::new(TaggedTag::Constant(0)),
                            tag_constant: Some(0),
                        }),
                        &mut active,
                        &mut results,
                        &mut values,
                    ),
                    WordNode::Binary {
                        format: MachineIntegerType::UInt64,
                        op: MachineBinaryOp::Add,
                        left,
                        right,
                    } => {
                        tasks.push(Task::FinishAdd {
                            term: current,
                            left,
                            right,
                        });
                        tasks.push(Task::Visit(left));
                    }
                    WordNode::Binary {
                        format: MachineIntegerType::UInt64,
                        op: MachineBinaryOp::Subtract,
                        left,
                        right,
                    } => {
                        tasks.push(Task::FinishSubtract {
                            term: current,
                            right,
                        });
                        tasks.push(Task::Visit(left));
                    }
                    WordNode::Binary {
                        format: MachineIntegerType::UInt64,
                        op: MachineBinaryOp::BitwiseAnd,
                        left,
                        right,
                    } => {
                        let (inner, mask) = match (
                            constant_value(left, &constants),
                            constant_value(right, &constants),
                        ) {
                            (None, Some(mask)) => (left, mask),
                            (Some(mask), None) => (right, mask),
                            _ => {
                                store(identity, None, &mut active, &mut results, &mut values);
                                continue;
                            }
                        };
                        let Some(alignment) =
                            (!mask).checked_add(1).filter(|v| v.is_power_of_two())
                        else {
                            store(identity, None, &mut active, &mut results, &mut values);
                            continue;
                        };
                        tasks.push(Task::FinishAnd {
                            term: current,
                            mask,
                            alignment,
                        });
                        tasks.push(Task::Visit(inner));
                    }
                    WordNode::Binary {
                        format: MachineIntegerType::UInt64,
                        op: MachineBinaryOp::BitwiseOr,
                        left,
                        right,
                    } => {
                        if let Some((pointer, tag, alignment)) = pointer_or_masked_tag(left, right)
                        {
                            tasks.push(Task::FinishPointerOr {
                                term: current,
                                pointer,
                                tag,
                                alignment,
                            });
                            continue;
                        }
                        let (inner, constant) = match (
                            constant_value(left, &constants),
                            constant_value(right, &constants),
                        ) {
                            (None, Some(constant)) => (left, constant),
                            (Some(constant), None) => (right, constant),
                            _ => {
                                store(identity, None, &mut active, &mut results, &mut values);
                                continue;
                            }
                        };
                        let Some(alignment) = constant
                            .checked_add(1)
                            .and_then(|value| value.checked_next_power_of_two())
                        else {
                            store(identity, None, &mut active, &mut results, &mut values);
                            continue;
                        };
                        tasks.push(Task::FinishOr {
                            term: current,
                            constant,
                            alignment,
                        });
                        tasks.push(Task::Visit(inner));
                    }
                    _ if relation_keys
                        .is_some_and(|(left, _)| left == identities.get(&identity).copied())
                        && relation.is_some_and(|(left, _)| word_view::equal(current, left)) =>
                    {
                        let (_, right) = relation.expect("relation key is present");
                        tasks.push(Task::FinishRelation { term: current });
                        tasks.push(Task::Visit(right));
                    }
                    _ if relation_keys
                        .is_some_and(|(_, right)| right == identities.get(&identity).copied())
                        && relation.is_some_and(|(_, right)| word_view::equal(current, right)) =>
                    {
                        let (left, _) = relation.expect("relation key is present");
                        tasks.push(Task::FinishRelation { term: current });
                        tasks.push(Task::Visit(left));
                    }
                    _ => store(identity, None, &mut active, &mut results, &mut values),
                }
            }
            Task::FinishAdd { term, left, right } => {
                let left_form = values.pop().flatten();
                if let Some(form) = left_form {
                    store(
                        term.key(),
                        Some(add_tag(form, right, constant_value(right, &constants))),
                        &mut active,
                        &mut results,
                        &mut values,
                    );
                } else {
                    tasks.push(Task::FinishAddRight { term, left });
                    tasks.push(Task::Visit(right));
                }
            }
            Task::FinishAddRight { term, left } => {
                let right_form = values.pop().flatten();
                store(
                    term.key(),
                    right_form.map(|form| add_tag(form, left, constant_value(left, &constants))),
                    &mut active,
                    &mut results,
                    &mut values,
                );
            }
            Task::FinishSubtract { term, right } => {
                let left_form = values.pop().flatten();
                store(
                    term.key(),
                    left_form.map(|form| {
                        let right_constant = constant_value(right, &constants);
                        let tag = form.tag_constant.zip(right_constant).map_or_else(
                            || Arc::new(TaggedTag::Subtract(form.tag, right)),
                            |(left, right)| Arc::new(TaggedTag::Constant(left.wrapping_sub(right))),
                        );
                        TaggedAddress {
                            pointer: form.pointer,
                            tag,
                            tag_constant: form
                                .tag_constant
                                .zip(right_constant)
                                .map(|(left, right)| left.wrapping_sub(right)),
                        }
                    }),
                    &mut active,
                    &mut results,
                    &mut values,
                );
            }
            Task::FinishAnd {
                term,
                mask,
                alignment,
            } => {
                let form = values.pop().flatten();
                store(
                    term.key(),
                    form.and_then(|form| {
                        // A symbolic tag may itself be an explicitly masked
                        // source term.  Disjoint masks establish a zero tag
                        // locally; this is the bounded normal-form rule used
                        // for the rbtree parent-word shape, not a context
                        // search or alternate derivation.
                        let tag = if let Some(value) = form.tag_constant {
                            Arc::new(TaggedTag::Constant(value & mask))
                        } else if let TaggedTag::BitwiseAnd(_, source_mask) = form.tag.as_ref()
                            && source_mask & mask == 0
                        {
                            Arc::new(TaggedTag::Constant(0))
                        } else if let TaggedTag::Source(source) = form.tag.as_ref()
                            && let WordNode::Binary {
                                format: MachineIntegerType::UInt64,
                                op: MachineBinaryOp::BitwiseAnd,
                                left,
                                right,
                            } = source.node()
                            && let Some(source_mask) = constant_value(left, &constants)
                                .or_else(|| constant_value(right, &constants))
                        {
                            if source_mask & mask == 0 {
                                Arc::new(TaggedTag::Constant(0))
                            } else {
                                Arc::new(TaggedTag::BitwiseAnd(form.tag, mask))
                            }
                        } else {
                            Arc::new(TaggedTag::BitwiseAnd(form.tag, mask))
                        };
                        let tag_constant = match tag.as_ref() {
                            TaggedTag::Constant(value) => Some(*value),
                            _ => None,
                        };
                        alignments
                            .supports(form.pointer.as_ref(), alignment)
                            .then_some(TaggedAddress {
                                pointer: form.pointer,
                                tag,
                                tag_constant,
                            })
                    }),
                    &mut active,
                    &mut results,
                    &mut values,
                );
            }
            Task::FinishOr {
                term,
                constant,
                alignment,
            } => {
                let form = values.pop().flatten();
                store(
                    term.key(),
                    form.and_then(|form| {
                        let tag = form.tag_constant.map_or_else(
                            || Arc::new(TaggedTag::BitwiseOr(form.tag, constant)),
                            |value| Arc::new(TaggedTag::Constant(value | constant)),
                        );
                        (constant == 0 || alignments.supports(form.pointer.as_ref(), alignment))
                            .then_some(TaggedAddress {
                                pointer: form.pointer,
                                tag,
                                tag_constant: form.tag_constant.map(|tag| tag | constant),
                            })
                    }),
                    &mut active,
                    &mut results,
                    &mut values,
                );
            }
            Task::FinishPointerOr {
                term,
                pointer,
                tag,
                alignment,
            } => {
                store(
                    term.key(),
                    alignments
                        .supports(pointer, alignment)
                        .then(|| TaggedAddress {
                            pointer: Arc::new(pointer.clone()),
                            tag: masked_source_tag(tag),
                            tag_constant: None,
                        }),
                    &mut active,
                    &mut results,
                    &mut values,
                );
            }
            Task::FinishRelation { term } => {
                let result = values.pop().flatten();
                store(term.key(), result, &mut active, &mut results, &mut values);
            }
        }
    }
    values.pop().flatten()
}

/// Reading low tag bits only needs the base aligned to the mask's modulus.
/// The existing bounded word walker supplies the tag; no ambient reasoning or
/// memory history is consulted. Addition is modular, so higher tag bits do not
/// affect this projection.
fn pointer_tag_read_equal<'a>(
    left: Word<'a>,
    right: Word<'a>,
    relation: Option<(Word<'a>, Word<'a>)>,
    alignments: &AlignmentIndex<'_>,
) -> bool {
    let project = |term: Word<'a>| {
        let (word, mask) = masked_source(term)?;
        let alignment = mask
            .checked_add(1)
            .filter(|value| *value > 1 && value.is_power_of_two())?;
        let form = tagged_form_inner(word, relation, alignments)?;
        if !alignments.supports(form.pointer.as_ref(), alignment) {
            return None;
        }
        let tag = match form.tag.as_ref() {
            TaggedTag::Constant(value) => Arc::new(TaggedTag::Constant(value & mask)),
            TaggedTag::BitwiseAnd(inner, inner_mask) => {
                let mask = inner_mask & mask;
                if mask == 0 {
                    Arc::new(TaggedTag::Constant(0))
                } else {
                    Arc::new(TaggedTag::BitwiseAnd(Arc::clone(inner), mask))
                }
            }
            _ => Arc::new(TaggedTag::BitwiseAnd(form.tag, mask)),
        };
        Some(tag)
    };
    let source = |term: Word<'a>| {
        term.uint64_as_const().map_or_else(
            || masked_source_tag(term),
            |value| Arc::new(TaggedTag::Constant(value)),
        )
    };
    project(left).is_some_and(|tag| tagged_tag_equal(&tag, &source(right)))
        || project(right).is_some_and(|tag| tagged_tag_equal(&source(left), &tag))
}

fn word_comparison(
    proposition: &Proposition,
) -> Option<(
    crate::kernel::machine_integer::comparison::StructuralComparisonView<'_>,
    bool,
)> {
    let Proposition::ConditionIs(condition, truth) = proposition else {
        return None;
    };
    let view = crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(
        condition.producer_view(),
    )?;
    if !matches!(
        view.format,
        MachineIntegerType::Int64 | MachineIntegerType::UInt64
    ) || view.relation != CompareRelation::Equal
    {
        return None;
    }
    let expected = *truth != view.negated;
    Some((view, expected))
}

fn pointer_word_equality(
    relation: &Proposition,
    alignment_premises: &[&Proposition],
    result: &Proposition,
) -> bool {
    let Some((relation_view, true)) = word_comparison(relation) else {
        return false;
    };
    let [left, right] = relation_view
        .operands
        .each_ref()
        .map(|operand| Word(operand.operand_view()));
    let Some((goal_view, expected)) = word_comparison(result) else {
        return false;
    };
    let [goal_left, goal_right] = goal_view
        .operands
        .each_ref()
        .map(|operand| Word(operand.operand_view()));
    if ![left, right, goal_left, goal_right]
        .into_iter()
        .all(word_view::charge)
    {
        return false;
    }
    let mut alignments = Vec::new();
    for premise in alignment_premises {
        let Proposition::ConditionIs(condition, true) = premise else {
            return false;
        };
        let Some((pointer, alignment)) = checked_pointer_alignment(condition) else {
            return false;
        };
        if !charge_pointer(pointer) {
            return false;
        }
        alignments.push((pointer, alignment));
    }
    let Some(alignment_index) = AlignmentIndex::new(&alignments) else {
        return false;
    };
    if tagged_form(left, (left, right), &alignment_index).is_none()
        || tagged_form(right, (left, right), &alignment_index).is_none()
    {
        return false;
    }
    if expected
        && pointer_tag_read_equal(goal_left, goal_right, Some((left, right)), &alignment_index)
    {
        return true;
    }
    let goal_left_form = tagged_form(goal_left, (left, right), &alignment_index);
    let goal_right_form = tagged_form(goal_right, (left, right), &alignment_index);
    let equal = match (goal_left_form, goal_right_form) {
        (Some(goal_left), Some(goal_right)) => {
            address_equal(goal_left.pointer.as_ref(), goal_right.pointer.as_ref())
                && tagged_tag_equal(&goal_left.tag, &goal_right.tag)
        }
        _ => false,
    };
    let structural = if expected {
        equal
    } else {
        match (
            tagged_form(goal_left, (left, right), &alignment_index),
            tagged_form(goal_right, (left, right), &alignment_index),
        ) {
            (Some(goal_left), Some(goal_right))
                if address_equal(goal_left.pointer.as_ref(), goal_right.pointer.as_ref()) =>
            {
                matches!(
                    (goal_left.tag_constant, goal_right.tag_constant),
                    (Some(left), Some(right)) if left != right
                )
            }
            _ => false,
        }
    };
    if structural {
        return true;
    }
    false
}

fn pointer_word_from_alignment(alignment_premises: &[&Proposition], result: &Proposition) -> bool {
    let Some((view, expected)) = word_comparison(result) else {
        return false;
    };
    let [left, right] = view
        .operands
        .each_ref()
        .map(|operand| Word(operand.operand_view()));
    if !word_view::charge(left) || !word_view::charge(right) {
        return false;
    }
    for premise in alignment_premises {
        let Proposition::ConditionIs(condition, true) = premise else {
            return false;
        };
        if checked_pointer_alignment(condition).is_none() {
            return false;
        }
    }
    let alignments = alignment_premises
        .iter()
        .map(|premise| {
            let Proposition::ConditionIs(condition, true) = premise else {
                unreachable!("alignment premises were checked above");
            };
            checked_pointer_alignment(condition).expect("alignment premises were checked above")
        })
        .collect::<Vec<_>>();
    let alignment_index = AlignmentIndex::new(&alignments);
    let Some(alignment_index) = alignment_index else {
        return false;
    };
    if expected && pointer_tag_read_equal(left, right, None, &alignment_index) {
        return true;
    }
    let left_form = tagged_form_from_alignment(left, &alignment_index);
    let right_form = tagged_form_from_alignment(right, &alignment_index);
    let Some(left_form) = left_form else {
        return false;
    };
    let Some(right_form) = right_form else {
        return false;
    };
    let equal = address_equal(left_form.pointer.as_ref(), right_form.pointer.as_ref())
        && tagged_tag_equal(&left_form.tag, &right_form.tag);
    if expected {
        equal
    } else {
        address_equal(left_form.pointer.as_ref(), right_form.pointer.as_ref())
            && matches!(
                (left_form.tag_constant, right_form.tag_constant),
                (Some(left), Some(right)) if left != right
            )
    }
}

/// Match the low-bit mask used by the signed shift domain.
fn shift_count_mask(
    width: MachineIntegerType,
    masked: crate::kernel::MachineOperandView<'_>,
) -> Option<crate::kernel::MachineOperandView<'_>> {
    let (format, MachineBinaryOp::BitwiseAnd, [left, right]) = masked.binary()? else {
        return None;
    };
    if format != width {
        return None;
    }
    let mask = u64::from(width.format().bits() - 1);
    [(left, right), (right, left)]
        .into_iter()
        .find_map(|(count, literal)| {
            (literal.written_literal()?.constant_at(width)?.to_integer() == mask.into())
                .then_some(count)
        })
}

/// In-range counts already fit the low-bit mask. The checker takes the
/// upper bound. A signed count also needs an explicit nonnegative bound.
pub(crate) fn shift_count_mask_requirements(goal: &Proposition) -> Option<Vec<Proposition>> {
    use crate::kernel::MachineOperandView as View;
    use crate::kernel::machine_integer::comparison::{
        condition_for_operand_views, structural_boolean_comparison_view,
    };
    let Proposition::ConditionIs(condition, true) = goal else {
        return None;
    };
    let comparison = structural_boolean_comparison_view(condition.operand_view())?;
    if !matches!(comparison.format.format().bits(), 32 | 64) {
        return None;
    }
    if comparison.relation != CompareRelation::Equal || comparison.negated {
        return None;
    }
    let [left, right] = comparison
        .operands
        .each_ref()
        .map(|operand| operand.operand_view());
    for (masked, plain) in [(left, right), (right, left)] {
        let Some((width, _, _)) = masked.binary() else {
            continue;
        };
        if width.format().bits() != comparison.format.format().bits() {
            continue;
        }
        let Some(count) = shift_count_mask(width, masked) else {
            continue;
        };
        if count.try_retain(width)? != plain.try_retain(width)? {
            continue;
        }
        let bound = |relation, endpoint: u32| {
            let literal =
                crate::kernel::machine_integer::range::constant_word(width, &endpoint.into())?;
            Some(Proposition::condition_is(
                condition_for_operand_views(width, relation, [count, View::Old(&literal)]),
                true,
            ))
        };
        let upper = bound(CompareRelation::LessThan, width.format().bits())?;
        return Some(if width.format().is_signed() {
            vec![bound(CompareRelation::GreaterEqual, 0)?, upper]
        } else {
            vec![upper]
        });
    }
    None
}

/// The equality that lets a proof rewrite a signed left-shift bound to
/// the original count. This is a view of the goal, with no fact queries.
pub(crate) fn signed_shift_bound_mask_identity(goal: &Proposition) -> Option<Proposition> {
    use crate::kernel::machine_integer::comparison::structural_boolean_comparison_view;
    if let Some((left, right)) = integer_less_equal_sides(goal)
        && let IntegerTerm::Machine(rhs) = right.as_ref()
        && let unsigned @ (MachineIntegerType::UInt32 | MachineIntegerType::UInt64) = rhs.ty()
        && match left.as_ref() {
            IntegerTerm::Machine(lhs) => {
                matches!(
                    lhs.ty(),
                    MachineIntegerType::Int32 | MachineIntegerType::Int64
                ) && lhs.ty().format().bits() == unsigned.format().bits()
            }
            IntegerTerm::Constant(_) => true,
            _ => false,
        }
    {
        return signed_shift_bound_mask_identity_view(unsigned, rhs.operand_view());
    }

    let Proposition::ConditionIs(condition, true) = goal else {
        return None;
    };
    let comparison = structural_boolean_comparison_view(condition.operand_view())?;
    let width @ (MachineIntegerType::Int32 | MachineIntegerType::Int64) = comparison.format else {
        return None;
    };
    let bound = match (comparison.relation, comparison.negated) {
        (CompareRelation::LessEqual, false) => &comparison.operands[1],
        (CompareRelation::GreaterEqual, false) => &comparison.operands[0],
        _ => return None,
    };
    signed_shift_bound_mask_identity_view(width, bound.operand_view())
}

fn signed_shift_bound_mask_identity_view(
    width: MachineIntegerType,
    bound: crate::kernel::MachineOperandView<'_>,
) -> Option<Proposition> {
    use crate::kernel::machine_integer::comparison::condition_for_operand_views;
    let (format, MachineBinaryOp::ShiftRight, [maximum, masked]) = bound.binary()? else {
        return None;
    };
    let signed_max = match width.format().bits() {
        32 => i64::from(i32::MAX),
        _ => i64::MAX,
    };
    if format != width
        || maximum.written_literal()?.constant_at(width)?.to_integer() != signed_max.into()
    {
        return None;
    }
    let count = shift_count_mask(width, masked)?;
    Some(Proposition::condition_is(
        condition_for_operand_views(width, CompareRelation::Equal, [masked, count]),
        true,
    ))
}

/// Read the positive signed maximum shifted at either signedness of the
/// same width. In range, sign extension and zero extension give the same word.
fn signed_max_shift(
    bound: &crate::kernel::SharedIntegerTerm,
) -> Option<(MachineIntegerType, crate::kernel::MachineOperandView<'_>)> {
    // Only a machine observation reads as a shift; other roots are refused
    // before the native reading is built.
    // TODO((B) SharedIntegerTerm Deref removal): read the observation's value
    // reading from its root.
    if !matches!(bound.node(), crate::kernel::IntegerNode::Machine(_)) {
        return None;
    }
    let IntegerTerm::Machine(bound) = bound.value_read() else {
        return None;
    };
    let mut shifted = bound.operand_view();
    if let Some((_, source, destination, operand)) = shifted.cast()
        && source.format().bits() == destination.format().bits()
    {
        shifted = operand;
    }
    let (format, MachineBinaryOp::ShiftRight, [max, count]) = shifted.binary()? else {
        return None;
    };
    let (max_value, unsigned) = match format.format().bits() {
        32 => (i64::from(i32::MAX), MachineIntegerType::UInt32),
        64 => (i64::MAX, MachineIntegerType::UInt64),
        _ => return None,
    };
    if max.written_literal()?.constant_at(format)?.to_integer() != max_value.into() {
        return None;
    }
    Some((unsigned, count))
}

/// A positive signed maximum has the same signed and unsigned right shift
/// when both shifts use the same in-range count.
pub(super) fn signed_max_shift_identity_count_bound(
    left: &crate::kernel::SharedIntegerTerm,
    right: &crate::kernel::SharedIntegerTerm,
) -> Option<Proposition> {
    let (format, count) = signed_max_shift(left)?;
    let (other_format, other_count) = signed_max_shift(right)?;
    (format == other_format && count.try_retain(format)? == other_count.try_retain(format)?)
        .then(|| shift_count_upper_bound(format, count))
        .flatten()
}

pub(crate) fn same_signed_max_shift_bound(premise: &Proposition, goal: &Proposition) -> bool {
    let Some((left, right)) = integer_less_equal_sides(goal) else {
        return false;
    };
    let Some((premise_left, premise_right)) = integer_less_equal_sides(premise) else {
        return false;
    };
    let Some((format, count)) = signed_max_shift(&right) else {
        return false;
    };
    let Some((premise_format, premise_count)) = signed_max_shift(&premise_right) else {
        return false;
    };
    left.value_read() == premise_left.value_read()
        && format == premise_format
        && count
            .try_retain(format)
            .zip(premise_count.try_retain(format))
            .is_some_and(|(a, b)| a == b)
}

fn shifted_max_operand(comparison: &Proposition) -> Option<crate::kernel::SharedIntegerTerm> {
    integer_less_equal_sides(comparison).map(|(_, upper)| upper)
}

fn integer_less_equal_sides(
    comparison: &Proposition,
) -> Option<(
    crate::kernel::SharedIntegerTerm,
    crate::kernel::SharedIntegerTerm,
)> {
    use crate::kernel::IntegerComparisonOperator as Op;
    match comparison.written_integer_comparison()? {
        (Op::LessEqual, [a, b], true) | (Op::GreaterThan, [a, b], false) => Some((a, b)),
        (Op::GreaterEqual, [a, b], true) | (Op::LessThan, [a, b], false) => Some((b, a)),
        _ => None,
    }
}

pub(crate) fn signed_max_shift_bound_identity(
    premise: &Proposition,
    goal: &Proposition,
) -> Option<Proposition> {
    if !same_signed_max_shift_bound(premise, goal) {
        return None;
    }
    let from = shifted_max_operand(goal)?;
    let to = shifted_max_operand(premise)?;
    (from.value_read() != to.value_read()).then(|| {
        Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal.written(from.clone(), to.clone()),
            true,
        )
    })
}

/// Recover the signed spelling when the premise index supplies only the
/// unsigned reading of the comparison. The rewrite still checks the identity
/// and the resulting signed bound independently.
pub(crate) fn signed_max_shift_signed_identity(goal: &Proposition) -> Option<Proposition> {
    use crate::kernel::{
        KernelTerm, KernelTermImport, MachineOperandView, SharedMachineIntegerTerm,
    };

    let from = shifted_max_operand(goal)?;
    let (unsigned, count) = signed_max_shift(&from)?;
    let signed = match unsigned {
        MachineIntegerType::UInt32 => MachineIntegerType::Int32,
        MachineIntegerType::UInt64 => MachineIntegerType::Int64,
        _ => return None,
    };
    let maximum =
        crate::kernel::machine_integer::range::constant_word(signed, &signed.format().bounds().1)?;
    let mut import = KernelTermImport::default();
    let maximum = import.machine_arithmetic(signed, &maximum)?;
    let count = match count {
        MachineOperandView::Shared(count) => count.clone(),
        MachineOperandView::Old(count) => import.machine_arithmetic(unsigned, count)?,
    };
    let signed_shift =
        KernelTerm::machine_binary_shared(signed, MachineBinaryOp::ShiftRight, [maximum, count]);
    let to = IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(signed, signed_shift)?);
    (from.value_read() != &to).then(|| {
        Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal.written(from.clone(), to.into()),
            true,
        )
    })
}

pub(crate) fn signed_max_shift_count_bound(goal: &Proposition) -> Option<Proposition> {
    let right = shifted_max_operand(goal)?;
    let (format, count) = signed_max_shift(&right)?;
    shift_count_upper_bound(format, count)
}

fn shift_count_upper_bound(
    format: MachineIntegerType,
    count: crate::kernel::MachineOperandView<'_>,
) -> Option<Proposition> {
    use crate::kernel::MachineOperandView as View;
    use crate::kernel::machine_integer::{
        comparison::condition_for_operand_views, range::constant_word,
    };
    let limit = constant_word(format, &format.format().bits().into())?;
    Some(Proposition::condition_is(
        condition_for_operand_views(
            format,
            CompareRelation::LessThan,
            [count, View::Old(&limit)],
        ),
        true,
    ))
}

/// One root shift of a zero-extended narrow word has an intrinsic range.
/// A subsequent signed widening preserves the result and its endpoints.
pub(crate) fn promoted_right_shift_bound(goal: &Proposition) -> Option<bool> {
    use crate::kernel::machine_integer::comparison::structural_boolean_comparison_view;

    let Proposition::ConditionIs(condition, expected) = goal else {
        return None;
    };
    let comparison = structural_boolean_comparison_view(condition.operand_view())?;
    let format = comparison.format;
    let [left, right] = comparison
        .operands
        .each_ref()
        .map(|operand| operand.operand_view());
    let (operand, literal, reversed) = if let Some(literal) = right.literal() {
        (left, literal, false)
    } else {
        (right, left.literal()?, true)
    };
    use CompareRelation as R;
    let relation = match (comparison.relation, reversed, *expected) {
        (R::LessThan, false, true)
        | (R::GreaterThan, true, true)
        | (R::GreaterEqual, false, false)
        | (R::LessEqual, true, false) => R::LessThan,
        (R::LessEqual, false, true)
        | (R::GreaterEqual, true, true)
        | (R::GreaterThan, false, false)
        | (R::LessThan, true, false) => R::LessEqual,
        (R::GreaterThan, false, true)
        | (R::LessThan, true, true)
        | (R::LessEqual, false, false)
        | (R::GreaterEqual, true, false) => R::GreaterThan,
        (R::GreaterEqual, false, true)
        | (R::LessEqual, true, true)
        | (R::LessThan, false, false)
        | (R::GreaterThan, true, false) => R::GreaterEqual,
        _ => return None,
    };
    let shift = match format {
        MachineIntegerType::Int32 => operand,
        MachineIntegerType::Int64 => {
            let (_, MachineIntegerType::Int32, MachineIntegerType::Int64, source) =
                operand.cast()?
            else {
                return None;
            };
            source
        }
        _ => return None,
    };
    let (MachineIntegerType::Int32, MachineBinaryOp::ShiftRight, [promoted, amount]) =
        shift.binary()?
    else {
        return None;
    };
    let (narrow, _) = promoted.narrow_widening32_operand()?;
    let count = crate::kernel::machine_integer::bounds::constant_shift_count(amount)?;
    if narrow.format().is_signed() || count >= 32 {
        return None;
    }
    let (minimum, maximum) = narrow.format().bounds();
    let maximum = maximum >> count;
    let endpoint = format.constant_from_term(&literal)?.to_integer();
    Some(match relation {
        R::LessThan => maximum < endpoint,
        R::LessEqual => maximum <= endpoint,
        R::GreaterThan => minimum > endpoint,
        R::GreaterEqual => minimum >= endpoint,
        _ => unreachable!("order relation"),
    })
}

fn with_shifted_one_count<R>(
    goal: &Proposition,
    inspect: impl FnOnce(MachineIntegerType, crate::kernel::MachineOperandView<'_>) -> Option<R>,
) -> Option<R> {
    use crate::kernel::machine_integer::{
        bounds::constant_shift_count, comparison::structural_boolean_comparison_view,
    };
    let Proposition::ConditionIs(condition, expected) = goal else {
        return None;
    };
    // The bound must have the same written count as the divisor. An
    // observation of a shared shift can have a different comparison spelling.
    let view = condition.operand_view();
    let comparison = structural_boolean_comparison_view(view)?;
    if comparison.relation != CompareRelation::Equal || *expected != comparison.negated {
        return None;
    }
    let [left, right] = comparison
        .operands
        .each_ref()
        .map(|value| value.operand_view());
    for (shift, zero) in [(left, right), (right, left)] {
        let Some((
            format @ (MachineIntegerType::UInt32 | MachineIntegerType::UInt64),
            MachineBinaryOp::ShiftLeft,
            [one, count],
        )) = shift.binary()
        else {
            continue;
        };
        let bits = format.format().bits();
        if comparison.format.format().bits() != bits
            || constant_shift_count(one) != Some(1)
            || constant_shift_count(zero) != Some(0)
        {
            continue;
        }
        // A bound generated from a written machine comparison must keep
        // that comparison's spelling for exact premise replay.
        let count = match shift {
            crate::kernel::MachineOperandView::Old(OldMachineTerm::RetainedBinary {
                right,
                ..
            }) => crate::kernel::MachineOperandView::Old(right.written()),
            _ => count,
        };
        return inspect(format, count);
    }
    None
}

/// An unsigned shift of one retains its only set bit if the count is
/// below the width. A nonnegative signed reading is the same count as
/// the unsigned reading of those bits.
pub(crate) fn shifted_one_bounds(goal: &Proposition, signed: bool) -> Option<Vec<Proposition>> {
    with_shifted_one_count(goal, |format, count| {
        shifted_one_count_bounds(format, count, signed)
    })
}

/// A low-word count is in range when its original unsigned word is below the
/// shift width. This is an alternative to citing a bound on the cast result.
pub(crate) fn shifted_one_widened_count_bound(goal: &Proposition) -> Option<Proposition> {
    use crate::kernel::MachineCastSpelling;
    use crate::kernel::MachineOperandView as View;
    use crate::kernel::machine_integer::{
        comparison::condition_for_operand_views, range::constant_word,
    };
    with_shifted_one_count(goal, |format, count| {
        if format != MachineIntegerType::UInt32 {
            return None;
        }
        let (
            MachineCastSpelling::UInt32From64,
            MachineIntegerType::UInt64,
            MachineIntegerType::UInt32,
            source,
        ) = count.cast()?
        else {
            return None;
        };
        let width = constant_word(MachineIntegerType::UInt64, &format.format().bits().into())?;
        Some(Proposition::condition_is(
            condition_for_operand_views(
                MachineIntegerType::UInt64,
                CompareRelation::LessThan,
                [source, View::Old(&width)],
            ),
            true,
        ))
    })
}

fn shifted_one_count_bounds(
    format: MachineIntegerType,
    count: crate::kernel::MachineOperandView<'_>,
    signed: bool,
) -> Option<Vec<Proposition>> {
    use crate::kernel::MachineOperandView as View;
    use crate::kernel::machine_integer::range::constant_word;
    let bits = format.format().bits();
    let written = count.binary_right_format(MachineBinaryOp::ShiftLeft, format);
    let count_format = MachineIntegerType::of_format(crate::kernel::MachineIntegerFormat::new(
        written.format().width(),
        signed,
    ));
    let bound = |relation, endpoint: u32| {
        let literal = constant_word(count_format, &endpoint.into())?;
        // The bound is the written comparison of the count, as lowering
        // builds it: its kind follows the count's type, whatever the count
        // computes, so `(d as uint64) < 64u64` is the native comparison.
        let operands = [count, View::Old(&literal)];
        let condition = crate::kernel::machine_integer::comparison::stored_logical_comparison(
            count_format,
            relation,
            operands,
            false,
        );
        Some(Proposition::condition_is(condition, true))
    };
    let upper = bound(CompareRelation::LessThan, bits)?;
    Some(if signed {
        vec![bound(CompareRelation::GreaterEqual, 0)?, upper]
    } else {
        vec![upper]
    })
}

pub(crate) fn computed_shift_divisor_bound(goal: &Proposition) -> Option<Proposition> {
    with_shifted_one_count(goal, |format, count| {
        let (operation_format, MachineBinaryOp::ShiftRight, [_, amount]) = count.binary()? else {
            return None;
        };
        if operation_format != format
            || crate::kernel::machine_integer::bounds::constant_shift_count(amount)?
                >= format.format().bits()
        {
            return None;
        }
        shifted_one_count_bounds(format, count, false)?.pop()
    })
}

/// A cited numeric word order excludes a literal on the same word.
/// Equality at a fixed width is independent of the chosen signed reading.
pub(crate) fn word_order_excludes_literal(goal: &Proposition, premise: &Proposition) -> bool {
    use crate::kernel::equality_graph::MachineAtom;
    use crate::kernel::machine_integer::{Relation, comparison::comparison_field_view};
    fn numeric_view(
        claim: &Proposition,
    ) -> Option<crate::kernel::machine_integer::comparison::NativeComparisonView<'_>> {
        let Proposition::ConditionIs(condition, truth) = claim else {
            return None;
        };
        comparison_field_view(condition.producer_view(), *truth)
    }

    crate::instrumentation::record_deterministic_work(1);
    let Some(view) = numeric_view(goal) else {
        return false;
    };
    if view.relation != Relation::NotEqual {
        return false;
    }
    let [a, b] = view
        .operands
        .each_ref()
        .map(|operand| operand.operand_view());
    let Some((value, literal)) = [(a, b), (b, a)]
        .into_iter()
        .find_map(|(value, literal)| Some((value, literal.literal()?)))
    else {
        return false;
    };
    let Some(case) = numeric_view(premise) else {
        return false;
    };
    if case.format.format().bits() != view.format.format().bits()
        || !matches!(case.relation, Relation::Less | Relation::LessEqual)
    {
        return false;
    }
    let Some(excluded) = case
        .format
        .constant_from_term(&literal)
        .and_then(|term| term.to_i128())
    else {
        return false;
    };
    let key = MachineAtom::from_numeric_operand(case.format, value);
    let [left, right] = case
        .operands
        .each_ref()
        .map(|operand| operand.operand_view());
    let strict = case.relation == Relation::Less;
    [(left, right, true), (right, left, false)]
        .into_iter()
        .any(|(word, endpoint, upper)| {
            endpoint
                .literal()
                .and_then(|term| case.format.constant_from_term(&term))
                .and_then(|term| term.to_i128())
                .is_some_and(|endpoint| {
                    let (lower, upper) = if upper {
                        (endpoint, excluded)
                    } else {
                        (excluded, endpoint)
                    };
                    (lower < upper || (strict && lower == upper))
                        && MachineAtom::from_numeric_operand(case.format, word) == key
                })
        })
}

/// An odd multiplier is invertible modulo 2^width. Match the native
/// product, since an Integer product is a different expression.
pub(crate) fn odd_product_nonzero_requirement(goal: &Proposition) -> Option<Proposition> {
    use crate::kernel::{
        BooleanOperandView, IntegerComparisonOperator, KernelTermNode, MachineOperandView as View,
    };

    let Proposition::ConditionIs(condition, truth) = goal else {
        return None;
    };
    let view = condition.operand_view();
    if let Some((format, relation, [left, right])) = view.comparison() {
        if relation != CompareRelation::Equal || *truth {
            return None;
        }
        let width = format.format().bits();
        return [(left, right), (right, left)]
            .into_iter()
            .find_map(|(product, zero)| {
                let zero = zero.literal()?;
                let is_zero = match width {
                    32 => zero.constant32() == Some(0),
                    64 => zero.bitvector64_as_const() == Some(0),
                    _ => false,
                };
                if is_zero {
                    odd_product_operand_nonzero(width, product)
                } else {
                    None
                }
            });
    }

    // Explicit normalization may compare an exact word observation to
    // Integer zero. Read only those two roots, just as for native equality.
    let [left, right] = match view {
        BooleanOperandView::Shared(root) => match root.node() {
            KernelTermNode::IntegerCompare {
                operator,
                arguments,
            } if matches!(
                (operator, *truth),
                (IntegerComparisonOperator::Equal, false)
                    | (IntegerComparisonOperator::NotEqual, true)
            ) =>
            {
                arguments.each_ref()
            }
            _ => return None,
        },
    };
    [(left, right), (right, left)]
        .into_iter()
        .find_map(|(product, zero)| {
            let KernelTermNode::IntegerLiteral(value) = zero.node() else {
                return None;
            };
            if value.sign() != num_bigint::Sign::NoSign {
                return None;
            }
            let KernelTermNode::MachineObservation { format, operand } = product.node() else {
                return None;
            };
            odd_product_operand_nonzero(format.format().bits(), View::Shared(operand))
        })
}

fn odd_product_operand_nonzero(
    width: u32,
    product: crate::kernel::MachineOperandView<'_>,
) -> Option<Proposition> {
    use crate::kernel::MachineOperandView as View;
    use crate::kernel::machine_integer::{
        comparison::condition_for_operand_views, range::constant_word,
    };

    // Equality uses the same bits at either signedness. Native UInt64
    // equality, for example, uses the Int64 comparison format.
    let (format, MachineBinaryOp::Multiply, [left, right]) = product.binary()? else {
        return None;
    };
    if !matches!(
        format,
        MachineIntegerType::UInt32 | MachineIntegerType::UInt64
    ) || width != format.format().bits()
    {
        return None;
    }
    [(left, right), (right, left)]
        .into_iter()
        .find_map(|(operand, multiplier)| {
            let multiplier = multiplier.written_literal()?.constant_at(format)?;
            if multiplier.bits() & 1 == 0 {
                return None;
            }
            let zero = constant_word(format, &0.into())?;
            Some(Proposition::condition_is(
                condition_for_operand_views(
                    format,
                    CompareRelation::Equal,
                    [operand, View::Old(&zero)],
                ),
                false,
            ))
        })
}

/// Test only the root operands and their named word comparisons. OR is
/// nonzero when either operand is nonzero. OR and XOR have clear sign bits
/// when both input sign bits are clear.
pub(in crate::kernel) fn bitwise_divisor_excludes(
    format: MachineIntegerType,
    divisor: crate::kernel::MachineOperandView<'_>,
    minus_one: bool,
    mut holds: impl FnMut(crate::kernel::StoredConditionTerm, bool) -> bool,
) -> bool {
    use crate::kernel::MachineOperandView as View;
    use crate::kernel::machine_integer::comparison::condition_for_operand_views;
    use CompareRelation as R;
    let Some((operation_format, operator, operands)) = divisor.binary() else {
        return false;
    };
    if operation_format != format
        || if minus_one {
            !format.format().is_signed()
                || !matches!(
                    operator,
                    MachineBinaryOp::BitwiseOr | MachineBinaryOp::BitwiseXor
                )
        } else {
            operator != MachineBinaryOp::BitwiseOr
        }
    {
        return false;
    }
    crate::instrumentation::record_deterministic_work(1);
    let constant = |operand: View<'_>| operand.written_literal()?.constant_at(format);
    if !minus_one
        && operands
            .iter()
            .any(|&operand| constant(operand).is_some_and(|value| value.bits() != 0))
    {
        return true;
    }
    let Some(zero) = crate::kernel::machine_integer::range::constant_word(format, &0.into()) else {
        return false;
    };
    let one = crate::kernel::machine_integer::range::constant_word(format, &1.into())
        .expect("word can hold one");
    let sufficient = |operand: View<'_>| {
        if let Some(value) = constant(operand) {
            return if minus_one {
                value.to_integer() >= 0.into()
            } else {
                value.bits() != 0
            };
        }
        let mut test = |relation, literal, truth| {
            holds(
                condition_for_operand_views(format, relation, [operand, View::Old(literal)]),
                truth,
            )
        };
        if minus_one {
            test(R::GreaterEqual, &zero, true)
                || test(R::LessThan, &zero, false)
                || test(R::GreaterThan, &zero, true)
                || test(R::GreaterEqual, &one, true)
        } else {
            test(R::Equal, &zero, false)
                || test(R::GreaterThan, &zero, true)
                || test(R::GreaterEqual, &one, true)
                || test(R::LessThan, &zero, true)
        }
    };
    if minus_one {
        operands.into_iter().all(sufficient)
    } else {
        operands.into_iter().any(sufficient)
    }
}

pub(super) fn bitwise_division_disequality(
    goal: &Proposition,
    mut holds: impl FnMut(crate::kernel::StoredConditionTerm, bool) -> bool,
) -> bool {
    use crate::kernel::machine_integer::comparison::structural_boolean_comparison_view;
    let Proposition::ConditionIs(condition, truth) = goal else {
        return false;
    };
    let Some(view) = structural_boolean_comparison_view(condition.operand_view()) else {
        return false;
    };
    if view.relation != CompareRelation::Equal || *truth != view.negated {
        return false;
    }
    let [left, right] = view.operands.each_ref().map(|term| term.operand_view());
    [(left, right), (right, left)]
        .into_iter()
        .any(|(word, literal)| {
            let value = literal
                .literal()
                .and_then(|term| view.format.constant_from_term(&term));
            match value.and_then(|value| value.to_i128()) {
                Some(0) => bitwise_divisor_excludes(view.format, word, false, &mut holds),
                Some(-1) => bitwise_divisor_excludes(view.format, word, true, &mut holds),
                _ => false,
            }
        })
}

/// Observe a signed native quotient with a positive divisor. Positivity
/// excludes both zero and the sole signed division overflow pair.
pub(crate) fn signed_quotient_bridge_requirement(goal: &Proposition) -> Option<Proposition> {
    let (crate::kernel::IntegerComparisonOperator::Equal, [left, right], true) =
        goal.written_integer_comparison()?
    else {
        return None;
    };
    for (native, exact) in [(&left, &right), (&right, &left)] {
        let IntegerTerm::Machine(native) = native.as_ref() else {
            continue;
        };
        let IntegerTerm::TruncatingQuotient(a, b) = exact.as_ref() else {
            continue;
        };
        let Some((
            width @ (MachineIntegerType::Int32 | MachineIntegerType::Int64),
            MachineBinaryOp::Divide,
            [dividend, divisor],
        )) = native.operand_view().binary()
        else {
            continue;
        };
        if native.ty() != width {
            continue;
        }
        let observe = |operand: crate::kernel::MachineOperandView<'_>| {
            IntegerTerm::Machine(operand.retain(width))
        };
        if observe(dividend).value_read() == a.value_read()
            && observe(divisor).value_read() == b.value_read()
        {
            return Some(Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::GreaterThan
                    .condition(b.as_ref().clone(), IntegerTerm::constant_i64(0)),
                true,
            ));
        }
    }
    None
}

#[derive(Clone, Copy)]
enum SignedProductSigns {
    PositiveRight,
    Nonnegative,
    NonpositiveLeft,
    NegativeRight,
    BothNegative,
    BothNegativeStrictDivisor,
}

pub(crate) fn signed_product_guard_candidates(
    goal: &Proposition,
) -> impl Iterator<Item = Vec<Proposition>> + '_ {
    use SignedProductSigns::*;
    [
        PositiveRight,
        Nonnegative,
        NonpositiveLeft,
        NegativeRight,
        BothNegative,
        BothNegativeStrictDivisor,
    ]
    .into_iter()
    .flat_map(|signs| [false, true].into_iter().map(move |swap| (signs, swap)))
    .filter_map(|(signs, swap)| signed_product_guard_requirements(goal, swap, signs))
}

pub(crate) fn positive_divisor_product_guards(
    goal: &Proposition,
    swap: bool,
) -> Option<Vec<Proposition>> {
    signed_product_guard_requirements(goal, swap, SignedProductSigns::PositiveRight)
}

/// Check one exact signed product bound from named signs and a quotient guard.
/// The signs give the bound on the opposite side of zero. For the guarded
/// bound, MAX/y with positive y rounds down and MIN/y with positive y rounds
/// up, independently of the sign of x. With negative y, MIN/y rounds down and multiplication reverses the
/// comparison. Requiring y < -1 excludes the overflow of that quotient.
/// MAX/y with negative y rounds up and is a lower bound on the other
/// negative factor, again because multiplication reverses the comparison.
/// MAX/y is defined even when y is -1.
fn signed_product_guard_requirements(
    goal: &Proposition,
    swap: bool,
    signs: SignedProductSigns,
) -> Option<Vec<Proposition>> {
    use crate::kernel::IntegerComparisonOperator as Op;
    let (operator, [a, b], true) = goal.written_integer_comparison()? else {
        return None;
    };
    let (product, bound, upper) = match operator {
        Op::LessEqual if b.as_const().is_some() => (a, b, true),
        Op::GreaterEqual if b.as_const().is_some() => (a, b, false),
        Op::LessEqual if a.as_const().is_some() => (b, a, false),
        Op::GreaterEqual if a.as_const().is_some() => (b, a, true),
        _ => return None,
    };
    let IntegerTerm::Multiply(a, b) = product.as_ref() else {
        return None;
    };
    let (a, b) = if swap { (b, a) } else { (a, b) };
    let (IntegerTerm::Machine(x), IntegerTerm::Machine(y)) = (a.as_ref(), b.as_ref()) else {
        return None;
    };
    let width = x.ty();
    let (maximum, minimum) = match width {
        MachineIntegerType::Int32 => (i64::from(i32::MAX), i64::from(i32::MIN)),
        MachineIntegerType::Int64 => (i64::MAX, i64::MIN),
        _ => return None,
    };
    let endpoint = if upper { maximum } else { minimum };
    if y.ty() != width || *bound.as_const()? != endpoint.into() {
        return None;
    }
    use SignedProductSigns::*;
    let zero = || IntegerTerm::constant_i64(0);
    let y_sign = match signs {
        PositiveRight | Nonnegative | NonpositiveLeft => {
            crate::kernel::IntegerComparisonOperator::GreaterThan
                .condition(b.as_ref().clone(), zero())
        }
        NegativeRight | BothNegativeStrictDivisor => {
            crate::kernel::IntegerComparisonOperator::LessThan
                .condition(b.as_ref().clone(), IntegerTerm::constant_i64(-1))
        }
        BothNegative => {
            crate::kernel::IntegerComparisonOperator::LessThan.condition(b.as_ref().clone(), zero())
        }
    };
    let mut premises = vec![Proposition::condition_is(y_sign, true)];
    let x_sign = match signs {
        PositiveRight => None,
        Nonnegative | NegativeRight => Some(
            crate::kernel::IntegerComparisonOperator::GreaterEqual
                .condition(a.as_ref().clone(), zero()),
        ),
        NonpositiveLeft => Some(
            crate::kernel::IntegerComparisonOperator::LessEqual
                .condition(a.as_ref().clone(), zero()),
        ),
        BothNegative | BothNegativeStrictDivisor => Some(
            crate::kernel::IntegerComparisonOperator::LessThan
                .condition(a.as_ref().clone(), zero()),
        ),
    };
    if let Some(x_sign) = x_sign {
        premises.push(Proposition::condition_is(x_sign, true));
    }
    let needs_quotient_guard = match signs {
        PositiveRight => true,
        Nonnegative | BothNegative | BothNegativeStrictDivisor => upper,
        NonpositiveLeft | NegativeRight => !upper,
    };
    if needs_quotient_guard {
        // This rule covers scalar variables, so building the native
        // quotient key never exports a potentially large operand DAG.
        let x = OldMachineTerm::var(*x.operand_view().variable()?);
        let y = OldMachineTerm::var(*y.operand_view().variable()?);
        let numerator = match width {
            MachineIntegerType::Int32 => OldMachineTerm::constant(endpoint as u32),
            _ => OldMachineTerm::int64_constant(endpoint),
        };
        let quotient = OldMachineTerm::machine_binary(width, MachineBinaryOp::Divide, numerator, y);
        let observe = |value| IntegerTerm::from_machine(width, value);
        let (x, quotient) = (observe(x)?, observe(quotient)?);
        let rejected_branch = match signs {
            PositiveRight if upper => {
                crate::kernel::IntegerComparisonOperator::GreaterThan.condition(x, quotient)
            }
            Nonnegative | NegativeRight => {
                crate::kernel::IntegerComparisonOperator::GreaterThan.condition(x, quotient)
            }
            PositiveRight | NonpositiveLeft | BothNegative | BothNegativeStrictDivisor => {
                crate::kernel::IntegerComparisonOperator::LessThan.condition(x, quotient)
            }
        };
        premises.push(Proposition::condition_is(rejected_branch, false));
    }
    Some(premises)
}

struct FloatBound<'a> {
    format: KernelFloatType,
    operand: FloatOperandView<'a>,
    endpoint: u64,
    lower: bool,
    strict: bool,
}

fn float_bound(proposition: &Proposition) -> Option<FloatBound<'_>> {
    let Proposition::ConditionIs(condition, true) = proposition else {
        return None;
    };
    let (format, operator, [left, right]) = condition.operand_view().float_comparison()?;
    use ComparisonOperator as Op;
    let (lower, strict) = match operator {
        Op::LessThan => (false, true),
        Op::LessEqual => (false, false),
        Op::GreaterThan => (true, true),
        Op::GreaterEqual => (true, false),
        _ => return None,
    };
    match (left.literal_bits(), right.literal_bits()) {
        (None, Some(endpoint)) => Some(FloatBound {
            format,
            operand: left,
            endpoint,
            lower,
            strict,
        }),
        (Some(endpoint), None) => Some(FloatBound {
            format,
            operand: right,
            endpoint,
            lower: !lower,
            strict,
        }),
        _ => None,
    }
}

impl FloatBound<'_> {
    /// The adjacent float on the admitted side of a strict bound.
    fn inclusive_endpoint(&self) -> Option<u64> {
        if !self.strict {
            return Some(self.endpoint);
        }
        let sign = float_sign_bit(self.format);
        let magnitude = self.endpoint & !sign;
        if magnitude >= float_infinity(self.format) {
            return None;
        }
        if magnitude == 0 {
            return Some(if self.lower { 1 } else { sign | 1 });
        }
        let negative = self.endpoint & sign != 0;
        Some(if self.lower == negative {
            self.endpoint - 1
        } else {
            self.endpoint + 1
        })
    }

    fn finite_inclusive_endpoint(&self) -> u64 {
        self.inclusive_endpoint()
            .filter(|&bits| bits & !float_sign_bit(self.format) < float_infinity(self.format))
            .unwrap_or(self.endpoint)
    }
}

pub(crate) fn is_float_bound(proposition: &Proposition) -> bool {
    float_bound(proposition).is_some()
}

/// Pull an ordered bound backwards through exact widening or sign negation.
pub(super) fn exact_float_bound_source(goal: &Proposition, strict: bool) -> Option<Proposition> {
    use crate::kernel::primitives::float_conversion::{
        float32_to_float64_bits, float64_to_float32_bits,
    };

    let goal = float_bound(goal)?;
    if goal.strict && !strict {
        return None;
    }
    let (operand, endpoint, lower) = if let Some(operand) = goal.operand.negate() {
        (
            operand,
            goal.endpoint ^ float_sign_bit(goal.format),
            !goal.lower,
        )
    } else {
        let operand = goal.operand.widened_float32()?;
        let endpoint = float64_to_float32_bits(goal.endpoint);
        if float32_to_float64_bits(endpoint) != goal.endpoint {
            return None;
        }
        (operand, u64::from(endpoint), goal.lower)
    };
    float_bound_proposition(operand.format(), operand, endpoint, lower, strict)
}

/// The strict bound at a neighbouring float implies this inclusive bound.
pub(super) fn adjacent_float_bound_sources(goal: &Proposition) -> [Option<Proposition>; 2] {
    let Some(bound) = float_bound(goal) else {
        return [None, None];
    };
    if bound.strict {
        return [None, None];
    }
    let neighbour = FloatBound {
        lower: !bound.lower,
        strict: true,
        ..bound
    };
    let Some(endpoint) = neighbour.inclusive_endpoint() else {
        return [None, None];
    };
    let sign = float_sign_bit(bound.format);
    let source = |endpoint| {
        float_bound_proposition(bound.format, bound.operand, endpoint, bound.lower, true)
    };
    [
        source(endpoint),
        // The two zeros bound exactly the same ordered values.
        (endpoint & !sign == 0)
            .then(|| source(endpoint ^ sign))
            .flatten(),
    ]
}

/// Plan the inclusive comparison used to cite a strict interval endpoint.
pub(crate) fn tighter_float_interval_bound(premise: &Proposition) -> Option<Proposition> {
    let bound = float_bound(premise)?;
    let endpoint = bound.finite_inclusive_endpoint();
    if endpoint == bound.endpoint {
        return None;
    }
    float_bound_proposition(bound.format, bound.operand, endpoint, bound.lower, false)
}

/// The monotone operations for which one selected bound suffices.
#[derive(Clone, Copy)]
enum FloatBoundOperation {
    Binary {
        operator: crate::kernel::FloatBinaryOperator,
        literal: u64,
        literal_on_left: bool,
        increasing: bool,
    },
    Negate,
    Widen,
    Narrow,
}

impl FloatBoundOperation {
    fn increasing(self) -> bool {
        match self {
            Self::Binary { increasing, .. } => increasing,
            Self::Negate => false,
            Self::Widen | Self::Narrow => true,
        }
    }

    fn apply(self, format: KernelFloatType, endpoint: u64, strict: bool) -> (u64, bool) {
        match self {
            Self::Binary {
                operator,
                literal,
                literal_on_left,
                ..
            } => {
                let (left, right) = if literal_on_left {
                    (literal, endpoint)
                } else {
                    (endpoint, literal)
                };
                // Rounding can map distinct adjacent inputs to the same output.
                (
                    crate::kernel::primitives::float_binary_bits_at(format, left, right, operator),
                    false,
                )
            }
            Self::Negate => (endpoint ^ float_sign_bit(format), strict),
            Self::Widen => (
                crate::kernel::primitives::float_conversion::float32_to_float64_bits(
                    endpoint as u32,
                ),
                strict,
            ),
            Self::Narrow => (
                u64::from(
                    crate::kernel::primitives::float_conversion::float64_to_float32_bits(endpoint),
                ),
                false,
            ),
        }
    }
}

fn float_sign_bit(format: KernelFloatType) -> u64 {
    match format {
        KernelFloatType::Float32 => 1 << 31,
        KernelFloatType::Float64 => 1 << 63,
    }
}

fn float_bound_operation(
    value: FloatOperandView<'_>,
) -> Option<(FloatOperandView<'_>, FloatBoundOperation)> {
    if let Some(operand) = value.negate() {
        return Some((operand, FloatBoundOperation::Negate));
    }
    if let Some(operand) = value.widened_float32() {
        return Some((operand, FloatBoundOperation::Widen));
    }
    if let Some(operand) = value.narrowed_float64() {
        return Some((operand, FloatBoundOperation::Narrow));
    }
    float_literal_operation(value)
}

fn float_literal_operation(
    value: FloatOperandView<'_>,
) -> Option<(FloatOperandView<'_>, FloatBoundOperation)> {
    use crate::kernel::FloatBinaryOperator as Op;
    let (operator, [left, right]) = value.binary()?;
    let (operand, literal, literal_on_left) = if let Some(literal) = right.literal_bits() {
        (left, literal, false)
    } else if operator != Op::Divide {
        (right, left.literal_bits()?, true)
    } else {
        return None;
    };
    let sign = float_sign_bit(value.format());
    let infinity = match value.format() {
        KernelFloatType::Float32 => 0x7f80_0000,
        KernelFloatType::Float64 => 0x7ff0_0000_0000_0000,
    };
    let magnitude = literal & !sign;
    if magnitude >= infinity || (matches!(operator, Op::Multiply | Op::Divide) && magnitude == 0) {
        return None;
    }
    let increasing = match operator {
        Op::Add => true,
        Op::Subtract => !literal_on_left,
        Op::Multiply | Op::Divide => literal & sign == 0,
    };
    Some((
        operand,
        FloatBoundOperation::Binary {
            operator,
            literal,
            literal_on_left,
            increasing,
        },
    ))
}

pub(crate) fn is_compound_float_bound(goal: &Proposition) -> bool {
    float_bound(goal)
        .and_then(|bound| float_bound_operation(bound.operand))
        .is_some_and(|(operand, _)| float_bound_operation(operand).is_some())
}

/// A nested monotone operation can use a cited bound on its immediate
/// operand. Use the goal endpoint as a candidate, and let the existing
/// selected-endpoint checker test whether the resulting bound is strong
/// enough. Every recursive planning goal removes one arithmetic node.
pub(crate) fn float_compound_bound_operand(goal: &Proposition) -> Option<Proposition> {
    let goal = float_bound(goal)?;
    let (operand, operation) = float_literal_operation(goal.operand)?;
    if !operation.increasing() || float_literal_operation(operand).is_none() {
        return None;
    }
    float_bound_proposition(goal.format, operand, goal.endpoint, goal.lower, false)
}

fn float_bound_proposition(
    format: KernelFloatType,
    operand: FloatOperandView<'_>,
    endpoint: u64,
    lower: bool,
    strict: bool,
) -> Option<Proposition> {
    use crate::kernel::{KernelTerm, KernelTermImport, StoredConditionTerm};

    let literal = match format {
        KernelFloatType::Float32 => OldMachineTerm::constant(endpoint as u32),
        KernelFloatType::Float64 => OldMachineTerm::uint64_constant(endpoint),
    };
    let mut import = KernelTermImport::default();
    let operand = match operand {
        FloatOperandView::Native(format, term) => import.float(format, term),
        FloatOperandView::Shared(term) => term.clone(),
    };
    let operator = match (lower, strict) {
        (true, true) => ComparisonOperator::GreaterThan,
        (true, false) => ComparisonOperator::GreaterEqual,
        (false, true) => ComparisonOperator::LessThan,
        (false, false) => ComparisonOperator::LessEqual,
    };
    let condition =
        KernelTerm::float_compare(format, operator, [operand, import.float(format, &literal)])
            .ok()?;
    Some(Proposition::condition_is(
        StoredConditionTerm::from_root(condition)?,
        true,
    ))
}

/// A true ordered comparison excludes NaN in its operand. Exact widening
/// preserves the order of a cited bound, and sign negation reverses it.
pub(crate) fn float_bound_weakens(premise: &Proposition, goal: &Proposition) -> bool {
    let (Some(premise), Some(goal)) = (float_bound(premise), float_bound(goal)) else {
        return false;
    };
    if premise.format == goal.format
        && premise.lower == goal.lower
        && same_float_operand(premise.operand, goal.operand)
    {
        return float_endpoint_establishes(&goal, premise.endpoint, premise.strict)
            || premise
                .inclusive_endpoint()
                .is_some_and(|endpoint| float_endpoint_establishes(&goal, endpoint, false));
    }
    if let Some((_, endpoint)) = premise
        .inclusive_endpoint()
        .and_then(|near_zero| float_reciprocal_endpoint(&premise, &goal, near_zero))
    {
        return float_endpoint_establishes(&goal, endpoint, false);
    }
    let Some((operand, operation)) = float_bound_operation(goal.operand) else {
        return false;
    };
    if premise.format != operand.format()
        || (premise.lower == goal.lower) != operation.increasing()
        || !same_float_operand(premise.operand, operand)
    {
        return false;
    }
    let (endpoint, strict) = operation.apply(goal.format, premise.endpoint, premise.strict);
    float_endpoint_establishes(&goal, endpoint, strict)
}

fn float_reciprocal_endpoint(
    premise: &FloatBound<'_>,
    goal: &FloatBound<'_>,
    near_zero: u64,
) -> Option<(u64, u64)> {
    use crate::kernel::FloatBinaryOperator::Divide;
    let (Divide, [numerator, divisor]) = goal.operand.binary()? else {
        return None;
    };
    let sign = float_sign_bit(goal.format);
    let numerator = numerator.literal_bits()?;
    if !positive_finite_float(goal.format, numerator & !sign)
        || premise.format != goal.format
        || !same_float_operand(premise.operand, divisor)
        || !(1..=float_infinity(goal.format)).contains(&(near_zero & !sign))
        || premise.lower != (near_zero & sign == 0)
    {
        return None;
    }
    // The stated side of zero includes its infinity. The most distant
    // quotient from zero occurs at the divisor endpoint nearest zero.
    let negative = (numerator ^ near_zero) & sign != 0;
    let endpoint = if goal.lower == negative {
        crate::kernel::primitives::float_binary_bits_at(goal.format, numerator, near_zero, Divide)
    } else {
        0
    };
    Some((numerator, endpoint))
}

pub(crate) struct FloatReciprocalBoundPlan {
    pub(crate) weakening: FloatBoundWeakening,
    pub(crate) numerator: u64,
    pub(crate) divisor_lower_bound: bool,
    pub(crate) strict_source: bool,
    pub(crate) minimum_positive_endpoint: Option<u64>,
    pub(crate) uses_positive_law: bool,
}

/// Use the cited divisor endpoint, with a strict positive bound at zero
/// strengthened to the smallest positive value of the same format.
pub(crate) fn float_reciprocal_bound_weakening(
    premise: &Proposition,
    goal: &Proposition,
) -> Option<FloatReciprocalBoundPlan> {
    let source = float_bound(premise)?;
    let bound = float_bound(goal)?;
    let minimum_positive_endpoint =
        if source.strict && source.lower && (source.endpoint & !float_sign_bit(source.format)) == 0
        {
            Some(source.inclusive_endpoint()?)
        } else {
            None
        };
    let divisor_endpoint = minimum_positive_endpoint.unwrap_or(source.endpoint);
    let (numerator, endpoint) = float_reciprocal_endpoint(&source, &bound, divisor_endpoint)?;
    Some(FloatReciprocalBoundPlan {
        weakening: FloatBoundWeakening::new(&bound, endpoint, false)?,
        numerator,
        divisor_lower_bound: source.lower,
        strict_source: source.strict,
        minimum_positive_endpoint,
        uses_positive_law: source.lower
            && positive_finite_float(bound.format, divisor_endpoint)
            && positive_finite_float(bound.format, numerator),
    })
}

/// Check float bounds and finiteness using only cited facts.
pub(crate) fn checks_selected_float_bounds(goal: &Proposition, premises: &[Proposition]) -> bool {
    match premises {
        [premise] => {
            float_bound_weakens(premise, goal)
                || rounded_integer_float_bound(goal, Some(premise))
                || float_zero_product_premise(goal).as_ref() == Some(premise)
                || float_finiteness_source(goal).as_ref() == Some(premise)
        }
        [a, b] => {
            float_finiteness_bounds(goal).is_some_and(|[lower, upper]| {
                (finite_endpoint_bound(a, &lower) && finite_endpoint_bound(b, &upper))
                    || (finite_endpoint_bound(b, &lower) && finite_endpoint_bound(a, &upper))
            }) || FloatPairBound::new(goal).is_some_and(|bound| bound.check(premises))
        }
        [_, _, _, _] => FloatPairBound::new(goal).is_some_and(|bound| bound.check(premises)),
        _ => false,
    }
}

fn finite_endpoint_bound(premise: &Proposition, limit: &Proposition) -> bool {
    let (Some(bound), Some(limit)) = (float_bound(premise), float_bound(limit)) else {
        return false;
    };
    bound.lower == limit.lower
        && same_float_operand(bound.operand, limit.operand)
        && float_endpoint_establishes(&limit, bound.endpoint, bound.strict)
}

/// An integer-to-float conversion is monotone at its destination precision.
/// Use the source type range or one explicitly cited integer endpoint.
pub(crate) fn rounded_integer_float_bound(
    goal: &Proposition,
    premise: Option<&Proposition>,
) -> bool {
    float_bound(goal).is_some_and(|bound| {
        rounded_integer_float_endpoint(&bound, premise)
            .is_some_and(|(_, _, _, bits)| float_endpoint_establishes(&bound, bits, false))
    })
}

pub(crate) fn rounded_integer_cast_plan(
    source: &Proposition,
    goal: &Proposition,
) -> Option<(FloatBoundWeakening, MachineIntegerConstant, bool)> {
    let bound = float_bound(goal)?;
    let (format, endpoint, strict, bits) = rounded_integer_float_endpoint(&bound, Some(source))?;
    let endpoint = MachineIntegerConstant::from_integer(format.format(), &endpoint.into())?;
    Some((
        FloatBoundWeakening::new(&bound, bits, false)?,
        endpoint,
        strict,
    ))
}

fn rounded_integer_float_endpoint(
    bound: &FloatBound<'_>,
    premise: Option<&Proposition>,
) -> Option<(MachineIntegerType, i128, bool, u64)> {
    use crate::kernel::machine_integer::{Relation, comparison::comparison_field_view};
    use crate::kernel::primitives::float_conversion::{
        integer_to_float32_bits, integer_to_float64_bits,
    };
    use crate::kernel::{MachineOperandView, equality_graph::MachineAtom};
    use num_traits::ToPrimitive;

    let conversion = bound.operand.conversion()?;
    let format = MachineIntegerType::from_program_type(conversion.source_type())?;
    if format.format().bits() > 64 {
        return None;
    }
    let (minimum, maximum) = format.format().bounds();
    let (endpoint, strict) = if let Some(premise) = premise {
        let operand = if let Some(root) = conversion.shared() {
            MachineOperandView::Shared(root)
        } else {
            MachineOperandView::Old(conversion.native()?)
        };
        let Proposition::ConditionIs(condition, truth) = premise else {
            return None;
        };
        let view = comparison_field_view(condition.producer_view(), *truth)?;
        if view.format != format || !matches!(view.relation, Relation::Less | Relation::LessEqual) {
            return None;
        }
        let [left, right] = &view.operands;
        let (literal, named) = if bound.lower {
            (left, right)
        } else {
            (right, left)
        };
        let literal = literal
            .operand_view()
            .written_literal()?
            .constant_at(format)?;
        if MachineAtom::from_numeric_operand(format, named.operand_view())
            != MachineAtom::from_numeric_operand(format, operand)
        {
            return None;
        }
        let mut endpoint = literal.to_integer();
        let strict = view.relation == Relation::Less;
        if strict {
            endpoint += if bound.lower { 1 } else { -1 };
        }
        (endpoint, strict)
    } else {
        (if bound.lower { minimum } else { maximum }, false)
    };
    let value = endpoint.to_i128()?;
    let bits = match bound.format {
        KernelFloatType::Float32 => {
            u64::from(integer_to_float32_bits(value < 0, value.unsigned_abs()))
        }
        KernelFloatType::Float64 => integer_to_float64_bits(value < 0, value.unsigned_abs()),
    };
    crate::instrumentation::record_deterministic_work(1);
    Some((format, value, strict, bits))
}

pub(crate) fn is_rounded_integer_float_bound(goal: &Proposition) -> bool {
    float_bound(goal)
        .and_then(|bound| bound.operand.conversion())
        .and_then(|conversion| MachineIntegerType::from_program_type(conversion.source_type()))
        .is_some_and(|format| format.format().bits() <= 64)
}

/// One checked unary transfer followed by ordered endpoint weakening.
pub(crate) struct FloatBoundWeakening {
    pub(crate) intermediate: Proposition,
    pub(crate) format: KernelFloatType,
    pub(crate) actual_endpoint: u64,
    pub(crate) requested_endpoint: u64,
    pub(crate) lower: bool,
    pub(crate) intermediate_strict: bool,
    pub(crate) endpoint_strict: bool,
}

/// Weaken an ordered endpoint on the same retained floating-point operand.
pub(crate) fn same_float_bound_weakening(
    premise: &Proposition,
    goal: &Proposition,
) -> Option<(FloatBoundWeakening, bool)> {
    let source = float_bound(premise)?;
    let goal = float_bound(goal)?;
    if source.lower != goal.lower || !same_float_operand(source.operand, goal.operand) {
        return None;
    }
    Some((
        FloatBoundWeakening::new(&goal, source.endpoint, source.strict)?,
        source.strict,
    ))
}

pub(crate) fn exact_float_bound_transfer(
    premise: &Proposition,
    goal: &Proposition,
) -> Option<FloatBoundWeakening> {
    let source = float_bound(premise)?;
    let bound = float_bound(goal)?;
    let (operand, operation @ (FloatBoundOperation::Negate | FloatBoundOperation::Widen)) =
        float_bound_operation(bound.operand)?
    else {
        return None;
    };
    if !same_float_operand(source.operand, operand) || !float_bound_weakens(premise, goal) {
        return None;
    }
    let (endpoint, strict) = operation.apply(bound.format, source.endpoint, source.strict);
    FloatBoundWeakening::from_goal(goal, endpoint, strict)
}

/// Narrowing rounds the bound at float32 precision and can merge distinct
/// input values, so the transported comparison is always non-strict.
pub(crate) fn float_narrow_bound_weakening(
    premise: &Proposition,
    goal: &Proposition,
) -> Option<(FloatBoundWeakening, bool)> {
    let source = float_bound(premise)?;
    let bound = float_bound(goal)?;
    let operand = bound.operand.narrowed_float64()?;
    if source.lower != bound.lower || !same_float_operand(source.operand, operand) {
        return None;
    }
    let (endpoint, strict) =
        FloatBoundOperation::Narrow.apply(bound.format, source.endpoint, source.strict);
    Some((
        FloatBoundWeakening::from_goal(goal, endpoint, strict)?,
        source.strict,
    ))
}

impl FloatBoundWeakening {
    pub(crate) fn from_goal(goal: &Proposition, endpoint: u64, strict: bool) -> Option<Self> {
        Self::new(&float_bound(goal)?, endpoint, strict)
    }

    fn new(bound: &FloatBound<'_>, endpoint: u64, strict: bool) -> Option<Self> {
        if !float_endpoint_establishes(bound, endpoint, strict) {
            return None;
        }
        let endpoint_strict = bound.strict && float_endpoint_establishes(bound, endpoint, false);
        let intermediate_strict = bound.strict && !endpoint_strict;
        Some(Self {
            intermediate: float_bound_proposition(
                bound.format,
                bound.operand,
                endpoint,
                bound.lower,
                intermediate_strict,
            )?,
            format: bound.format,
            actual_endpoint: endpoint,
            requested_endpoint: bound.endpoint,
            lower: bound.lower,
            intermediate_strict,
            endpoint_strict,
        })
    }
}

fn same_float_operand(left: FloatOperandView<'_>, right: FloatOperandView<'_>) -> bool {
    if left.format() != right.format() {
        return false;
    }
    if let (FloatOperandView::Shared(left), FloatOperandView::Shared(right)) = (left, right)
        && left == right
    {
        return true;
    }
    let equal = match (float_certificate_leaf(left), float_certificate_leaf(right)) {
        (Some(left), Some(right)) => {
            left.payload().is_some_and(charge_payload)
                && right.payload().is_some_and(charge_payload)
                && left.equal(&right)
        }
        _ => left
            .old_form()
            .zip(right.old_form())
            .is_some_and(|(left, right)| bitvector_equal(left, right)),
    };
    if equal {
        return true;
    }
    // The fact buckets can supply a native spelling of a compound operand.
    // Retain that explicit syntax, so comparing it with a retained goal
    // does not export the goal's DAG.
    let mut import = crate::kernel::KernelTermImport::default();
    let mut retain = |operand| match operand {
        FloatOperandView::Native(format, term) => import.float(format, term),
        FloatOperandView::Shared(term) => term.clone(),
    };
    retain(left) == retain(right)
}

fn float_endpoint_establishes(
    goal: &FloatBound<'_>,
    premise_endpoint: u64,
    premise_strict: bool,
) -> bool {
    let (low, high) = if goal.lower {
        (goal.endpoint, premise_endpoint)
    } else {
        (premise_endpoint, goal.endpoint)
    };
    let operator = if premise_strict || !goal.strict {
        ComparisonOperator::LessEqual
    } else {
        ComparisonOperator::LessThan
    };
    float_endpoint_compare(goal.format, low, high, operator)
}

fn float_endpoint_compare(
    format: KernelFloatType,
    low: u64,
    high: u64,
    operator: ComparisonOperator,
) -> bool {
    format.compare_bits(low, high, operator)
}

fn float_infinity(format: KernelFloatType) -> u64 {
    match format {
        KernelFloatType::Float32 => 0x7f80_0000,
        KernelFloatType::Float64 => 0x7ff0_0000_0000_0000,
    }
}

fn positive_finite_float(format: KernelFloatType, endpoint: u64) -> bool {
    endpoint > 0 && endpoint < float_infinity(format)
}

fn zero_product_operand<'a>(
    operator: crate::kernel::FloatBinaryOperator,
    operands: [FloatOperandView<'a>; 2],
) -> Option<FloatOperandView<'a>> {
    if operator != crate::kernel::FloatBinaryOperator::Multiply {
        return None;
    }
    let sign = float_sign_bit(operands[0].format());
    [(operands[0], operands[1]), (operands[1], operands[0])]
        .into_iter()
        .find_map(|(operand, zero)| (zero.literal_bits()? & !sign == 0).then_some(operand))
}

/// Zero times a finite value is a signed zero, which compares equal to
/// either zero. A finite premise excludes the NaN and infinity cases.
pub(crate) fn float_zero_product_premise(goal: &Proposition) -> Option<Proposition> {
    let bound = float_bound(goal)?;
    let (operator, operands) = bound.operand.binary()?;
    let operand = zero_product_operand(operator, operands)?;
    if !float_endpoint_establishes(&bound, 0, false) {
        return None;
    }
    finite_float_requirement(bound.format, retained_float(operand))
}

fn retained_float(operand: FloatOperandView<'_>) -> crate::kernel::KernelTerm {
    match operand {
        FloatOperandView::Native(format, term) => {
            crate::kernel::KernelTermImport::default().float(format, term)
        }
        FloatOperandView::Shared(term) => term.clone(),
    }
}

fn finite_float_requirement(
    format: KernelFloatType,
    operand: crate::kernel::KernelTerm,
) -> Option<Proposition> {
    let condition =
        crate::kernel::KernelTerm::float_classify(format, FloatClassification::Finite, operand)
            .ok()?;
    Some(Proposition::condition_is(
        crate::kernel::StoredConditionTerm::from_root(condition)?,
        true,
    ))
}

fn float_finiteness_operand(goal: &Proposition) -> Option<FloatOperandView<'_>> {
    let Proposition::ConditionIs(condition, true) = goal else {
        return None;
    };
    let crate::kernel::FloatCondition::Classification {
        classification: FloatClassification::Finite,
        value: operand,
    } = condition.operand_view().float_predicate()?
    else {
        return None;
    };
    Some(operand)
}

pub(crate) fn finite_integer_conversion(goal: &Proposition) -> bool {
    float_finiteness_operand(goal)
        .and_then(|operand| operand.conversion())
        .and_then(|conversion| MachineIntegerType::from_program_type(conversion.source_type()))
        .is_some_and(|format| format.format().bits() <= 64)
}

/// One sign flip or exact widening preserves finiteness.
pub(crate) fn float_finiteness_source(goal: &Proposition) -> Option<Proposition> {
    let operand = float_finiteness_operand(goal)?;
    let source = operand.negate().or_else(|| operand.widened_float32())?;
    finite_float_requirement(source.format(), retained_float(source))
}

/// Ordered strict bounds inside both infinities exclude NaNs and infinities.
pub(crate) fn float_finiteness_bounds(goal: &Proposition) -> Option<[Proposition; 2]> {
    let operand = float_finiteness_operand(goal)?;
    let format = operand.format();
    let infinity = float_infinity(format);
    Some([
        float_bound_proposition(
            format,
            operand,
            infinity | float_sign_bit(format),
            true,
            true,
        )?,
        float_bound_proposition(format, operand, infinity, false, true)?,
    ])
}

/// The largest finite endpoints give an inclusive interval for finiteness.
pub(crate) fn float_finite_interval(
    goal: &Proposition,
) -> Option<(KernelFloatType, [Proposition; 2])> {
    let operand = float_finiteness_operand(goal)?;
    let format = operand.format();
    let maximum = float_infinity(format) - 1;
    Some((
        format,
        [
            float_bound_proposition(
                format,
                operand,
                maximum | float_sign_bit(format),
                true,
                false,
            )?,
            float_bound_proposition(format, operand, maximum, false, false)?,
        ],
    ))
}

/// Finite self-subtraction gives zero. Finite, nonzero self-division gives
/// one, including when the shared operand is subnormal.
pub(super) fn float_self_operation_bounds(
    goal: &Proposition,
) -> Option<(Proposition, Option<Proposition>)> {
    use crate::kernel::FloatBinaryOperator::{Divide, Subtract};
    let bound = float_bound(goal)?;
    let (operator, [left, right]) = bound.operand.binary()?;
    let endpoint = match (operator, bound.format) {
        (Subtract, _) => 0,
        (Divide, KernelFloatType::Float32) => u64::from(1f32.to_bits()),
        (Divide, KernelFloatType::Float64) => 1f64.to_bits(),
        _ => return None,
    };
    if !float_endpoint_establishes(&bound, endpoint, false) || !same_float_operand(left, right) {
        return None;
    }
    let operand = retained_float(left);
    let finite = finite_float_requirement(bound.format, operand.clone())?;
    let nonzero = if operator == Divide {
        let zero = match bound.format {
            KernelFloatType::Float32 => OldMachineTerm::constant(0),
            KernelFloatType::Float64 => OldMachineTerm::uint64_constant(0),
        };
        let zero = crate::kernel::KernelTermImport::default().float(bound.format, &zero);
        let condition = crate::kernel::KernelTerm::float_compare(
            bound.format,
            ComparisonOperator::Equal,
            [operand, zero],
        )
        .ok()?;
        Some(Proposition::condition_is(
            crate::kernel::StoredConditionTerm::from_root(condition)?,
            false,
        ))
    } else {
        None
    };
    Some((finite, nonzero))
}

/// Ordered sums and differences, products and quotients over finite
/// operand ranges, and zero products of finite operands.
pub(crate) struct FloatPairBound<'a> {
    goal: FloatBound<'a>,
    operator: crate::kernel::FloatBinaryOperator,
    operands: [FloatOperandView<'a>; 2],
    zero_product: bool,
    square: bool,
}

impl<'a> FloatPairBound<'a> {
    pub(crate) fn new(goal: &'a Proposition) -> Option<Self> {
        let goal = float_bound(goal)?;
        let (operator, operands) = goal.operand.binary()?;
        let zero = zero_product_operand(operator, operands);
        if zero.is_none()
            && operands
                .iter()
                .any(|operand| operand.literal_bits().is_some())
        {
            return None;
        }
        Some(Self {
            square: operator == crate::kernel::FloatBinaryOperator::Multiply
                && zero.is_none()
                && same_float_operand(operands[0], operands[1]),
            goal,
            operator,
            operands: zero.map_or(operands, |operand| [operand; 2]),
            zero_product: zero.is_some(),
        })
    }

    pub(crate) fn premise_count(&self) -> usize {
        use crate::kernel::FloatBinaryOperator::*;
        if self.zero_product || matches!(self.operator, Add | Subtract) {
            2
        } else {
            4
        }
    }

    pub(crate) fn is_square(&self) -> bool {
        self.square
    }

    fn lower_operand_bound(&self, index: usize) -> bool {
        use crate::kernel::FloatBinaryOperator::*;
        if self.zero_product {
            return index == 0;
        }
        match self.operator {
            Add => self.goal.lower,
            Subtract => self.goal.lower != (index == 1),
            Multiply | Divide => index < 2,
        }
    }

    pub(crate) fn operand_endpoint(&self, index: usize, premise: &Proposition) -> Option<u64> {
        let premise = float_bound(premise)?;
        let finite = |bits| bits & !float_sign_bit(premise.format) < float_infinity(premise.format);
        if !finite(premise.endpoint)
            || premise.format != self.goal.format
            || premise.lower != self.lower_operand_bound(index)
            || !same_float_operand(premise.operand, self.operands[index % 2])
        {
            return None;
        }
        Some(premise.finite_inclusive_endpoint())
    }

    pub(crate) fn stronger_endpoint(&self, index: usize, candidate: u64, previous: u64) -> bool {
        let operator = if self.lower_operand_bound(index) {
            ComparisonOperator::GreaterThan
        } else {
            ComparisonOperator::LessThan
        };
        float_endpoint_compare(self.goal.format, candidate, previous, operator)
    }

    fn check(&self, premises: &[Proposition]) -> bool {
        if !matches!(premises.len(), 2 | 4) || premises.len() > self.premise_count() {
            return false;
        }
        self.check_endpoints(premises, premises.len())
            || (self.square && premises.len() == 2 && self.check_endpoints(premises, 4))
    }

    fn check_endpoints(&self, premises: &[Proposition], count: usize) -> bool {
        let mut endpoints = [0; 4];
        for (index, endpoint) in endpoints.iter_mut().enumerate().take(count) {
            let Some(bound) = premises
                .iter()
                .filter_map(|premise| self.operand_endpoint(index, premise))
                .reduce(|a, b| {
                    if self.stronger_endpoint(index, b, a) {
                        b
                    } else {
                        a
                    }
                })
            else {
                return false;
            };
            *endpoint = bound;
        }
        self.established_by(&endpoints[..count])
    }

    pub(crate) fn established_by(&self, endpoints: &[u64]) -> bool {
        use crate::kernel::FloatBinaryOperator::*;
        let format = self.goal.format;
        let check = |left, right| {
            let endpoint =
                crate::kernel::primitives::float_binary_bits_at(format, left, right, self.operator);
            float_endpoint_establishes(&self.goal, endpoint, false)
        };
        match endpoints {
            [_, _] if self.zero_product => float_endpoint_establishes(&self.goal, 0, false),
            [left, right] if matches!(self.operator, Add | Subtract) => check(*left, *right),
            [left, right] if self.operator == Multiply && self.goal.lower => {
                positive_finite_float(format, *left)
                    && positive_finite_float(format, *right)
                    && check(*left, *right)
            }
            [low, _, high, _] if self.square => {
                // Both slots denote the same value. The square takes its
                // extrema at the ends of the interval or at zero.
                let le = |a, b| float_endpoint_compare(format, a, b, ComparisonOperator::LessEqual);
                check(*low, *low)
                    && check(*high, *high)
                    && (!self.goal.lower || !le(*low, 0) || !le(0, *high) || check(0, 0))
            }
            [left_low, right_low, left_high, right_high]
                if matches!(self.operator, Multiply | Divide) =>
            {
                // Finite ordered bounds exclude NaNs and infinities. On a
                // divisor interval entirely on either side of zero, the real
                // quotient, like the product, takes its extrema at corners.
                let less =
                    |a, b| float_endpoint_compare(format, a, b, ComparisonOperator::LessThan);
                if self.operator == Divide && !less(0, *right_low) && !less(*right_high, 0) {
                    return false;
                }
                [*left_low, *left_high].into_iter().all(|left| {
                    [*right_low, *right_high]
                        .into_iter()
                        .all(|right| check(left, right))
                })
            }
            _ => false,
        }
    }
}

/// Plan the exact rounded endpoint from two selected finite ordered bounds.
/// The ordinary addition and subtraction laws take non-strict comparisons.
pub(crate) fn float_pair_bound_weakening(
    goal: &Proposition,
    bounds: &[Proposition; 2],
) -> Option<(FloatBoundWeakening, bool, [Option<Proposition>; 2])> {
    use crate::kernel::FloatBinaryOperator::{Add, Subtract};
    let pair = FloatPairBound::new(goal)?;
    if !matches!(pair.operator, Add | Subtract) {
        return None;
    }
    let adjacent = [
        pair.operand_endpoint(0, &bounds[0])?,
        pair.operand_endpoint(1, &bounds[1])?,
    ];
    let [first, second] = bounds.each_ref().map(float_bound);
    let [first, second] = [first?, second?];
    let original = [first.endpoint, second.endpoint];
    let plan_at = |[left, right]: [u64; 2]| {
        let endpoint = crate::kernel::primitives::float_binary_bits_at(
            pair.goal.format,
            left,
            right,
            pair.operator,
        );
        FloatBoundWeakening::from_goal(goal, endpoint, false)
    };
    let subtract = pair.operator == Subtract;
    if let Some(plan) = plan_at(original) {
        return Some((plan, subtract, [None, None]));
    }
    let plan = plan_at(adjacent)?;
    let tightened = |bound: FloatBound<'_>, endpoint: u64| {
        (endpoint != bound.endpoint)
            .then(|| {
                float_bound_proposition(bound.format, bound.operand, endpoint, bound.lower, false)
            })
            .flatten()
    };
    Some((
        plan,
        subtract,
        [
            tightened(first, adjacent[0]),
            tightened(second, adjacent[1]),
        ],
    ))
}

pub(crate) enum FloatLiteralSumOperation {
    Add,
    AddAtInfinity,
    Subtract,
    SubtractAtInfinity,
}

/// An addition or subtraction law can use reflexive order for a literal operand.
pub(crate) fn float_literal_sum_or_difference_bound(
    source: &Proposition,
    goal: &Proposition,
) -> Option<(FloatBoundWeakening, u64, bool, FloatLiteralSumOperation)> {
    use crate::kernel::FloatBinaryOperator::{Add, Subtract};
    let input = float_bound(source)?;
    let result = float_bound(goal)?;
    let (operand, operation) = float_literal_operation(result.operand)?;
    let FloatBoundOperation::Binary {
        operator: operator @ (Add | Subtract),
        literal,
        literal_on_left,
        ..
    } = operation
    else {
        return None;
    };
    if !same_float_operand(input.operand, operand) || !float_bound_weakens(source, goal) {
        return None;
    }
    let infinite = input.endpoint & !float_sign_bit(input.format) == float_infinity(input.format);
    let law = match (operator == Subtract, infinite) {
        (false, false) => FloatLiteralSumOperation::Add,
        (false, true) => FloatLiteralSumOperation::AddAtInfinity,
        (true, false) => FloatLiteralSumOperation::Subtract,
        (true, true) => FloatLiteralSumOperation::SubtractAtInfinity,
    };
    let (endpoint, strict) = operation.apply(result.format, input.endpoint, false);
    Some((
        FloatBoundWeakening::from_goal(goal, endpoint, strict)?,
        literal,
        literal_on_left,
        law,
    ))
}

/// A selected finite interval establishes the operand classification needed
/// by the exact zero-product bridge.
pub(crate) fn float_zero_product_from_bounds(
    goal: &Proposition,
    [first, second]: &[Proposition; 2],
) -> Option<(KernelFloatType, Proposition)> {
    let pair = FloatPairBound::new(goal)?;
    if !pair.zero_product {
        return None;
    }
    pair.operand_endpoint(0, first)?;
    pair.operand_endpoint(1, second)?;
    Some((pair.goal.format, float_zero_product_premise(goal)?))
}

/// A finite square is bounded below by zero and above by the larger rounded
/// endpoint square.
pub(crate) fn float_square_bound(
    goal: &Proposition,
    [first, second]: &[Proposition; 2],
) -> Option<(FloatBoundWeakening, u64)> {
    use crate::kernel::FloatBinaryOperator::Multiply;
    let pair = FloatPairBound::new(goal)?;
    if !pair.square {
        return None;
    }
    let format = pair.goal.format;
    let square =
        |bits| crate::kernel::primitives::float_binary_bits_at(format, bits, bits, Multiply);
    let low = square(pair.operand_endpoint(0, first)?);
    let high = square(pair.operand_endpoint(2, second)?);
    let upper = if float_endpoint_compare(format, low, high, ComparisonOperator::LessThan) {
        high
    } else {
        low
    };
    let endpoint = if pair.goal.lower { 0 } else { upper };
    Some((
        FloatBoundWeakening::from_goal(goal, endpoint, false)?,
        upper,
    ))
}

/// The positive product's two lower bounds suffice even without upper bounds.
pub(crate) fn float_positive_product_bound(
    goal: &Proposition,
    [first, second]: &[Proposition; 2],
) -> Option<FloatBoundWeakening> {
    use crate::kernel::FloatBinaryOperator::Multiply;
    let pair = FloatPairBound::new(goal)?;
    if pair.operator != Multiply || pair.zero_product {
        return None;
    }
    let endpoints = [
        pair.operand_endpoint(0, first)?,
        pair.operand_endpoint(1, second)?,
    ];
    if !pair.established_by(&endpoints) {
        return None;
    }
    let [left, right] = endpoints;
    let endpoint =
        crate::kernel::primitives::float_binary_bits_at(pair.goal.format, left, right, Multiply);
    FloatBoundWeakening::from_goal(goal, endpoint, false)
}

/// Select the tight rounded endpoint from a product or quotient rectangle.
/// The proof cites all four operand bounds and each rounded corner order.
pub(crate) fn float_corner_bound_weakening(
    goal: &Proposition,
    bounds: &[Proposition; 4],
) -> Option<(FloatBoundWeakening, crate::kernel::FloatBinaryOperator)> {
    use crate::kernel::FloatBinaryOperator::{Divide, Multiply};
    let pair = FloatPairBound::new(goal)?;
    let operator = pair.operator;
    if !matches!(operator, Multiply | Divide) || pair.zero_product {
        return None;
    }
    let mut endpoints = [0; 4];
    for (index, (endpoint, bound)) in endpoints.iter_mut().zip(bounds).enumerate() {
        *endpoint = pair.operand_endpoint(index, bound)?;
    }
    if !pair.established_by(&endpoints) {
        return None;
    }
    let [left_low, right_low, left_high, right_high] = endpoints;
    let format = pair.goal.format;
    let order = if pair.goal.lower {
        ComparisonOperator::LessThan
    } else {
        ComparisonOperator::GreaterThan
    };
    let endpoint = [left_low, left_high]
        .into_iter()
        .flat_map(|left| {
            [right_low, right_high]
                .into_iter()
                .map(move |right| (left, right))
        })
        .map(|(left, right)| {
            crate::kernel::primitives::float_binary_bits_at(format, left, right, operator)
        })
        .reduce(|best, candidate| {
            if float_endpoint_compare(format, candidate, best, order) {
                candidate
            } else {
                best
            }
        })?;
    Some((
        FloatBoundWeakening::from_goal(goal, endpoint, false)?,
        operator,
    ))
}

pub(crate) enum FloatScaleOperation {
    MultiplyLeft,
    MultiplyRight,
    MultiplyNegativeLeft,
    MultiplyNegativeRight,
    DividePositive,
    DivideNegative,
}

/// Rounded division or multiplication by a nonzero finite literal.
pub(crate) fn float_scale_bound_weakening(
    source: &Proposition,
    goal: &Proposition,
) -> Option<(FloatBoundWeakening, u64, FloatScaleOperation)> {
    let input = float_bound(source)?;
    let result = float_bound(goal)?;
    let (_, operation) = float_literal_operation(result.operand)?;
    let FloatBoundOperation::Binary {
        operator,
        literal,
        literal_on_left,
        increasing,
    } = operation
    else {
        return None;
    };
    use crate::kernel::FloatBinaryOperator::{Divide, Multiply};
    let scale = match (operator, literal_on_left, increasing) {
        (Multiply, true, true) => FloatScaleOperation::MultiplyLeft,
        (Multiply, false, true) => FloatScaleOperation::MultiplyRight,
        (Multiply, true, false) => FloatScaleOperation::MultiplyNegativeLeft,
        (Multiply, false, false) => FloatScaleOperation::MultiplyNegativeRight,
        (Divide, false, true) => FloatScaleOperation::DividePositive,
        (Divide, false, false) => FloatScaleOperation::DivideNegative,
        _ => return None,
    };
    if !float_bound_weakens(source, goal) {
        return None;
    }
    let (endpoint, strict) = operation.apply(result.format, input.endpoint, false);
    Some((
        FloatBoundWeakening::from_goal(goal, endpoint, strict)?,
        literal,
        scale,
    ))
}

/// Planning only. Pick a suffix that starts at the selected bound and
/// carry its endpoint through each operation at that operation's precision.
pub(crate) fn float_bound_chain(
    premise: &Proposition,
    goal: &Proposition,
) -> Option<Vec<Proposition>> {
    let source = float_bound(premise)?;
    let goal = float_bound(goal)?;
    let mut steps = Vec::new();
    let mut operand = goal.operand;
    let mut lower = goal.lower;
    loop {
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return None;
        }
        let (input, operation) = float_bound_operation(operand)?;
        steps.push((operand, operation, lower));
        operand = input;
        lower = lower == operation.increasing();
        if operand.format() == source.format
            && lower == source.lower
            && same_float_operand(source.operand, operand)
        {
            break;
        }
    }
    if steps.len() < 2 {
        return None;
    }
    let (mut endpoint, mut strict) = (source.endpoint, source.strict);
    let mut bounds = vec![premise.clone()];
    let intermediate_count = steps.len() - 1;
    for (index, (operand, operation, lower)) in steps.into_iter().rev().enumerate() {
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return None;
        }
        let format = operand.format();
        (endpoint, strict) = operation.apply(format, endpoint, strict);
        if index < intermediate_count {
            bounds.push(float_bound_proposition(
                format, operand, endpoint, lower, strict,
            )?);
        }
    }
    float_endpoint_establishes(&goal, endpoint, strict).then_some(bounds)
}

fn float_reflexive(finite: &Proposition, result: &Proposition) -> bool {
    let Some(finite) = float_finiteness_operand(finite) else {
        return false;
    };
    let Some((format, [left, right])) = finite_float_comparison(result) else {
        return false;
    };
    if finite.format() != format {
        return false;
    }
    let Some(finite_size) = charged_float_payload(finite) else {
        return false;
    };
    let Some(left_size) = charged_float_payload(left) else {
        return false;
    };
    let Some(right_size) = charged_float_payload(right) else {
        return false;
    };
    charge_payload(left_size)
        && charge_payload(right_size)
        && float_operand_equal_after_payload_check(left, right)
        && charge_payload(left_size)
        && charge_payload(finite_size)
        && float_operand_equal_after_payload_check(left, finite)
}

fn float_certificate_leaf(
    value: FloatOperandView<'_>,
) -> Option<operand_identity::PointerLeaf<'_>> {
    use crate::kernel::KernelTermNode;
    use operand_identity::PointerLeaf;
    match value {
        FloatOperandView::Shared(term) => match term.node() {
            KernelTermNode::FloatLiteral { carrier, bits } => {
                Some(PointerLeaf::Literal(*carrier, *bits))
            }
            KernelTermNode::Variable(variable) => Some(PointerLeaf::Variable(variable)),
            KernelTermNode::FloatRead(read) => {
                let (point, address) = read.parts();
                // A read without a named point still needs the compatibility
                // path which selects its version before comparing it.
                point.read_version_id()?;
                let address = address.borrow_written_address()?;
                Some(PointerLeaf::Read(
                    point,
                    address,
                    value.format().load_kind(),
                ))
            }
            _ => None,
        },
        FloatOperandView::Native(
            _,
            word @ (OldMachineTerm::RetainedLiteral(_)
            | OldMachineTerm::RetainedVariable(_)
            | OldMachineTerm::MemoryLoad(..)),
        ) => operand_identity::pointer_leaf(View::Old(word)),
        FloatOperandView::Native(..) => None,
    }
}

// Count written occurrences, even when operands share one retained node.
fn charged_float_payload(operand: FloatOperandView<'_>) -> Option<usize> {
    let mut pending = vec![operand];
    let mut size = 0usize;
    while let Some(value) = pending.pop() {
        let weight = if let Some((_, [left, right])) = value.binary() {
            pending.extend([right, left]);
            1
        } else if let Some(child) = value.negate() {
            pending.push(child);
            1
        } else if value.is_call() {
            return None;
        } else if let Some(leaf) = float_certificate_leaf(value) {
            leaf.payload()?
        } else {
            bitvector_payload(value.written_operand()?)?
        };
        size = size.checked_add(weight)?;
        if size > MAX_TERM_PAYLOAD {
            return None;
        }
    }
    charge_payload(size).then_some(size)
}

fn float_operand_equal_after_payload_check(
    left: FloatOperandView<'_>,
    right: FloatOperandView<'_>,
) -> bool {
    let mut pending = vec![(left, right)];
    while let Some((left, right)) = pending.pop() {
        if let (Some((a, [al, ar])), Some((b, [bl, br]))) = (left.binary(), right.binary()) {
            if a != b || left.format() != right.format() {
                return false;
            }
            pending.extend([(al, bl), (ar, br)]);
        } else if let (Some(a), Some(b)) =
            (float_certificate_leaf(left), float_certificate_leaf(right))
        {
            if !a.equal(&b) {
                return false;
            }
        } else {
            let Some((left, right)) = left.written_operand().zip(right.written_operand()) else {
                return false;
            };
            if !legacy_bitvector_equal_after_payload_check(left, right) {
                return false;
            }
        }
    }
    true
}

/// Extract the operands when the comparison has the polarity it would have
/// on equal finite operands.
fn finite_float_comparison(
    result: &Proposition,
) -> Option<(KernelFloatType, [FloatOperandView<'_>; 2])> {
    let Proposition::ConditionIs(condition, expected) = result else {
        return None;
    };
    let crate::kernel::FloatCondition::Comparison {
        operator,
        left,
        right,
    } = condition.operand_view().float_predicate()?
    else {
        return None;
    };
    let reflexive = matches!(
        operator,
        ComparisonOperator::Equal
            | ComparisonOperator::LessEqual
            | ComparisonOperator::GreaterEqual
    );
    (*expected == reflexive).then_some((left.format(), [left, right]))
}

pub(super) fn finite_float_reflexivity_premise(result: &Proposition) -> Option<Proposition> {
    let (format, [operand, other]) = finite_float_comparison(result)?;
    if !operand.same_written_operand(other) {
        return None;
    }
    // This planner folds the written scalar expression, including selected
    // conditional arms. Symbolic operands retain the producer of the comparison.
    if let Some(bits) = operand.constant_bits() {
        let finite = format.classify_bits(bits, FloatClassification::Finite);
        return Some(Proposition::condition_is(
            crate::kernel::StoredConditionTerm::constant(finite),
            true,
        ));
    }
    finite_float_requirement(format, operand.retained_operand())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signed_addition_bounds_checks_each_intermediate_and_both_citations() {
        use crate::kernel::{StoredConditionTerm, Variable, VerificationSession};
        let _session = VerificationSession::enter();
        let x = OldMachineTerm::var(Variable(895021));
        let y = OldMachineTerm::var(Variable(895022));
        let number = |value: i32| OldMachineTerm::constant(value as u32);
        let add = |left, right| {
            OldMachineTerm::written_binary(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                left,
                right,
            )
        };
        let le = |left, right| {
            Proposition::condition_is(StoredConditionTerm::signed_less_equal(left, right), true)
        };

        let sum = add(add(x.clone(), number(4)), number(-2));
        let goal = le(sum.clone(), number(12));
        let lower = le(number(0), x.clone());
        let upper = le(x.clone(), number(10));
        assert!(checks_signed_addition_bounds(
            &goal,
            &[upper.clone(), lower.clone()]
        ));
        assert!(!checks_signed_addition_bounds(
            &goal,
            std::slice::from_ref(&upper)
        ));
        assert!(!checks_signed_addition_bounds(
            &goal,
            &[lower.clone(), le(y, number(10))],
        ));
        assert!(!checks_signed_addition_bounds(
            &le(sum, number(11)),
            &[lower, upper],
        ));

        // The final range fits; the first sum might overflow.
        let cancellation = add(add(x.clone(), number(1)), number(-1));
        assert!(!checks_signed_addition_bounds(
            &le(cancellation, number(i32::MAX)),
            &[le(number(0), x.clone()), le(x, number(i32::MAX))],
        ));
    }

    #[test]
    fn float_certificates_borrow_selected_reads_and_keep_native_parity() {
        use crate::kernel::{
            KernelTerm, KernelTermExport, LoadKind, ProgramPoint, StoredConditionTerm,
            SymbolicMemory, Variable, VerificationSession, intern_memory,
        };

        let _session = VerificationSession::enter();
        let memory = intern_memory(SymbolicMemory::new());
        let point = ProgramPoint::starting_at(memory.memory());
        let cell = Address::symbolic(Variable(895024));
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let kind = format.load_kind();
            let neighbour = cell.with_offset(AddressOffset::constant(8));
            let exact = point.clone().for_exact_read();
            let indexed = point.clone().for_indexed_cell_read();
            let make = |point, address: &Address| {
                KernelTerm::float_read(format, point, address.shared().clone())
            };
            let selected = make(exact.clone(), &cell);
            let alternate = make(indexed.clone(), &cell);
            let adjacent = make(exact.clone(), &neighbour);
            let native = OldMachineTerm::read_named(exact.clone(), Box::new(cell.clone()), kind);
            let other_kind =
                OldMachineTerm::read_named(exact, Box::new(cell.clone()), LoadKind::Int32);
            let alternative = OldMachineTerm::read_named(indexed, Box::new(cell.clone()), kind);
            let before = KernelTermExport::float_export_count();
            let same = FloatOperandView::Shared(&selected);
            let old = FloatOperandView::Native(format, &native);
            assert!(same_float_operand(same, old));
            assert!(same_float_operand(old, same));
            assert!(!same_float_operand(
                FloatOperandView::Shared(&adjacent),
                old
            ));
            assert!(!same_float_operand(
                same,
                FloatOperandView::Native(format, &other_kind)
            ));
            assert_eq!(
                float_operand_equal_after_payload_check(same, FloatOperandView::Shared(&alternate)),
                bitvector_equal(&native, &alternative),
            );

            let finite = finite_float_requirement(format, selected.clone()).unwrap();
            let equal = |right: &KernelTerm| {
                Proposition::condition_is(
                    StoredConditionTerm::from_root(
                        KernelTerm::float_compare(
                            format,
                            ComparisonOperator::Equal,
                            [selected.clone(), right.clone()],
                        )
                        .unwrap(),
                    )
                    .unwrap(),
                    true,
                )
            };
            assert!(float_reflexive(&finite, &equal(&selected)));
            assert!(!float_reflexive(&finite, &equal(&adjacent)));
            for read in [&selected, &alternate, &adjacent] {
                assert!(!read.has_cached_machine_leaf());
            }
            assert_eq!(KernelTermExport::float_export_count(), before);
        }
    }

    #[test]
    fn finite_float_replay_borrows_bounded_binary_operands() {
        use crate::kernel::{
            FloatBinaryOperator, KernelTerm, KernelTermExport, KernelType, StoredConditionTerm,
            Variable, VerificationSession,
        };
        let _session = VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let variable =
                KernelTerm::variable(KernelType::Program(format.program_type()), Variable(895023));
            let literal = format.literal_from_bits(0);
            let binary = |operator, left, right| {
                KernelTerm::float_binary(format, operator, [left, right]).unwrap()
            };
            let add = |left, right| binary(FloatBinaryOperator::Add, left, right);
            let first = add(variable.clone(), literal.clone());
            let other = add(literal.clone(), variable.clone());
            let finite =
                |operand: &KernelTerm| finite_float_requirement(format, operand.clone()).unwrap();
            let equality = |left: &KernelTerm, right: &KernelTerm| {
                Proposition::condition_is(
                    StoredConditionTerm::from_root(
                        KernelTerm::float_compare(
                            format,
                            ComparisonOperator::Equal,
                            [left.clone(), right.clone()],
                        )
                        .unwrap(),
                    )
                    .unwrap(),
                    true,
                )
            };

            let before = KernelTermExport::float_export_count();
            assert!(float_reflexive(&finite(&first), &equality(&first, &first)));
            assert!(!float_reflexive(&finite(&first), &equality(&first, &other)));
            assert!(!float_reflexive(&finite(&other), &equality(&first, &first)));

            let mut deep = first.clone();
            for _ in 0..8 {
                deep = add(deep.clone(), deep);
            }
            assert!(!float_reflexive(&finite(&deep), &equality(&deep, &deep)));
            assert_eq!(KernelTermExport::float_export_count(), before);
            for term in [&first, &other, &deep, &variable, &literal] {
                assert!(!term.has_cached_machine_leaf());
            }

            let view = FloatOperandView::Shared(&first);
            let old = view.written_operand().unwrap();
            assert_eq!(charged_float_payload(view), bitvector_payload(old));
            assert!(float_operand_equal_after_payload_check(
                FloatOperandView::Native(format, old),
                view,
            ));
        }
    }

    #[test]
    fn finite_float_replay_requires_the_exact_bounded_operand_and_polarity() {
        use crate::kernel::{
            KernelTerm, KernelTermImport, KernelType, StoredConditionTerm, Variable,
            VerificationSession,
        };
        let _session = VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let value = KernelTermImport::for_exact_field_inputs().float(
                format,
                &OldMachineTerm::PureFunctionApplication {
                    name: "finite_float_operand".into(),
                    arguments: vec![OldMachineTerm::var(Variable(895019))],
                },
            );
            let other =
                KernelTerm::variable(KernelType::Program(format.program_type()), Variable(895020));
            let finite =
                |operand: &KernelTerm| finite_float_requirement(format, operand.clone()).unwrap();
            let compare = |op, left: &KernelTerm, right: &KernelTerm| {
                StoredConditionTerm::from_root(
                    KernelTerm::float_compare(format, op, [left.clone(), right.clone()]).unwrap(),
                )
                .unwrap()
            };
            let cited = finite(&value);
            for (op, truth) in [
                (ComparisonOperator::Equal, true),
                (ComparisonOperator::LessThan, false),
            ] {
                let field = compare(op, &value, &value);
                let goal = Proposition::condition_is(field.clone(), truth);
                for exported in [false, true] {
                    if exported {
                        field.export_float_predicate();
                    }
                    let Proposition::ConditionIs(required, true) =
                        finite_float_reflexivity_premise(&goal).unwrap()
                    else {
                        panic!("expected finiteness premise")
                    };
                    let Proposition::ConditionIs(expected, true) = &cited else {
                        unreachable!()
                    };
                    assert_eq!(required.root(), expected.root());
                    assert!(normalizes_selected(&goal, std::slice::from_ref(&cited)));
                    assert!(!normalizes_selected(&goal, &[finite(&other)]));
                    assert!(!normalizes_selected(
                        &Proposition::condition_is(field.clone(), !truth),
                        std::slice::from_ref(&cited)
                    ));
                }
            }
            // An identical application remains outside this certificate's scalar fragment.
            let call = KernelTerm::float_call(format, "unsupported_float_call".into(), vec![]);
            assert!(!normalizes_selected(
                &Proposition::condition_is(compare(ComparisonOperator::Equal, &call, &call), true),
                &[finite(&call)]
            ));
        }
    }

    #[test]
    fn shared_pointer_certificate_identity_preserves_payload_and_hash() {
        use crate::kernel::{
            KernelTerm, KernelTermExport, MachineOperandView as V, SharedMachineIntegerTerm as S,
            VerificationSession,
        };
        let _session = VerificationSession::enter();
        let x = OldMachineTerm::var(crate::kernel::Variable(1081201));
        let mut native = x.clone();
        let mut root = KernelTerm::retained_machine_operand(MachineIntegerType::Int32, V::Old(&x));
        for depth in 0..9 {
            let index = S::from_shared(MachineIntegerType::Int32, root.clone()).unwrap();
            let pointer = Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::int32_scaled(index.clone(), 4),
            );
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(
                pointer_index_payload(index.operand_view()),
                bitvector_payload(&native),
                "depth {depth}"
            );
            if bitvector_payload(&native).is_some() {
                assert_eq!(
                    word_view::hash_index(Word(index.operand_view())),
                    word_view::hash_index(Word(V::Old(&native)))
                );
            }
            let equal = address_offset_equal(&pointer.offset, &pointer.offset);
            assert_eq!(equal, bitvector_payload(&native).is_some());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            root = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [root.clone(), root],
            );
            native = OldMachineTerm::written_binary(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                native.clone(),
                native,
            );
        }
    }

    #[test]
    fn pointer_certificate_hashes_use_cold_read_coordinates_and_ordered_slots() {
        use crate::kernel::{
            KernelMemoryRead, KernelTerm, KernelTermExport, LoadKind, ProgramPoint, SymbolicMemory,
            Variable, intern_memory,
        };

        let _session = crate::kernel::VerificationSession::enter();
        let memory = intern_memory(SymbolicMemory::new());
        let point = ProgramPoint::starting_at(memory.memory());
        let address = Address::symbolic(Variable(188_558));
        let sibling = address.with_offset(AddressOffset::constant(4));
        let format = MachineIntegerType::Int32;
        let read = KernelMemoryRead::at(point.clone(), &address);
        let selected = read.scalar_operand(format, LoadKind::Int32);
        let other = KernelMemoryRead::at(point, &sibling).scalar_operand(format, LoadKind::Int32);
        let kind = read.scalar_operand(format, LoadKind::UInt32);
        let exports = KernelTermExport::machine_export_count();
        let selected_key = word_view::hash_index(Word(View::Shared(&selected))).unwrap();
        assert_ne!(
            word_view::hash_index(Word(View::Shared(&other))),
            Some(selected_key)
        );
        assert_ne!(
            word_view::hash_index(Word(View::Shared(&kind))),
            Some(selected_key)
        );
        let binary = |op, left, right| KernelTerm::machine_binary_shared(format, op, [left, right]);
        let left = binary(MachineBinaryOp::Subtract, selected.clone(), other.clone());
        let right = binary(MachineBinaryOp::Subtract, other.clone(), selected.clone());
        assert_ne!(
            word_view::hash_index(Word(View::Shared(&left))).unwrap(),
            word_view::hash_index(Word(View::Shared(&right))).unwrap(),
        );
        let unsupported = binary(MachineBinaryOp::Multiply, selected.clone(), other.clone());
        assert!(word_view::hash_index(Word(View::Shared(&unsupported))).is_none());
        assert!(!selected.has_cached_machine_leaf());
        assert!(!other.has_cached_machine_leaf());
        assert!(!kind.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        let written = read.written_scalar(LoadKind::Int32);
        assert_eq!(
            word_view::hash_index(Word(View::Old(&written))),
            Some(selected_key)
        );
    }

    #[test]
    fn pointer_index_equality_keeps_cold_reads_and_written_literal_rules() {
        use crate::kernel::{
            KernelMemoryRead, KernelTerm, KernelTermExport, LoadKind, ProgramPoint, SymbolicMemory,
            Variable, intern_memory,
        };

        let _session = crate::kernel::VerificationSession::enter();
        let memory = intern_memory(SymbolicMemory::new());
        let point = ProgramPoint::starting_at(memory.memory());
        let cell = Address::symbolic(Variable(188_572));
        let neighbour = cell.with_offset(AddressOffset::constant(4));
        let format = MachineIntegerType::Int32;
        let read = KernelMemoryRead::at(point.clone(), &cell);
        let selected = read.scalar_operand(format, LoadKind::Int32);
        let other = KernelMemoryRead::at(point, &neighbour).scalar_operand(format, LoadKind::Int32);
        let kind = read.scalar_operand(format, LoadKind::UInt32);
        let other_carrier = read.scalar_operand(MachineIntegerType::UInt32, LoadKind::Int32);
        let exports = KernelTermExport::machine_export_count();
        assert!(pointer_index_equal(
            View::Shared(&selected),
            View::Shared(&other_carrier)
        ));
        assert!(!pointer_index_equal(
            View::Shared(&selected),
            View::Shared(&other)
        ));
        assert!(!pointer_index_equal(
            View::Shared(&selected),
            View::Shared(&kind)
        ));
        assert!(!selected.has_cached_machine_leaf());
        assert!(!other.has_cached_machine_leaf());
        assert!(!kind.has_cached_machine_leaf());

        let signed = KernelTerm::machine_word(format, 1);
        let unsigned = KernelTerm::machine_word(MachineIntegerType::UInt32, 1);
        let wide = KernelTerm::machine_word(MachineIntegerType::UInt64, 1);
        assert!(pointer_index_equal(
            View::Shared(&signed),
            View::Shared(&unsigned)
        ));
        assert!(operand_identity::equal(
            View::Shared(&signed),
            View::Shared(&unsigned)
        ));
        assert!(!pointer_index_equal(
            View::Shared(&signed),
            View::Shared(&wide)
        ));
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        let written = read.written_scalar(LoadKind::Int32);
        assert!(pointer_index_equal(
            View::Shared(&selected),
            View::Old(&written)
        ));
    }

    fn adapted_signed_definedness_operands(
        proposition: &Proposition,
    ) -> Option<(
        SignedDefinedWidth,
        [std::borrow::Cow<'_, OldMachineTerm>; 2],
        bool,
    )> {
        let Proposition::ConditionIs(condition, false) = proposition else {
            return None;
        };
        let (format, op, operands) = condition.producer_view().overflow()?;
        let width = match format {
            MachineIntegerType::Int32 => SignedDefinedWidth::Int32,
            MachineIntegerType::Int64 => SignedDefinedWidth::Int64,
            _ => return None,
        };
        let subtract = match op {
            OverflowOperation::Add => false,
            OverflowOperation::Subtract => true,
            _ => return None,
        };
        Some((
            width,
            operands.map(|operand| operand.written_predicate_operand()),
            subtract,
        ))
    }

    #[test]
    fn signed_domain_keeps_shared_operands_in_written_order() {
        use crate::kernel::{
            KernelTermExport, KernelTermImport, MachineOperandView, StoredConditionTerm, Variable,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let term = OldMachineTerm::add(
            OldMachineTerm::var(Variable(986307)),
            OldMachineTerm::constant(2),
        );
        let left = KernelTermImport::default()
            .machine_arithmetic(format, &term)
            .unwrap();
        let right = KernelTermImport::default()
            .machine_arithmetic(format, &OldMachineTerm::constant(9))
            .unwrap();
        let sides = [&left, &right].map(MachineOperandView::Shared);
        let condition =
            StoredConditionTerm::written_overflow(format, OverflowOperation::Subtract, sides);
        let exports = KernelTermExport::machine_export_count();
        let goal = Proposition::condition_is(condition.clone(), false);

        let (width, actual, subtract) = signed_definedness_query(&goal).unwrap();
        assert_eq!(width, SignedDefinedWidth::Int32);
        assert!(subtract);
        for (actual, expected) in actual.iter().zip(sides) {
            assert_eq!(
                actual.operand_view().retain(format),
                expected.retain(format)
            );
        }

        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn signed_domain_query_views_match_interval_shapes() {
        use crate::kernel::machine_integer::definedness::{
            integer_bounds_of_definedness, interval_query_form,
        };
        let _session = crate::kernel::VerificationSession::enter();
        for format in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            for op in [
                OverflowOperation::Add,
                OverflowOperation::Subtract,
                OverflowOperation::Multiply,
                OverflowOperation::Divide,
            ] {
                use crate::kernel::{MachineOperandView, StoredConditionTerm};
                let left = OldMachineTerm::var(crate::kernel::Variable(986302));
                let right = match format {
                    MachineIntegerType::Int64 | MachineIntegerType::UInt64 => {
                        OldMachineTerm::int64_constant(1)
                    }
                    _ => OldMachineTerm::constant(1),
                };
                let written = Proposition::condition_is(
                    StoredConditionTerm::written_overflow(
                        format,
                        op,
                        [&left, &right].map(MachineOperandView::Old),
                    ),
                    false,
                );
                let mut forms = vec![written.clone()];
                let bounds = integer_bounds_of_definedness(&written);
                if let [a, b] = bounds.as_slice() {
                    forms.extend([
                        a.clone(),
                        Proposition::And(Box::new(a.clone()), Box::new(b.clone())),
                        Proposition::And(Box::new(b.clone()), Box::new(a.clone())),
                    ]);
                    forms.push(Proposition::And(
                        Box::new(Proposition::And(Box::new(a.clone()), Box::new(b.clone()))),
                        Box::new(written.clone()),
                    ));
                }
                for proposition in forms {
                    let adapted = interval_query_form(&proposition);
                    let expected = adapted_signed_definedness_operands(
                        adapted.as_ref().unwrap_or(&proposition),
                    );
                    let query = signed_definedness_query(&proposition);
                    assert_eq!(query.is_some(), expected.is_some());
                    if let (
                        Some((width, operands, subtract)),
                        Some((expected_width, expected_operands, expected_subtract)),
                    ) = (query, expected)
                    {
                        assert_eq!(width, expected_width);
                        assert_eq!(subtract, expected_subtract);
                        let ty = match width {
                            SignedDefinedWidth::Int32 => MachineIntegerType::Int32,
                            SignedDefinedWidth::Int64 => MachineIntegerType::Int64,
                        };
                        for (operand, expected) in operands.iter().zip(expected_operands) {
                            assert!(
                                operand.operand_view().retain(ty)
                                    == crate::kernel::SharedMachineIntegerTerm::intern(
                                        ty,
                                        expected.into_owned()
                                    )
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn constant_bound_views_preserve_native_comparison_polarity() {
        use crate::kernel::{MachineOperandView, Variable};
        for (format, width) in [
            (MachineIntegerType::Int32, SignedDefinedWidth::Int32),
            (MachineIntegerType::Int64, SignedDefinedWidth::Int64),
        ] {
            let term = OldMachineTerm::var(Variable(982601));
            for constant in [-5, 0, 7] {
                let literal = if format == MachineIntegerType::Int32 {
                    OldMachineTerm::constant(constant as u32)
                } else {
                    OldMachineTerm::int64_constant(constant)
                };
                for relation in [
                    CompareRelation::Equal,
                    CompareRelation::LessThan,
                    CompareRelation::LessEqual,
                    CompareRelation::GreaterThan,
                    CompareRelation::GreaterEqual,
                ] {
                    for reverse in [false, true] {
                        for truth in [false, true] {
                            let (left, right) = if reverse {
                                (literal.clone(), term.clone())
                            } else {
                                (term.clone(), literal.clone())
                            };
                            let premise = Proposition::condition_is(
                                crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                                    format,
                                    relation,
                                    [&left, &right],
                                ),
                                truth,
                            );
                            let expected = if relation == CompareRelation::Equal {
                                truth.then_some((Some(constant), Some(constant)))
                            } else {
                                let greater = matches!(
                                    relation,
                                    CompareRelation::GreaterThan | CompareRelation::GreaterEqual
                                ) ^ reverse
                                    ^ !truth;
                                let strict = matches!(
                                    relation,
                                    CompareRelation::LessThan | CompareRelation::GreaterThan
                                ) ^ !truth;
                                Some(if greater {
                                    (Some(constant + i64::from(strict)), None)
                                } else {
                                    (None, Some(constant - i64::from(strict)))
                                })
                            };
                            assert_eq!(
                                signed_constant_bound_on_view(
                                    width,
                                    &premise,
                                    MachineOperandView::Old(&term)
                                ),
                                expected
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn cast_term_identity_keeps_formats_and_operand_identity() {
        use crate::kernel::{IntegerTerm, MachineIntegerConstant, MachineIntegerType, Variable};
        let native_cast = |source, destination, variable| OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            value: Box::new(OldMachineTerm::var(Variable(variable))),
            from: source,
            to: destination,
        };
        let cast = native_cast(
            MachineIntegerType::Int32,
            MachineIntegerType::Int64,
            891_001,
        );
        assert!(bitvector_equal(&cast, &cast.clone()));
        for other in [
            native_cast(
                MachineIntegerType::UInt32,
                MachineIntegerType::Int64,
                891_001,
            ),
            native_cast(
                MachineIntegerType::Int32,
                MachineIntegerType::UInt64,
                891_001,
            ),
            native_cast(
                MachineIntegerType::Int32,
                MachineIntegerType::Int64,
                891_002,
            ),
        ] {
            assert!(!bitvector_equal(&cast, &other));
        }
        let observed = |destination, variable| OldMachineTerm::IntegerToMachine {
            value: IntegerTerm::Variable(Variable(variable)).into(),
            destination,
        };
        let cast = observed(MachineIntegerType::Int64, 891_003);
        assert!(bitvector_equal(&cast, &cast.clone()));
        assert!(!bitvector_equal(
            &cast,
            &observed(MachineIntegerType::UInt64, 891_003)
        ));
        assert!(!bitvector_equal(
            &cast,
            &observed(MachineIntegerType::Int64, 891_004)
        ));
        let constant = |value| {
            OldMachineTerm::machine_constant(
                MachineIntegerConstant::from_integer(MachineIntegerType::Int128.format(), &value)
                    .unwrap(),
            )
        };
        assert!(bitvector_equal(&constant(1.into()), &constant(1.into())));
        assert!(!bitvector_equal(&constant(1.into()), &constant(2.into())));
    }

    fn pointer(offset: AddressOffset) -> Address {
        Address::new(AddressBase::ExternalArgument, offset)
    }

    fn add(left: AddressOffset, right: AddressOffset) -> AddressOffset {
        AddressOffset::raw_add(left, right)
    }

    fn tagged_tag_nodes(root: &Arc<TaggedTag<'_>>) -> usize {
        let mut pending = vec![Arc::clone(root)];
        let mut seen = HashSet::new();
        while let Some(tag) = pending.pop() {
            let identity = Arc::as_ptr(&tag) as usize;
            if !seen.insert(identity) {
                continue;
            }
            match &*tag {
                TaggedTag::Add(child, _)
                | TaggedTag::Subtract(child, _)
                | TaggedTag::BitwiseAnd(child, _)
                | TaggedTag::BitwiseOr(child, _) => pending.push(Arc::clone(child)),
                TaggedTag::Constant(_) | TaggedTag::Source(_) => {}
            }
        }
        seen.len()
    }

    fn deep_pointer(depth: usize) -> Address {
        let mut offset = AddressOffset::constant(0);
        for _ in 0..depth {
            offset = add(offset, AddressOffset::constant(1));
        }
        pointer(offset)
    }

    fn measured_tagged_form(pointer_depth: usize, tag_depth: usize) -> (bool, usize, usize) {
        let address = OldMachineTerm::IntegerAddress(
            Box::new(deep_pointer(pointer_depth)),
            crate::kernel::AddressObjectClass::NONE,
        );
        let variable = OldMachineTerm::var(crate::kernel::Variable(394));
        let mut tagged = address;
        for index in 0..tag_depth {
            tagged = OldMachineTerm::written_binary(
                MachineIntegerType::UInt64,
                MachineBinaryOp::Add,
                tagged,
                OldMachineTerm::var(crate::kernel::Variable((400 + index) as u64)),
            );
        }
        let alignments = AlignmentIndex::new(&[]).expect("empty alignment index");
        let (form, work) = crate::instrumentation::measure_deterministic_work(|| {
            tagged_form(
                (&variable).into(),
                ((&variable).into(), (&tagged).into()),
                &alignments,
            )
        });
        let nodes = form
            .as_ref()
            .map(|form| tagged_tag_nodes(&form.tag))
            .unwrap_or(0);
        (form.is_some(), work, nodes)
    }

    #[test]
    fn pointer_scalar_bounds_do_not_admit_native_width_operations() {
        let wide = OldMachineTerm::written_binary(
            MachineIntegerType::UInt64,
            MachineBinaryOp::Add,
            OldMachineTerm::var(crate::kernel::Variable(1)),
            OldMachineTerm::uint64_constant(1),
        );
        let bound = Proposition::condition_is(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                [&wide, &OldMachineTerm::constant(i32::MAX as u32)],
            ),
            true,
        );
        assert!(scalar_bounds(&[&bound]).is_none());
    }

    #[test]
    fn pointer_scalar_bounds_read_written_order_without_exporting_the_predicate() {
        use crate::kernel::{MachineOperandView, StoredConditionTerm, Variable};
        let _session = crate::kernel::VerificationSession::enter();
        let value = OldMachineTerm::var(Variable(188_549));
        let condition = StoredConditionTerm::written_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::GreaterThan,
            [&value, &OldMachineTerm::constant(7)].map(MachineOperandView::Old),
        );
        let bound = Proposition::condition_is(condition, true);
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        let bounds = scalar_bounds(&[&bound]).unwrap();
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
        assert_eq!(
            bounds.get(&ScalarStorageKey::native(&value)),
            Some(&(8, SIGNED_MAX))
        );
        let shared = crate::kernel::KernelTermImport::for_exact_field_inputs()
            .machine(MachineIntegerType::Int32, &value);
        assert_eq!(
            scalar_bounds(&[&bound])
                .unwrap()
                .get(&shared.scalar_storage_key()),
            Some(&(8, SIGNED_MAX))
        );
    }

    #[test]
    fn shared_wide_pointer_bounds_preserve_keys_and_refuse_large_or_unsupported_words() {
        use crate::kernel::{KernelTerm, KernelTermExport, KernelType, ProgramType, Variable};
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let variable =
            KernelTerm::variable(KernelType::Program(ProgramType::UInt64), Variable(188_550));
        let literal = |bits| KernelTerm::machine_word(format, bits);
        let binary = |op, a, b| KernelTerm::machine_binary_shared(format, op, [a, b]);
        let bound = |value, limit| {
            Proposition::condition_is(
                StoredConditionTerm::written_machine_comparison(
                    format,
                    CompareRelation::LessThan,
                    [&value, &limit].map(View::Shared),
                ),
                true,
            )
        };
        let value = binary(MachineBinaryOp::Add, variable.clone(), literal(5));
        let limit = binary(MachineBinaryOp::Add, literal(7), literal(3));
        let native_value = KernelTermExport::machine(&value).expect("compatibility control");
        let native_limit = KernelTermExport::machine(&limit).expect("compatibility control");
        assert_eq!(native_limit.uint64_as_const(), Some(10));
        let exports = KernelTermExport::machine_export_count();
        let premise = bound(value, limit);
        assert_eq!(
            unsigned64_bounds(&[&premise])
                .unwrap()
                .get(&ScalarStorageKey::native(&native_value)),
            Some(&(0, 9)),
        );
        let unsupported = binary(MachineBinaryOp::BitwiseXor, variable.clone(), literal(1));
        assert!(unsigned64_bounds(&[&bound(unsupported, literal(10))]).is_none());
        let mut large = variable;
        for _ in 0..9 {
            large = binary(MachineBinaryOp::Add, large.clone(), large);
        }
        assert!(unsigned64_bounds(&[&bound(large, literal(10))]).is_none());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn literal_alignment_checks_keep_written_address_and_budget_without_native_words() {
        use crate::kernel::{
            AddressObjectClass, KernelTerm, KernelTermExport, KernelType, ProgramType,
            SharedMachineIntegerTerm, Variable,
        };

        let _session = crate::kernel::VerificationSession::enter();
        let wide = MachineIntegerType::UInt64;
        let signed = MachineIntegerType::Int64;
        let comparison = |address: &Address, mask, reverse| {
            let root = KernelTerm::numeric_address_term(wide, address, AddressObjectClass::NONE);
            let mut children = [root.clone(), KernelTerm::machine_word(wide, mask)];
            if reverse {
                children.reverse();
            }
            let masked =
                KernelTerm::machine_binary_shared(wide, MachineBinaryOp::BitwiseAnd, children);
            let mut sides = [masked, KernelTerm::machine_word(signed, 0)];
            if reverse {
                sides.reverse();
            }
            let field = StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
                signed,
                CompareRelation::Equal,
                sides,
            ))
            .unwrap();
            (field, root)
        };

        let address = Address::symbolic(Variable(188_552));
        let exports = KernelTermExport::machine_export_count();
        for reverse in [false, true] {
            let (field, root) = comparison(&address, 7, reverse);
            let (written, alignment) = checked_pointer_alignment(&field).unwrap();
            assert_eq!(alignment, 8);
            assert!(written.shared().same_written_producer(address.shared()));
            assert!(matches!(
                Word(View::Shared(&root)).node(),
                WordNode::IntegerAddress(_)
            ));
            assert!(!root.has_cached_machine_leaf());
        }
        assert!(checked_pointer_alignment(&comparison(&address, 6, false).0).is_none());
        assert!(
            checked_pointer_alignment(&comparison(&address, u64::MAX.into(), false).0).is_none()
        );

        let format = MachineIntegerType::Int32;
        let mut index =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(188_553));
        for _ in 0..9 {
            index = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [index.clone(), index],
            );
        }
        let index = SharedMachineIntegerTerm::from_shared(format, index).unwrap();
        let deep = address.with_offset(AddressOffset::int32_scaled(index, 4));
        let (field, root) = comparison(&deep, 7, false);
        assert!(checked_pointer_alignment(&field).is_none());
        assert!(!root.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_masked_read_equation_checks_native_pointer_goal() {
        use crate::kernel::MachineOperandView;
        let _session = crate::kernel::VerificationSession::enter();
        let next = pointer(AddressOffset::constant(0));
        let address = OldMachineTerm::integer_address(next.clone());
        let raw = OldMachineTerm::read_named(
            crate::kernel::ProgramPoint::at(
                &(crate::kernel::intern_memory(crate::kernel::SymbolicMemory::new())),
            ),
            Box::new(next.clone()),
            crate::kernel::LoadKind::Bits64,
        );
        let tagged = OldMachineTerm::uint64_add(
            address.clone(),
            OldMachineTerm::uint64_bitwise_and(raw.clone(), OldMachineTerm::uint64_constant(1)),
        );
        let roots = [&raw, &tagged].map(|word| {
            crate::kernel::KernelTerm::retained_machine_operand(
                MachineIntegerType::UInt64,
                MachineOperandView::Old(word),
            )
        });
        let relation = Proposition::condition_is(
            crate::kernel::machine_integer::comparison::condition_for_operand_views(
                MachineIntegerType::UInt64,
                CompareRelation::Equal,
                roots.each_ref().map(MachineOperandView::Shared),
            ),
            true,
        );
        let alignment =
            Proposition::condition_is(StoredConditionTerm::pointer_aligned(next, 8), true);
        let goal = Proposition::condition_is(
            crate::kernel::StoredConditionTerm::uint64_equal(
                address,
                OldMachineTerm::uint64_bitwise_and(raw, OldMachineTerm::uint64_constant(!1)),
            ),
            true,
        );
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        assert!(pointer_word_equality(&relation, &[&alignment], &goal));
        // The cited alignment can materialize its single masked-address expression.
        assert!(crate::kernel::KernelTermExport::machine_export_count() - exports <= 3);
    }

    #[test]
    fn tagged_word_tag_arena_stays_linear_for_deep_symbolic_chains() {
        let alignments = AlignmentIndex::new(&[]).expect("empty alignment index");
        let mut previous = 0;
        for depth in [4, 16, 64, 256, 1024] {
            let address = OldMachineTerm::IntegerAddress(
                Box::new(pointer(AddressOffset::constant(0))),
                crate::kernel::AddressObjectClass::NONE,
            );
            let variable = OldMachineTerm::var(crate::kernel::Variable(294));
            let mut tagged = address;
            for index in 0..depth {
                tagged = OldMachineTerm::written_binary(
                    MachineIntegerType::UInt64,
                    MachineBinaryOp::Add,
                    tagged,
                    OldMachineTerm::var(crate::kernel::Variable(300 + index)),
                );
            }
            let form = tagged_form(
                (&variable).into(),
                ((&variable).into(), (&tagged).into()),
                &alignments,
            )
            .expect("the relation should provide a tagged form");
            let nodes = tagged_tag_nodes(&form.tag);
            assert_eq!(nodes, depth as usize);
            assert!(nodes >= previous);
            previous = nodes;
        }
    }

    #[test]
    fn tagged_form_shares_deep_pointer_payload_across_tag_depth() {
        let (small_valid, small_work, small_nodes) = measured_tagged_form(4, 4);
        let (deep_pointer_valid, deep_pointer_work, deep_pointer_nodes) =
            measured_tagged_form(64, 4);
        let (deep_tags_valid, deep_tags_work, deep_tags_nodes) = measured_tagged_form(4, 64);
        let (cross_valid, cross_work, cross_nodes) = measured_tagged_form(64, 64);

        assert!(small_valid && deep_pointer_valid && deep_tags_valid && cross_valid);
        assert_eq!(small_nodes, 4);
        assert_eq!(deep_pointer_nodes, 4);
        assert_eq!(deep_tags_nodes, 64);
        assert_eq!(cross_nodes, 64);

        // Sharing the pointer payload makes the two dimensions additive.  A
        // pointer clone at every tag node would make the cross case grow like
        // pointer_depth * tag_depth and violate this bound by a wide margin.
        let additive_bound = small_work
            .saturating_add(deep_pointer_work)
            .saturating_add(deep_tags_work)
            .saturating_add(64);
        assert!(
            cross_work <= additive_bound,
            "cross-product work was not additive: small={small_work}, pointer={deep_pointer_work}, tags={deep_tags_work}, cross={cross_work}"
        );
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/kernel/proof/arithmetic_special/tests.rs");
    }
}

#[cfg(test)]
mod unsigned_widening_tests {
    use super::*;
    use crate::kernel::Variable;

    #[test]
    fn widened_operand_identity_preserves_leaf_and_conversion_identity() {
        let value = OldMachineTerm::var(Variable(994_101));
        let widened =
            OldMachineTerm::legacy_cast(MachineCastSpelling::UInt64From32, Box::new(value.clone()));
        assert!(bitvector_equal(&widened, &widened));
        assert!(!bitvector_equal(
            &widened,
            &OldMachineTerm::legacy_cast(
                MachineCastSpelling::UInt64From32,
                Box::new(OldMachineTerm::var(Variable(994_102)))
            )
        ));
        assert!(!bitvector_equal(
            &widened,
            &OldMachineTerm::legacy_cast(
                MachineCastSpelling::Int64FromUInt32,
                Box::new(value.clone())
            )
        ));
        assert!(!bitvector_equal(&widened, &value));
        let mut deep = value;
        for _ in 0..MAX_TERM_PAYLOAD {
            deep = OldMachineTerm::legacy_cast(MachineCastSpelling::UInt64From32, Box::new(deep));
        }
        assert!(!bitvector_equal(&deep, &deep));
    }
}

#[cfg(test)]
mod normalization_scaling_tests {
    include!("../../scaling_tests/kernel/proof/arithmetic_special/normalization.rs");
}
