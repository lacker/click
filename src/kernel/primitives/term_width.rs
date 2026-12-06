//! The carrier width of a machine-integer term.
//!
//! `OldMachineTerm` is the one term arena for every C integer and float
//! value, and it does not record a width. Width is implied: by the operator
//! family (`Add` is 32-bit, `Binary` carries its 64-bit format), by a
//! constant's shape, by a load's kind, and by a cast's or conversion's
//! destination. Narrow values (8 and 16 bits, and `_Bool`) ride in the
//! 32-bit carrier, and floats ride in the carrier of their bit width.
//!
//! This module infers that implied width and reports where a term disagrees
//! with itself, with its `ProgramValue` tag, or with the comparison it sits in. It
//! changes no representation: the rulings in `design/typed-indices.md`
//! explain why the width stays implied and is checked here instead.

use super::*;
use crate::kernel::{CompareRelation, MachineBinaryOp, MachineOperandView, OverflowOperation};
use crate::kernel::{MachineCastSpelling, cast_term};

/// The width of the carrier a term's value occupies.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(crate) enum CarrierWidth {
    /// An 8-bit value of its own: an `int8` or `uint8` value, read, constant
    /// or operator.
    Bits8,
    /// A 16-bit value of its own, a native narrow node.
    Bits16,
    Bits32,
    Bits64,
    Bits128,
}

impl CarrierWidth {
    fn of_bits(bits: u32) -> Self {
        match bits {
            0..=8 => Self::Bits8,
            9..=16 => Self::Bits16,
            17..=32 => Self::Bits32,
            33..=64 => Self::Bits64,
            _ => Self::Bits128,
        }
    }

    pub(crate) fn of_machine_type(integer_type: MachineIntegerType) -> Self {
        Self::of_bits(integer_type.format().bits())
    }

    /// The width of a node of `format`: [`Self::of_machine_type`].
    pub(crate) fn native(format: MachineIntegerType) -> Self {
        Self::of_machine_type(format)
    }

    pub(in crate::kernel) fn of_load(kind: LoadKind) -> Self {
        match kind {
            LoadKind::Int8 | LoadKind::UInt8 => Self::Bits8,
            LoadKind::Int16 | LoadKind::UInt16 => Self::Bits16,
            LoadKind::Int32 | LoadKind::UInt32 | LoadKind::Float32 => Self::Bits32,
            LoadKind::Bits64
            | LoadKind::Algebraic(_)
            | LoadKind::Float64
            | LoadKind::SliceCount => Self::Bits64,
            LoadKind::Int128 | LoadKind::UInt128 => Self::Bits128,
        }
    }

    /// The carrier a value of this tag occupies, or `None` for a value that
    /// is not a machine scalar.
    pub(crate) fn of_value(value: &ProgramValue) -> Option<Self> {
        Some(match value.numeric_value() {
            ProgramValue::PointerInteger(_) => unreachable!("numeric projection"),
            // A `Bool` travels as its 8-bit cast `b as uint8` (rule C1).
            ProgramValue::Bool(_) | ProgramValue::Int8(_) | ProgramValue::UInt8(_) => Self::Bits8,
            ProgramValue::Int16(_) | ProgramValue::UInt16(_) => Self::Bits16,
            ProgramValue::Int32(_) | ProgramValue::UInt32(_) | ProgramValue::Float32(_) => {
                Self::Bits32
            }
            ProgramValue::Int64(_) | ProgramValue::UInt64(_) | ProgramValue::Float64(_) => {
                Self::Bits64
            }
            ProgramValue::Int128(_) | ProgramValue::UInt128(_) => Self::Bits128,
            ProgramValue::Void | ProgramValue::Pointer(_) | ProgramValue::Parameter(_) => {
                return None;
            }
        })
    }
}

/// A place where a term's implied widths disagree.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct WidthMismatch {
    /// The node whose operand or context disagrees, e.g. `64-bit operator`.
    pub(crate) site: &'static str,
    pub(crate) expected: CarrierWidth,
    pub(crate) found: CarrierWidth,
}

impl std::fmt::Display for WidthMismatch {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{}: expected a {:?} carrier, found {:?}",
            self.site, self.expected, self.found
        )
    }
}

type WidthResult = Result<Option<CarrierWidth>, WidthMismatch>;

#[cfg(test)]
thread_local! {
    /// The nodes [`term_width`] and [`root_width`] have read on this thread,
    /// so a scaling test can bound the width reads of a hot path.
    pub(crate) static WIDTH_NODE_READS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Counts one node read by a width reader (tests only).
fn note_width_read() {
    #[cfg(test)]
    WIDTH_NODE_READS.with(|reads| reads.set(reads.get() + 1));
}

thread_local! {
    /// While `condition_variable_widths` runs, the width each variable meets
    /// at a typed position. Empty otherwise.
    static COLLECTED: std::cell::RefCell<Option<Vec<(Variable, CarrierWidth)>>> =
        const { std::cell::RefCell::new(None) };
}

/// Records that `variable` sits where a `width` carrier is expected.
fn note_variable(variable: Variable, width: CarrierWidth) -> Result<(), WidthMismatch> {
    COLLECTED.with(|collected| {
        if let Some(collected) = collected.borrow_mut().as_mut() {
            collected.push((variable, width));
        }
    });
    Ok(())
}

/// The width each variable of a condition is used at, or the first place
/// the condition's widths disagree. A variable used at two widths within the
/// one condition is such a place.
#[cfg(test)]
pub(crate) fn condition_variable_widths(
    condition: &StoredConditionTerm,
) -> Result<Vec<(Variable, CarrierWidth)>, WidthMismatch> {
    collect_condition_variable_widths(|| stored_condition_width_mismatch(condition))
}

pub(crate) fn comparison_variable_widths(
    format: MachineIntegerType,
    relation: CompareRelation,
    operands: [&OldMachineTerm; 2],
) -> Result<Vec<(Variable, CarrierWidth)>, WidthMismatch> {
    collect_condition_variable_widths(|| {
        comparison_width_mismatch(format, relation, operands.map(Some))
    })
}

pub(crate) fn overflow_variable_widths(
    format: MachineIntegerType,
    operation: OverflowOperation,
    operands: [MachineOperandView<'_>; 2],
) -> Result<Vec<(Variable, CarrierWidth)>, WidthMismatch> {
    collect_condition_variable_widths(|| overflow_width_mismatch(format, operation, operands))
}

fn collect_condition_variable_widths(
    mismatch: impl FnOnce() -> Option<WidthMismatch>,
) -> Result<Vec<(Variable, CarrierWidth)>, WidthMismatch> {
    let previous = COLLECTED.with(|collected| collected.replace(Some(Vec::new())));
    let mismatch = mismatch();
    let mut widths = COLLECTED
        .with(|collected| collected.replace(previous))
        .unwrap_or_default();
    if let Some(mismatch) = mismatch {
        return Err(mismatch);
    }
    widths.sort_unstable();
    widths.dedup();
    for pair in widths.windows(2) {
        if pair[0].0 == pair[1].0 {
            return Err(variable_conflict(pair[0].1, pair[1].1));
        }
    }
    Ok(widths)
}

/// A variable used at `found` where it was used at `first` before.
pub(crate) fn variable_conflict(first: CarrierWidth, found: CarrierWidth) -> WidthMismatch {
    WidthMismatch {
        site: "a variable used at another width than before",
        expected: first,
        found,
    }
}

fn expect(
    site: &'static str,
    expected: CarrierWidth,
    term: &OldMachineTerm,
) -> Result<(), WidthMismatch> {
    if let Some(variable) = term.written_variable() {
        return note_variable(*variable, expected);
    }
    match term_width(term)? {
        Some(found) if found != expected => Err(WidthMismatch {
            site,
            expected,
            found,
        }),
        _ => Ok(()),
    }
}

fn operands(site: &'static str, width: CarrierWidth, terms: &[&OldMachineTerm]) -> WidthResult {
    for term in terms {
        expect(site, width, term)?;
    }
    Ok(Some(width))
}

/// The width of a format-carrying operator ([`OldMachineTerm::RetainedBinary`],
/// [`OldMachineTerm::RetainedUnary`]) other than a 32-bit one: the 64-bit formats,
/// and the 8- and 16-bit formats' native sign-free operators
/// (`+ - * & | ^ <<` and `~`, [`is_native_narrow_operator`]). A node at any
/// other format, or a narrow node of another operator, is malformed, and is
/// reported as a 64-bit operator meeting the format's width.
fn machine_operator_width(
    site: &'static str,
    format: MachineIntegerType,
    narrow_operator: bool,
) -> Result<CarrierWidth, WidthMismatch> {
    match format {
        MachineIntegerType::Int64 | MachineIntegerType::UInt64 => Ok(CarrierWidth::Bits64),
        MachineIntegerType::Int8
        | MachineIntegerType::UInt8
        | MachineIntegerType::Int16
        | MachineIntegerType::UInt16
            if narrow_operator =>
        {
            Ok(CarrierWidth::native(format))
        }
        _ => Err(WidthMismatch {
            site,
            expected: CarrierWidth::Bits64,
            found: CarrierWidth::native(format),
        }),
    }
}

/// Whether an 8- or 16-bit format has a native node for `op`: the sign-free
/// operators `+ - * & | ^ <<` (decision G4). Division, remainder and right
/// shifts read a sign and stay promoted for now.
pub(crate) fn is_native_narrow_operator(op: MachineBinaryOp) -> bool {
    matches!(
        op,
        MachineBinaryOp::Add
            | MachineBinaryOp::Subtract
            | MachineBinaryOp::Multiply
            | MachineBinaryOp::BitwiseAnd
            | MachineBinaryOp::BitwiseOr
            | MachineBinaryOp::BitwiseXor
            | MachineBinaryOp::ShiftLeft
    )
}

/// Unifies two widths that must agree, such as the arms of an `If`.
fn unify(
    site: &'static str,
    left: Option<CarrierWidth>,
    right: Option<CarrierWidth>,
) -> WidthResult {
    match (left, right) {
        (Some(left), Some(right)) if left != right => Err(WidthMismatch {
            site,
            expected: left,
            found: right,
        }),
        (Some(width), _) | (_, Some(width)) => Ok(Some(width)),
        (None, None) => Ok(None),
    }
}

/// The carrier width a term implies, `None` where nothing in the term fixes
/// it (a bare variable, a pointer address, a function application), or the
/// first place its widths disagree.
pub(crate) fn term_width(term: &OldMachineTerm) -> WidthResult {
    use OldMachineTerm as T;
    note_width_read();
    use CarrierWidth::{Bits32, Bits64};
    match term {
        // A slice application's count is a `usize`.
        T::SharedLeaf(_) | T::PureApplicationCount(_) => Ok(Some(Bits64)),
        T::RetainedLiteral(leaf) => Ok(Some(CarrierWidth::of_machine_type(leaf.literal_bits().0))),

        T::RetainedVariable(_) | T::IntegerAddress(_, _) => Ok(None),
        crate::kernel::binary_bitvector32_term!(l, r) => {
            operands("32-bit operator", Bits32, &[l, r])
        }
        crate::kernel::OldMachineTerm::RetainedUnary(unary)
            if unary.parts().0.format().bits() == 32 =>
        {
            let value = unary.written_child();
            operands("32-bit operator", Bits32, &[value])
        }
        T::If {
            condition,
            then_term,
            else_term,
        } => {
            stored_condition_width_mismatch(condition).map_or(Ok(()), Err)?;
            let width = unify("If arms", term_width(then_term)?, term_width(else_term)?)?;
            if let Some(width) = width {
                expect("If arms", width, then_term)?;
                expect("If arms", width, else_term)?;
            }
            Ok(width)
        }
        T::RangeFold {
            start,
            end,
            initial,
            body,
            ..
        } => {
            unify("RangeFold bounds", term_width(start)?, term_width(end)?)?;
            unify("RangeFold value", term_width(initial)?, term_width(body)?)
        }
        T::PureFunctionApplication { arguments, .. } => {
            for argument in arguments {
                term_width(argument)?;
            }
            Ok(None)
        }
        T::ClickFunctionApplication { .. } | T::AlgebraicMatch { .. } => Ok(None),
        T::MemoryLoad(_, _, kind) => Ok(Some(CarrierWidth::of_load(*kind))),
        T::IntegerToMachine { destination, .. } => {
            Ok(Some(CarrierWidth::of_machine_type(*destination)))
        }
        // Rule C1: the cast's carrier is its format's; its operand is a
        // condition, whose own widths are checked.
        T::BoolCast { to, value } => {
            stored_condition_width_mismatch(value).map_or(Ok(()), Err)?;
            Ok(Some(CarrierWidth::of_machine_type(*to)))
        }
        T::Cast {
            spelling: MachineCastSpelling::Generic,
            value,
            from: source,
            to: destination,
        } => {
            expect(
                "MachineIntegerCast operand",
                CarrierWidth::of_machine_type(*source),
                value,
            )?;
            Ok(Some(CarrierWidth::of_machine_type(*destination)))
        }
        cast_term!(Int64From32, value)
        | cast_term!(UInt64From32, value)
        | cast_term!(Int64FromUInt32, value)
        | cast_term!(UInt64FromInt32, value) => {
            expect("32-to-64-bit conversion", Bits32, value)?;
            Ok(Some(Bits64))
        }
        cast_term!(UInt32From64, value) => {
            expect("64-to-32-bit conversion", Bits64, value)?;
            Ok(Some(Bits32))
        }
        cast_term!(UInt64FromInt64, value) => operands("64-bit conversion", Bits64, &[value]),
        T::RetainedBinary {
            format,
            op,
            left,
            right,
        } => {
            let width = machine_operator_width(
                "format-carrying binary operator",
                *format,
                is_native_narrow_operator(*op),
            )?;
            let (site, shift_site) = if width == Bits64 {
                ("64-bit operator", "64-bit shift")
            } else {
                ("narrow operator", "narrow shift")
            };
            // A shift count is its own operand: C promotes it separately.
            // A native narrow shift's count is a 32-bit word (rule N).
            if matches!(op, MachineBinaryOp::ShiftLeft | MachineBinaryOp::ShiftRight) {
                if width == Bits64 {
                    term_width(right)?;
                } else {
                    expect("narrow shift count", Bits32, right)?;
                }
                operands(shift_site, width, &[left])
            } else {
                operands(site, width, &[left, right])
            }
        }
        T::RetainedUnary(unary) => {
            let (format, op, _) = unary.parts();
            let width = machine_operator_width(
                "format-carrying unary operator",
                format,
                op == crate::kernel::MachineUnaryOp::BitwiseNot,
            )?;
            let site = if width == Bits64 {
                "64-bit operator"
            } else {
                "narrow operator"
            };
            operands(site, width, &[unary.written_child()])
        }
        T::FloatArithmetic(operation) => {
            let (site, width) = match operation.format() {
                crate::kernel::KernelFloatType::Float32 => ("float32 operator", Bits32),
                crate::kernel::KernelFloatType::Float64 => ("float64 operator", Bits64),
            };
            for operand in operation.written_operands() {
                expect(site, width, operand)?;
            }
            Ok(Some(width))
        }
    }
}

/// The carrier width a term's root node fixes, read from that node alone:
/// a constant by its shape, an operator or cast by its format or
/// destination, a load by its kind. `None` where the root does not fix it (a
/// variable, an application, an `If` or a fold, whose width lives in their
/// operands). O(1): unlike [`term_width`], it checks no operand, so a hot
/// path may call it once per interned node.
pub(crate) fn root_width(term: &OldMachineTerm) -> Option<CarrierWidth> {
    use OldMachineTerm as T;
    note_width_read();
    use CarrierWidth::{Bits32, Bits64};
    Some(match term {
        T::SharedLeaf(_) | T::PureApplicationCount(_) => Bits64,
        T::RetainedLiteral(leaf) => CarrierWidth::of_machine_type(leaf.literal_bits().0),

        T::RetainedVariable(_)
        | T::IntegerAddress(_, _)
        | T::If { .. }
        | T::RangeFold { .. }
        | T::PureFunctionApplication { .. }
        | T::ClickFunctionApplication { .. }
        | T::AlgebraicMatch { .. } => return None,
        crate::kernel::binary_bitvector32_term!(_l, _r) => Bits32,
        crate::kernel::OldMachineTerm::RetainedUnary(unary)
            if unary.parts().0.format().bits() == 32 =>
        {
            Bits32
        }
        T::MemoryLoad(_, _, kind) => CarrierWidth::of_load(*kind),
        T::IntegerToMachine { destination, .. } => CarrierWidth::of_machine_type(*destination),
        T::BoolCast { to, .. } => CarrierWidth::of_machine_type(*to),
        T::Cast {
            spelling: MachineCastSpelling::Generic,
            to: destination,
            ..
        } => CarrierWidth::of_machine_type(*destination),
        cast_term!(Int64From32, _)
        | cast_term!(UInt64From32, _)
        | cast_term!(Int64FromUInt32, _)
        | cast_term!(UInt64FromInt32, _)
        | cast_term!(UInt64FromInt64, _) => Bits64,
        cast_term!(UInt32From64, _) => Bits32,
        T::RetainedBinary { format, .. } => CarrierWidth::native(*format),
        T::RetainedUnary(unary) => CarrierWidth::native(unary.parts().0),
        T::FloatArithmetic(operation) => match operation.format() {
            crate::kernel::KernelFloatType::Float32 => Bits32,
            crate::kernel::KernelFloatType::Float64 => Bits64,
        },
    })
}

/// Where a `ProgramValue`'s term disagrees with its tag or with itself.
pub(crate) fn value_width_mismatch(value: &ProgramValue) -> Option<WidthMismatch> {
    let expected = CarrierWidth::of_value(value)?;
    let term = crate::kernel::spec::program_value_bitvector_term(value)?;
    expect(value_site(value), expected, &term).err()
}

/// A `_Bool` constant outside `0..=1`: a `Bool` rides zero-extended in a
/// 32-bit carrier. An 8- or 16-bit value is a value of its own format, whose
/// constant is in range by construction.
pub(crate) fn narrow_constant_out_of_range(value: &ProgramValue) -> Option<NarrowRangeViolation> {
    let ProgramValue::Bool(term) = value else {
        return None;
    };
    // A `Bool` constant is the `uint8` constant 0 or 1 (rule C1).
    let bits = term.narrow_constant_bits(crate::kernel::MachineIntegerType::UInt8)?;
    (bits > 1).then_some(NarrowRangeViolation {
        site: "ProgramValue::Bool",
        bits: u32::try_from(bits).expect("an 8-bit constant"),
    })
}

/// A `Bool` constant whose carrier word lies outside its range.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct NarrowRangeViolation {
    pub(crate) site: &'static str,
    pub(crate) bits: u32,
}

impl std::fmt::Display for NarrowRangeViolation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{}: constant carrier word {:#x} is outside its type's range",
            self.site, self.bits
        )
    }
}

/// Every refusal for a value: its widths, then a `Bool` constant's range.
pub(crate) fn value_mismatch(value: &ProgramValue) -> Option<String> {
    value_width_mismatch(value)
        .map(|mismatch| mismatch.to_string())
        .or_else(|| narrow_constant_out_of_range(value).map(|violation| violation.to_string()))
}

fn value_site(value: &ProgramValue) -> &'static str {
    match value.numeric_value() {
        ProgramValue::PointerInteger(_) => unreachable!("numeric projection"),
        ProgramValue::Bool(_) => "ProgramValue::Bool",
        ProgramValue::Int8(_) => "ProgramValue::Int8",
        ProgramValue::Int16(_) => "ProgramValue::Int16",
        ProgramValue::Int32(_) => "ProgramValue::Int32",
        ProgramValue::UInt8(_) => "ProgramValue::UInt8",
        ProgramValue::UInt16(_) => "ProgramValue::UInt16",
        ProgramValue::UInt32(_) => "ProgramValue::UInt32",
        ProgramValue::Int64(_) => "ProgramValue::Int64",
        ProgramValue::UInt64(_) => "ProgramValue::UInt64",
        ProgramValue::Int128(_) => "ProgramValue::Int128",
        ProgramValue::UInt128(_) => "ProgramValue::UInt128",
        ProgramValue::Float32(_) => "ProgramValue::Float32",
        ProgramValue::Float64(_) => "ProgramValue::Float64",
        ProgramValue::Void | ProgramValue::Pointer(_) | ProgramValue::Parameter(_) => {
            "ProgramValue"
        }
    }
}

/// Where a condition's operands disagree with the width its comparison
/// names, or with themselves.
fn stored_condition_width_mismatch(condition: &StoredConditionTerm) -> Option<WidthMismatch> {
    condition.producer_view().fold_connectives(
        |leaf| {
            if leaf.constant().is_some()
                || leaf.variable().is_some()
                || leaf.call_name().is_some()
                || leaf.is_integer_comparison()
            {
                None
            } else if let Some((format, operation, operands)) = leaf.overflow() {
                overflow_width_mismatch(format, operation, operands)
            } else {
                let (format, relation, operands) = leaf.comparison()?;
                let operands = operands.map(predicate_width_operand);
                comparison_width_mismatch(
                    format,
                    relation,
                    operands.each_ref().map(Option::as_deref),
                )
            }
        },
        |children| children.into_iter().flatten().next(),
        |children| children.into_iter().flatten().next(),
    )
}

fn predicate_width_operand(
    operand: MachineOperandView<'_>,
) -> Option<std::borrow::Cow<'_, OldMachineTerm>> {
    // As with the native match in term_width, its result carrier comes
    // from the context that uses it. No arm needs to be built for this check.
    if matches!(operand, MachineOperandView::Shared(root) if matches!(root.node(), KernelTermNode::Match(_)))
    {
        return None;
    }
    Some(operand.written_predicate_operand())
}

fn overflow_width_mismatch(
    format: MachineIntegerType,
    operation: OverflowOperation,
    operands: [MachineOperandView<'_>; 2],
) -> Option<WidthMismatch> {
    let operands = operands.map(predicate_width_operand);
    predicate_operand_width_mismatch(
        format,
        operation == OverflowOperation::ShiftLeft,
        operands.each_ref().map(Option::as_deref),
    )
}

fn comparison_width_mismatch(
    format: MachineIntegerType,
    relation: CompareRelation,
    operands: [Option<&OldMachineTerm>; 2],
) -> Option<WidthMismatch> {
    // A load equation written as word32 equality names the load's value
    // at its actual width. The two sides must agree with each other.
    if matches!(
        format,
        MachineIntegerType::Int32 | MachineIntegerType::UInt32
    ) && relation == CompareRelation::Equal
        && operands
            .iter()
            .any(|word| matches!(word, Some(OldMachineTerm::MemoryLoad(..))))
    {
        let width =
            |word: Option<&OldMachineTerm>| word.map(term_width).transpose().map(Option::flatten);
        let [left, right] = operands;
        return width(left)
            .and_then(|left| unify("load equation", left, width(right)?))
            .err();
    }
    predicate_operand_width_mismatch(format, false, operands)
}

fn predicate_operand_width_mismatch(
    format: MachineIntegerType,
    shift: bool,
    operands: [Option<&OldMachineTerm>; 2],
) -> Option<WidthMismatch> {
    use CarrierWidth::{Bits32, Bits64, Bits128};
    let (width, site, shift_site) = match CarrierWidth::of_bits(format.format().bits()) {
        Bits32 => (Bits32, "32-bit comparison", "32-bit shift overflow"),
        Bits64 => (Bits64, "64-bit comparison", "64-bit shift overflow"),
        Bits128 => (Bits128, "128-bit comparison", "128-bit shift overflow"),
        CarrierWidth::Bits8 => (
            CarrierWidth::Bits8,
            "8-bit comparison",
            "8-bit shift overflow",
        ),
        CarrierWidth::Bits16 => (
            CarrierWidth::Bits16,
            "16-bit comparison",
            "16-bit shift overflow",
        ),
    };
    // A shift count may have any width; the shifted operand has the
    // format's.
    if shift {
        let [left, right] = operands;
        return right
            .and_then(|word| term_width(word).err())
            .or_else(|| left.and_then(|word| expect(shift_site, width, word).err()));
    }
    operands
        .into_iter()
        .flatten()
        .find_map(|word| expect(site, width, word).err())
}

/// Debug builds refuse a value or condition whose widths disagree where it
/// enters the kernel's state: a condition assumed into a fact context, a
/// value an expression evaluates to, and a value stored to memory. Release
/// builds skip the check.
#[track_caller]
pub(crate) fn debug_assert_widths<M: std::fmt::Display>(
    hook: &str,
    mismatch: impl FnOnce() -> Option<M>,
    subject: &dyn std::fmt::Debug,
) {
    if cfg!(debug_assertions)
        && let Some(mismatch) = mismatch()
    {
        let mut subject = format!("{subject:?}");
        subject.truncate(2000);
        panic!("integer width mismatch at {hook}: {mismatch}\nin {subject}");
    }
}

#[cfg(test)]
mod tests;
