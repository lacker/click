use super::*;
use crate::kernel::CompareRelation;
use crate::kernel::MachineCastSpelling;

use crate::kernel::effective_type::CAccessClass;
use crate::kernel::primitives::float_conversion::{
    float32_to_integer_value, float64_to_integer_value, integer_to_float32_bits,
    integer_to_float64_bits,
};

/// C's conversion of an integer to a floating type, built as its retained
/// `c_<source>_to_<float>` node. A literal operand is rounded to the nearest
/// representable value here, as the written conversion's constant folding
/// does; any other operand keeps its own root.
fn integer_to_float_value(value: ProgramValue, target_type: ProgramType) -> Option<ProgramValue> {
    let format = KernelFloatType::from_program_type(target_type)?;
    let source = value.program_type();
    let (integer, operand) = value.written_integer_operand()?;
    if integer.format().bits() > 64 {
        return None;
    }
    if operand.written_literal_bits().is_some()
        && let Some((negative, magnitude)) =
            crate::kernel::primitives::float_conversion::integer_constant_as_sign_magnitude(&value)
    {
        let bits = match format {
            KernelFloatType::Float32 => u64::from(integer_to_float32_bits(negative, magnitude)),
            KernelFloatType::Float64 => integer_to_float64_bits(negative, magnitude),
        };
        return Some(format.retain(format.literal_from_bits(bits)));
    }
    let root = KernelTerm::retained_machine_operand(integer, operand);
    Some(format.retain(KernelTerm::float_convert(format, source, root).ok()?))
}

fn add_float_to_integer_obligations(
    value: &OldMachineTerm,
    source_type: ProgramType,
    target_type: ProgramType,
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Option<()> {
    let (signed, bits) = match target_type {
        ProgramType::Int8 => (true, 8),
        ProgramType::Int16 => (true, 16),
        ProgramType::Int32 => (true, 32),
        ProgramType::Int64 => (true, 64),
        ProgramType::UInt8 => (false, 8),
        ProgramType::UInt16 => (false, 16),
        ProgramType::UInt32 => (false, 32),
        ProgramType::UInt64 => (false, 64),
        _ => return None,
    };
    let format = KernelFloatType::from_program_type(source_type)?;
    let precision = match format {
        KernelFloatType::Float32 => f32::MANTISSA_DIGITS,
        KernelFloatType::Float64 => f64::MANTISSA_DIGITS,
    };
    // Concrete casts were evaluated before requesting these symbolic bounds.
    // Both ordered comparisons exclude NaN and keep the cast operand on the left.
    let mut import = KernelTermImport::for_exact_field_inputs();
    let operand = import.float(format, value);
    let mut bound = |magnitude, negative, operator| {
        let cutoff = match format {
            KernelFloatType::Float32 => {
                OldMachineTerm::constant(integer_to_float32_bits(negative, magnitude))
            }
            KernelFloatType::Float64 => {
                OldMachineTerm::uint64_constant(integer_to_float64_bits(negative, magnitude))
            }
        };
        let root = KernelTerm::float_compare(
            format,
            operator,
            [operand.clone(), import.float(format, &cutoff)],
        )
        .expect("cast bound operands have the source float type");
        Proposition::condition_is(
            StoredConditionTerm::from_root(root).expect("float comparison"),
            true,
        )
    };

    let retain = retains_written_statement_domains(assumptions);
    let mut require = |goal| {
        if retain {
            let mut obligation = ProofObligation::verification_condition(goal)
                .with_context("float-to-integer cast requires a representable result")
                .with_statement_entry_required(true);
            obligation.float_to_integer_bound = true;
            obligations.push(obligation);
            Some(())
        } else {
            add_proof_obligation(obligations, assumptions, goal)
        }
    };
    let minimum_magnitude = if signed { 1u128 << (bits - 1) } else { 0 };
    // Truncation admits values strictly above MIN - 1. If MIN - 1 is
    // unrepresentable, MIN is the next float above that threshold.
    let lower = if minimum_magnitude < (1u128 << precision) {
        // An exact premise at the stronger integral bound also proves this
        // side of the range. Look up just that bound, including +0 for unsigned.
        let integral_bound = bound(minimum_magnitude, signed, ComparisonOperator::GreaterEqual);
        if !retain && assumptions.proves_exact(&integral_bound) {
            None
        } else {
            Some(bound(
                minimum_magnitude + 1,
                true,
                ComparisonOperator::GreaterThan,
            ))
        }
    } else {
        Some(bound(
            minimum_magnitude,
            true,
            ComparisonOperator::GreaterEqual,
        ))
    };
    if let Some(lower) = lower {
        require(lower)?;
    }

    let upper_magnitude = 1u128 << if signed { bits - 1 } else { bits };
    require(bound(upper_magnitude, false, ComparisonOperator::LessThan))
}

fn float_to_integer_conversion_value(
    value: OldMachineTerm,
    source_type: ProgramType,
    target_type: ProgramType,
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Option<ProgramValue> {
    let source_name = match source_type {
        ProgramType::Float32 => "float32",
        ProgramType::Float64 => "float64",
        _ => return None,
    };
    let target_name = match target_type {
        ProgramType::Int8 => "int8",
        ProgramType::Int16 => "int16",
        ProgramType::Int32 => "int32",
        ProgramType::UInt8 => "uint8",
        ProgramType::UInt16 => "uint16",
        ProgramType::UInt32 => "uint32",
        ProgramType::Int64 => "int64",
        ProgramType::UInt64 => "uint64",
        _ => return None,
    };
    let term = OldMachineTerm::opaque_conversion(
        format!("c_{source_name}_to_{target_name}"),
        value.clone(),
    );
    let format = MachineIntegerType::from_program_type(target_type)?;
    let converted = crate::kernel::wrap_exact_machine_value(format, term)?;
    add_float_to_integer_obligations(&value, source_type, target_type, obligations, assumptions)?;
    Some(converted)
}

thread_local! {
    /// How many specification-fragment evaluations enclose the current read.
    static SPECIFICATION_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// How many evaluations of a specification's C operands, such as a
    /// resource argument, enclose the current read.
    static SPECIFICATION_ACCESSES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Marks the reads made while it lives as specification reads. A
/// specification names values the program produced; reading one states
/// nothing new about it, so it files no range and gains no guard. Its reads
/// are also specification accesses ([`SpecificationAccessScope`]).
pub(in crate::kernel) struct SpecificationReadScope(SpecificationAccessScope);

impl SpecificationReadScope {
    pub(in crate::kernel) fn is_active() -> bool {
        SPECIFICATION_READS.with(|depth| depth.get() > 0)
    }

    pub(in crate::kernel) fn enter() -> Self {
        SPECIFICATION_READS.with(|depth| depth.set(depth.get() + 1));
        Self(SpecificationAccessScope::enter())
    }
}

impl Drop for SpecificationReadScope {
    fn drop(&mut self) {
        SPECIFICATION_READS.with(|depth| depth.set(depth.get() - 1));
    }
}

/// Marks the reads made while it lives as a specification's, such as the
/// reads of a resource argument or a contract's memory operand. Only C
/// accesses carry an access type: a specification reads memory as a value,
/// so the strict-aliasing check does not apply to it
/// (`design/effective-types.md`). The C program's own accesses are checked
/// where it makes them.
pub(in crate::kernel) struct SpecificationAccessScope(());

impl SpecificationAccessScope {
    pub(in crate::kernel) fn enter() -> Self {
        SPECIFICATION_ACCESSES.with(|depth| depth.set(depth.get() + 1));
        Self(())
    }

    pub(in crate::kernel) fn is_active() -> bool {
        SPECIFICATION_ACCESSES.with(|depth| depth.get() > 0)
    }
}

impl Drop for SpecificationAccessScope {
    fn drop(&mut self) {
        SPECIFICATION_ACCESSES.with(|depth| depth.set(depth.get() - 1));
    }
}

thread_local! {
    /// How many Rust `Bool` values (decision D5) enclose the current
    /// evaluation.
    static CONDITION_VALUES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Marks the evaluation of a Rust `Bool` value's operand (Stage 5, decision
/// D5): while it lives, a comparison, `!` or connective of simple operands
/// is the `Bool` it tests, carried as its cast `c as int32` (rule C1), the
/// same 1 or 0 C's operator yields, with no path split.
pub(in crate::kernel) struct ConditionValueScope(());

impl ConditionValueScope {
    pub(in crate::kernel) fn enter() -> Self {
        CONDITION_VALUES.with(|depth| depth.set(depth.get() + 1));
        Self(())
    }

    pub(in crate::kernel) fn is_active() -> bool {
        CONDITION_VALUES.with(|depth| depth.get() > 0)
    }
}

impl Drop for ConditionValueScope {
    fn drop(&mut self) {
        CONDITION_VALUES.with(|depth| depth.set(depth.get() - 1));
    }
}

thread_local! {
    static KEEP_WORD_REPRESENTATION: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
}

/// Publishing resource facts can observe a word numerically without recovering
/// a discarded carrier. Value checks retain whole values; an explicit pointer
/// cast restores that demand inside a numeric observation.
pub(in crate::kernel) struct WordRepresentationScope(bool);

impl WordRepresentationScope {
    pub(in crate::kernel) fn enter(keep: bool) -> Self {
        Self(KEEP_WORD_REPRESENTATION.with(|value| value.replace(keep)))
    }

    pub(in crate::kernel) fn keeps_representation() -> bool {
        KEEP_WORD_REPRESENTATION.with(std::cell::Cell::get)
    }
}

impl Drop for WordRepresentationScope {
    fn drop(&mut self) {
        KEEP_WORD_REPRESENTATION.with(|value| value.set(self.0));
    }
}

/// Files the range of a `Bool`'s cast where the value is produced, as
/// certified path facts (rule C1b). An 8- or 16-bit value is a value of its
/// own format, whose range is the format's, so nothing is filed for it.
///
/// The range is a consequence, not a premise: every producer of a narrow
/// value already established it (a conversion, which lands in the range, a
/// load of the narrow kind, a callee's return conversion), so the step's theorem
/// concludes it and no reader of the step owes a derivation of it. Being
/// public, it reaches every check that reads path facts -- a prerequisite
/// left to the proof, the owned-footprint check of a store. A range the
/// context already holds exactly is not refiled. Constructing this consequence
/// never asks the general condition solver to establish it again.
pub(in crate::kernel) fn add_narrow_integer_range_execution_pure_facts(
    facts: &mut ExecutionFacts,
    assumptions: &PureFactContext,
    value: &ProgramValue,
) {
    add_bool_cast_range_facts(facts, assumptions, || {
        crate::kernel::program_bool_cast_range_facts(value)
    });
}

fn add_bool_cast_range_facts(
    facts: &mut ExecutionFacts,
    assumptions: &PureFactContext,
    range: impl FnOnce() -> Option<Vec<Proposition>>,
) {
    if SPECIFICATION_READS.with(|depth| depth.get() > 0) {
        return;
    }
    let Some(range_facts) = range() else {
        return;
    };
    for proposition in range_facts {
        if assumptions.proves_exact(&proposition)
            || facts.iter().any(|fact| fact.proposition() == &proposition)
        {
            continue;
        }
        facts.push(ExecutionPureFact::certified(proposition));
    }
}

/// C's integer promotion and usual arithmetic conversions: `value` read at
/// `destination`, the operation's format (`int32`, `uint32`, `int64` or
/// `uint64`, chosen by `conversion::usual_arithmetic_format`), as the
/// conversion table builds it. A narrow value widened into 32 bits is the
/// table's cast, whose word is its operand's (rule K8). A `_Bool` value,
/// which is no machine format yet (Stage 5 of `design/machine-integers.md`),
/// keeps its 0-or-1 word, extended at 64 bits. `None` for a value C does
/// not convert so: one `destination` neither contains nor reads modulo
/// 2^N as an unsigned type at least as wide, a 128-bit value, a pointer or
/// a float.
pub(in crate::kernel) fn promote_program_path_value(
    value: ProgramValue,
    destination: MachineIntegerType,
) -> Option<OldMachineTerm> {
    let value = value.numeric_value();
    let to = destination.format();
    if let ProgramValue::Bool(word) = value {
        return matches!(to.bits(), 32 | 64)
            .then(|| OldMachineTerm::bool_word_as(destination, word.old_form()));
    }
    let (source, _) = value.written_integer_operand()?;
    let from = source.format();
    if from.bits() > 64 || !(to.contains(from) || (!to.is_signed() && from.bits() <= to.bits())) {
        return None;
    }
    // This caller returns a word to the legacy conversion API.
    let term = crate::kernel::spec::program_value_bitvector_term(value)?;
    Some(crate::kernel::machine_integer::conversion::convert_term(
        source,
        destination,
        term,
    ))
}

/// [`promote_program_path_value`] built on the value's operand root: the C
/// conversion of a narrow or 32-bit value, or a `Bool`'s 0-or-1 word, at
/// `destination`, without exporting the operand. `None` refuses the
/// promotion; a caller does not retry it through the written word.
pub(in crate::kernel) fn promote_program_path_root(
    value: &ProgramValue,
    destination: MachineIntegerType,
) -> Option<KernelTerm> {
    let value = value.numeric_value();
    let to = destination.format();
    if matches!(value, ProgramValue::Bool(_)) {
        if !matches!(to.bits(), 32 | 64) {
            return None;
        }
    } else {
        let (source, _) = value.written_integer_operand()?;
        let from = source.format();
        if from.bits() > 64 || !(to.contains(from) || (!to.is_signed() && from.bits() <= to.bits()))
        {
            return None;
        }
    }
    crate::kernel::spec::execution_machine_cast(
        &ExecutionValue::Native(value.clone()),
        destination,
        IntegerCastMode::CConversion,
    )
}

/// A C integer conversion between machine types of at most 64 bits, by the
/// conversion table. One that can change the value into a signed type, or
/// into an 8- or 16-bit one, is the narrowing [`narrow_integer`] builds,
/// where a specification's conversion owes its range; every other is the
/// table's term (σ, a widening, the low word of a 64-bit value). A widening
/// between two narrow formats reuses the word and is not built here.
fn convert_program_integer(
    value: ProgramValue,
    target: ProgramType,
    conversion: IntegerConversion,
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Option<ProgramValue> {
    let source = MachineIntegerType::from_program_type(value.program_type())?;
    let destination = MachineIntegerType::from_program_type(target)?;
    let (from, to) = (source.format(), destination.format());
    let sign_cast = from.bits() == 32 && to.bits() == 32;
    if !to.contains(from) && (to.bits() < 32 || (to.is_signed() && !sign_cast)) {
        return narrow_integer(value, target, conversion, obligations, assumptions);
    }
    checked_c_integer_value(&value, source, destination)
}

fn checked_c_integer_value(
    value: &ProgramValue,
    source: MachineIntegerType,
    destination: MachineIntegerType,
) -> Option<ProgramValue> {
    use crate::kernel::machine_integer::conversion;
    let (_, operand) = value.written_integer_operand()?;
    match operand {
        MachineOperandView::Old(word) => {
            if destination == MachineIntegerType::UInt64
                && let Some(root) = crate::kernel::spec::execution_machine_cast(
                    &ExecutionValue::Native(value.clone()),
                    destination,
                    IntegerCastMode::CConversion,
                )
            {
                return RetainedUInt64::from_operator_result(root)
                    .ok()
                    .map(ProgramValue::UInt64);
            }
            destination.value_from_term(conversion::convert_term(source, destination, word.clone()))
        }
        MachineOperandView::Shared(_) if source == destination => Some(value.clone()),
        MachineOperandView::Shared(_) => {
            let converted = crate::kernel::spec::execution_machine_cast(
                &ExecutionValue::Native(value.clone()),
                destination,
                IntegerCastMode::CConversion,
            )?;
            if destination == MachineIntegerType::UInt64 {
                return RetainedUInt64::from_operator_result(converted)
                    .ok()
                    .map(ProgramValue::UInt64);
            }
            if let Some(value) = ProgramValue::from_narrow_root(&converted)
                .or_else(|| ProgramValue::from_word32_root(&converted))
            {
                return Some(value);
            }
            destination.value_from_term(KernelTermExport::machine(&converted).ok()?)
        }
    }
}

/// The rule an integer conversion to a narrower type, or to the other
/// signedness of its width, follows.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::kernel) enum IntegerConversion {
    /// C's conversion as GCC and Clang compile it, implicit or written: the
    /// value modulo 2^N of the destination width, owing nothing.
    Modular,
    /// A specification's conversion: it owes the destination's range in the
    /// source's own type, and within that range is the source's value. A
    /// constant outside the range is refused.
    Checked,
}

impl IntegerConversion {
    /// The conversion table's policy (`machine_integer::conversion`).
    pub(in crate::kernel) fn policy(
        self,
    ) -> crate::kernel::machine_integer::conversion::ConversionPolicy {
        use crate::kernel::machine_integer::conversion::ConversionPolicy;
        match self {
            Self::Modular => ConversionPolicy::Modular,
            Self::Checked => ConversionPolicy::Checked,
        }
    }
}

/// Converts a C value at an implicit conversion boundary, by C's rule.
pub(in crate::kernel) fn coerce_program_value_to_type(
    value: ProgramValue,
    target_type: ProgramType,
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Option<ProgramValue> {
    coerce_program_value_to_type_as(
        value,
        target_type,
        IntegerConversion::Modular,
        obligations,
        assumptions,
    )
}

pub(in crate::kernel) fn coerce_program_value_to_type_as(
    value: ProgramValue,
    target_type: ProgramType,
    conversion: IntegerConversion,
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Option<ProgramValue> {
    // Assignment and argument binding preserve complete, unchanged words.
    // Every other numeric conversion starts from a mathematical observation.
    if matches!(value, ProgramValue::PointerInteger(_)) && value.program_type() == target_type {
        return Some(value);
    }
    let value = value.numeric_value().clone();
    // Integer to `Bool` (Stage 5) is the test `value != 0`, exact at every
    // width: no value is reduced before it is tested.
    if target_type == ProgramType::Bool
        && matches!(
            value.program_type(),
            ProgramType::Int128 | ProgramType::UInt128
        )
    {
        return crate::kernel::StoredConditionTerm::nonzero_test(&value)
            .map(ProgramValue::of_stored_bool);
    }
    if matches!(
        value.program_type(),
        ProgramType::Int128 | ProgramType::UInt128
    ) || matches!(target_type, ProgramType::Int128 | ProgramType::UInt128)
    {
        let destination = MachineIntegerType::from_program_type(target_type)?;
        // Rule C1: a `Bool` widened to 128 bits is its cast, 1 or 0.
        if let ProgramValue::Bool(word) = &value {
            let destination = MachineIntegerType::from_program_type(target_type)?;
            return ProgramValue::from_bitvector_term(
                target_type,
                OldMachineTerm::bool_word_as(destination, word.old_form()),
            );
        }
        let source = MachineIntegerType::from_program_type(value.program_type())?;
        // C's conversion is modulo 2^N for a signed destination too; a
        // specification's owes the signed range. An unsigned destination is
        // modulo 2^N under both (the conversion table's policy column).
        if crate::kernel::machine_integer::conversion::lower(
            source,
            destination,
            conversion.policy(),
        )
        .owes_range
        {
            let observed = crate::kernel::SharedIntegerTerm::from(IntegerTerm::from_machine(
                source,
                program_value_bitvector_term(&value)?,
            )?);
            let (min, max) = destination.format().bounds();
            use crate::kernel::IntegerComparisonOperator::{GreaterEqual, LessEqual};
            for (operator, limit, context) in [
                (GreaterEqual, min, "signed narrowing lower bound"),
                (LessEqual, max, "signed narrowing upper bound"),
            ] {
                let condition =
                    operator.written_lookup(&observed, &IntegerTerm::constant(limit).into());
                add_narrowing_bound_obligation(obligations, assumptions, condition, context)?;
            }
        }
        return crate::kernel::machine_integer::conversion::convert_value(value, destination);
    }
    if let Some(value) = coerce_program_null_pointer_constant(value.clone(), target_type) {
        return Some(value);
    }

    if matches!(target_type, ProgramType::FunctionPointer(_))
        && let ProgramValue::Pointer(pointer) = &value
        && pointer.program_type() == target_type
    {
        return Some(value);
    }

    // A direct function address starts with the intentionally untyped
    // unspecified signature marker. Call arguments retag it from the declared
    // parameter type before binding; typed stores need the same destination
    // context so a callback field can be initialized without weakening
    // already-typed function-pointer compatibility checks.
    if let (ProgramType::FunctionPointer(signature), ProgramValue::Pointer(pointer)) =
        (target_type, &value)
        && pointer.base.is_function()
        && pointer.program_type() == ProgramType::FunctionPointer(CallbackSignature::UNSPECIFIED)
    {
        return Some(ProgramValue::typed_pointer(
            pointer.address().clone(),
            ProgramType::FunctionPointer(signature),
        ));
    }

    match (target_type, value) {
        (ProgramType::Bool, ProgramValue::Bool(value)) => Some(ProgramValue::Bool(value)),
        // Integer to `Bool` (Stage 5): the test `value != 0`, or a non-null
        // test for a pointer.
        (
            ProgramType::Bool,
            value @ (crate::kernel::integer64_c_value!(_) | ProgramValue::Pointer(_)),
        ) => crate::kernel::StoredConditionTerm::nonzero_test(&value)
            .map(ProgramValue::of_stored_bool),
        // Rule C1: a `Bool` read as an integer is its cast at the target's
        // format, 1 when it holds and 0 otherwise.
        (
            target @ (ProgramType::Int8
            | ProgramType::Int16
            | ProgramType::Int32
            | ProgramType::UInt8
            | ProgramType::UInt16
            | ProgramType::UInt32
            | ProgramType::Int64
            | ProgramType::UInt64),
            ProgramValue::Bool(word),
        ) => {
            if target == ProgramType::UInt64 {
                return RetainedUInt64::from_boolean(&word).map(ProgramValue::UInt64);
            }
            ProgramValue::from_bitvector_term(
                target,
                OldMachineTerm::bool_word_as(
                    MachineIntegerType::from_program_type(target)?,
                    word.old_form(),
                ),
            )
        }
        // C's widening between narrow formats is a conversion node of the
        // destination's width, as the source writes it.
        (ProgramType::Int16, ProgramValue::Int8(value)) => {
            let destination = MachineIntegerType::Int16;
            crate::kernel::wrap_exact_machine_value(
                destination,
                OldMachineTerm::machine_integer_cast(
                    MachineIntegerType::Int8,
                    destination,
                    value.export_written_word()?,
                ),
            )
        }
        (ProgramType::Int16, ProgramValue::UInt8(value)) => {
            let destination = MachineIntegerType::Int16;
            crate::kernel::wrap_exact_machine_value(
                destination,
                OldMachineTerm::machine_integer_cast(
                    MachineIntegerType::UInt8,
                    destination,
                    value.export_written_word()?,
                ),
            )
        }
        (ProgramType::UInt16, ProgramValue::UInt8(value)) => {
            let destination = MachineIntegerType::UInt16;
            crate::kernel::wrap_exact_machine_value(
                destination,
                OldMachineTerm::machine_integer_cast(
                    MachineIntegerType::UInt8,
                    destination,
                    value.export_written_word()?,
                ),
            )
        }
        (
            target @ (ProgramType::Int8
            | ProgramType::UInt8
            | ProgramType::Int16
            | ProgramType::UInt16
            | ProgramType::Int32
            | ProgramType::UInt32
            | ProgramType::Int64
            | ProgramType::UInt64),
            value @ crate::kernel::integer64_c_value!(_),
        ) => convert_program_integer(value, target, conversion, obligations, assumptions),
        (ProgramType::Float32, ProgramValue::Float32(value)) => Some(ProgramValue::Float32(value)),
        (ProgramType::Float32, ProgramValue::Float64(value)) => {
            let format = crate::kernel::KernelFloatType::Float32;
            if let Some(bits) =
                crate::kernel::FloatOperandView::Shared(value.root()).constant_bits()
            {
                use crate::kernel::primitives::float_conversion::float64_to_float32_bits;
                return Some(
                    format
                        .retain(format.literal_from_bits(u64::from(float64_to_float32_bits(bits)))),
                );
            }
            let converted =
                KernelTerm::float_convert(format, ProgramType::Float64, value.root().clone())
                    .ok()?;
            Some(format.retain(converted))
        }
        (ProgramType::Float64, ProgramValue::Float64(value)) => Some(ProgramValue::Float64(value)),
        (ProgramType::Float64, ProgramValue::Float32(value)) => {
            let format = crate::kernel::KernelFloatType::Float64;
            if let Some(bits) =
                crate::kernel::FloatOperandView::Shared(value.root()).constant_bits()
            {
                use crate::kernel::primitives::float_conversion::float32_to_float64_bits;
                return Some(
                    format.retain(format.literal_from_bits(float32_to_float64_bits(bits as u32))),
                );
            }
            let converted =
                KernelTerm::float_convert(format, ProgramType::Float32, value.root().clone())
                    .ok()?;
            Some(format.retain(converted))
        }
        (
            target @ (ProgramType::Float32 | ProgramType::Float64),
            value @ (crate::kernel::integer64_c_value!(_)),
        ) => integer_to_float_value(value, target),
        (
            target @ (ProgramType::Int8
            | ProgramType::Int16
            | ProgramType::Int32
            | ProgramType::UInt8
            | ProgramType::UInt16
            | ProgramType::UInt32
            | ProgramType::Int64
            | ProgramType::UInt64),
            ProgramValue::Float32(value),
        ) => {
            if let Some(bits) =
                crate::kernel::FloatOperandView::Shared(value.root()).constant_bits()
            {
                float32_to_integer_value(bits as u32, target)
            } else {
                float_to_integer_conversion_value(
                    value.old_form().clone(),
                    ProgramType::Float32,
                    target,
                    obligations,
                    assumptions,
                )
            }
        }
        (
            target @ (ProgramType::Int8
            | ProgramType::Int16
            | ProgramType::Int32
            | ProgramType::UInt8
            | ProgramType::UInt16
            | ProgramType::UInt32
            | ProgramType::Int64
            | ProgramType::UInt64),
            ProgramValue::Float64(value),
        ) => {
            if let Some(bits) =
                crate::kernel::FloatOperandView::Shared(value.root()).constant_bits()
            {
                float64_to_integer_value(bits, target)
            } else {
                float_to_integer_conversion_value(
                    value.old_form().clone(),
                    ProgramType::Float64,
                    target,
                    obligations,
                    assumptions,
                )
            }
        }
        _ => None,
    }
}

/// Converts an integer into a narrower type, or between the two
/// signednesses of one width.
///
/// C's conversion ([`IntegerConversion::Modular`]) is what GCC and Clang do
/// on every target Click models: the destination's value congruent to the
/// source's modulo 2^N (C11 6.3.1.3p2 for an unsigned destination, GCC's
/// documented implementation-defined choice for a signed one). It owes
/// nothing. Into a one- or two-byte type the result is the typed conversion
/// node, never a re-tagged carrier, so a value outside the destination range
/// cannot masquerade as one inside it. Inside that range the node denotes
/// its operand: the reasoning layer replaces it by the operand's carrier
/// once the context proves the range (`narrowed_cast_identity`), in search
/// and checker alike. A byte converted from an unsigned byte is the
/// one-byte-one-name signed read of that byte, `OldMachineTerm::signed_byte`.
/// Into `int32` the low word already is the value modulo 2^32, and into
/// `int64` the same 64 bits read as signed.
///
/// A specification's conversion ([`IntegerConversion::Checked`]) files the
/// same range conditions as obligations. Its result is the same conversion
/// node, and its caller files the node's identity with its operand, which
/// holds exactly where those obligations do.
fn narrow_integer(
    value: ProgramValue,
    target: ProgramType,
    policy: IntegerConversion,
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Option<ProgramValue> {
    let source = MachineIntegerType::from_program_type(value.program_type())?;
    let destination = MachineIntegerType::from_program_type(target)?;
    let (_, operand) = value.written_integer_operand()?;
    use crate::kernel::machine_integer::conversion;
    // The conversion table says what this conversion owes; its term is the
    // table's whatever the policy.
    let checked = conversion::lower(source, destination, policy.policy()).owes_range;
    let written_bound = |format, relation, right: OldMachineTerm| {
        StoredConditionTerm::written_machine_comparison(
            format,
            relation,
            [operand, MachineOperandView::Old(&right)],
        )
    };
    let finish = || checked_c_integer_value(&value, source, destination);
    match destination {
        MachineIntegerType::Int32 => {
            if checked {
                let bounds = if source == MachineIntegerType::UInt64 {
                    vec![(
                        written_bound(
                            MachineIntegerType::UInt64,
                            CompareRelation::LessEqual,
                            OldMachineTerm::uint64_constant(i32::MAX as u64),
                        ),
                        "int32 narrowing upper bound",
                    )]
                } else {
                    vec![
                        (
                            written_bound(
                                MachineIntegerType::Int64,
                                CompareRelation::GreaterEqual,
                                OldMachineTerm::int64_constant(i64::from(i32::MIN)),
                            ),
                            "int32 narrowing lower bound",
                        ),
                        (
                            written_bound(
                                MachineIntegerType::Int64,
                                CompareRelation::LessEqual,
                                OldMachineTerm::int64_constant(i64::from(i32::MAX)),
                            ),
                            "int32 narrowing upper bound",
                        ),
                    ]
                };
                for (condition, context) in bounds {
                    add_narrowing_bound_obligation(obligations, assumptions, condition, context)?;
                }
            }
            finish()
        }
        MachineIntegerType::Int64 => {
            if checked {
                add_narrowing_bound_obligation(
                    obligations,
                    assumptions,
                    written_bound(
                        MachineIntegerType::UInt64,
                        CompareRelation::LessEqual,
                        OldMachineTerm::uint64_constant(i64::MAX as u64),
                    ),
                    "int64 narrowing upper bound",
                )?;
            }
            finish()
        }
        _ if source == destination => finish(),
        // The node is the same whatever the context knows, so a smart search
        // and the checked trace of its steps produce one term; the identity
        // inside the range is reasoning (`narrowed_cast_identity`), never a
        // context-dependent choice of representation here.
        _ if !checked => finish(),
        _ => {
            // The range identity still builds the original written bounds.
            // A retained narrow value supplies its selected operand at that boundary.
            let term = match operand {
                MachineOperandView::Old(term) => std::borrow::Cow::Borrowed(term),
                MachineOperandView::Shared(_) if source.format().bits() <= 32 => {
                    operand.try_written_predicate_operand().ok()?
                }
                MachineOperandView::Shared(_) => return None,
            };
            let (bounds, _) =
                crate::kernel::assumptions::narrowed_cast_identity(&term, source, destination)?;
            for bound in bounds {
                let condition = bound.conditions.into_iter().next()?;
                add_narrowing_bound_obligation(
                    obligations,
                    assumptions,
                    condition,
                    narrowing_context(destination, bound.lower),
                )?;
            }
            // The result is the conversion node, the canonical carrier of the
            // destination. Inside the range the obligations above require,
            // it denotes its operand; the caller files that identity
            // (`checked_narrowing_identity`).
            finish()
        }
    }
}

/// The identity `to_integer(conv(v)) == to_integer(v)` of a checked
/// narrowing whose result `converted` is the conversion node of `source`,
/// and, for an operand of at most 32 bits, the word identity `conv(w) == w`.
///
/// A checked narrowing files its operand's destination-range bounds as the
/// path's obligations (`narrow_integer`), and inside that range the modular
/// conversion leaves the value unchanged. So the identity holds on every
/// path where the obligations do, which is every path that carries them;
/// it is a consequence of the step, as a narrow value's range is. The node
/// is the destination's canonical carrier, the sign or zero extension of
/// its value, and an operand word of at most 32 bits is likewise its own
/// value's extension, so inside the range the two words are equal. That is
/// the form a comparison of words takes, which a Rust narrow result's `==`
/// lowers to. A conversion that cannot change the value, or a folded
/// constant, has no node and files nothing.
pub(in crate::kernel) fn checked_narrowing_identity(
    source: &ProgramValue,
    converted: &ProgramValue,
) -> Vec<Proposition> {
    checked_narrowing_identity_readings(source, converted).unwrap_or_default()
}

fn checked_narrowing_identity_readings(
    source: &ProgramValue,
    converted: &ProgramValue,
) -> Option<Vec<Proposition>> {
    let (source_type, _) = source.numeric_value().written_integer_operand()?;
    let operand = crate::kernel::spec::program_value_bitvector_term(source)?;
    let (carrier, converted) = converted.written_integer_operand()?;
    if carrier.format().bits() >= 32 {
        return None;
    }
    let converted = converted.written_predicate_operand();
    let OldMachineTerm::Cast {
        spelling: MachineCastSpelling::Generic,
        value,
        from: cast_source,
        to: destination,
    } = converted.as_ref()
    else {
        return None;
    };
    // The conversion names the operand as written, σ included.
    if *cast_source != source_type || value.as_ref() != &operand {
        return None;
    }

    let observed = IntegerTerm::from_machine(*destination, converted.as_ref().clone())?;
    let original = IntegerTerm::from_machine(source_type, operand.clone())?;
    let mut identities = vec![Proposition::condition_is(
        crate::kernel::IntegerComparisonOperator::Equal.condition(observed, original),
        true,
    )];
    if source_type.format().bits() <= 32 {
        // The narrow result is a value of its own width; its widening is the
        // operand's word, itself widened when the operand is narrow too.
        let word = |ty: MachineIntegerType, term: &OldMachineTerm| {
            if ty.format().bits() < 32 {
                OldMachineTerm::machine_integer_cast(ty, MachineIntegerType::Int32, term.clone())
            } else {
                term.clone()
            }
        };
        identities.push(Proposition::condition_is(
            StoredConditionTerm::int32_equal(
                word(*destination, converted.as_ref()),
                word(source_type, &operand),
            ),
            true,
        ));
    }
    Some(identities)
}

/// Files one bound of a checked integer narrowing conversion as the
/// obligation the conversion owes.
///
/// A bound the facts refute is filed as well: the conversion then yields its
/// value under an obligation no proof discharges, and the proof reports that
/// bound against the facts that refute it. Narrowing sites construct the
/// comparison without constant folding, so a failed bound still spells its
/// value and endpoint rather than just `false`; constants owe the same
/// obligation.
fn add_narrowing_bound_obligation(
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
    condition: StoredConditionTerm,
    context: &'static str,
) -> Option<()> {
    if retains_written_statement_domains(assumptions) {
        obligations.push(
            ProofObligation::verification_condition(Proposition::condition_is(condition, true))
                .with_context(context)
                .with_statement_entry_required(true),
        );
        return Some(());
    }
    if add_proof_obligation_with_context(
        obligations,
        assumptions,
        Proposition::condition_is(condition.clone(), true),
        Some(context),
    )
    .is_some()
    {
        return Some(());
    }
    obligations.push(ProofObligation::condition(condition, true).with_context(context));
    Some(())
}

fn narrowing_context(destination: MachineIntegerType, lower: bool) -> &'static str {
    match (destination, lower) {
        (MachineIntegerType::UInt8, true) => "uint8 narrowing lower bound",
        (MachineIntegerType::UInt8, false) => "uint8 narrowing upper bound",
        (MachineIntegerType::Int8, true) => "int8 narrowing lower bound",
        (MachineIntegerType::Int8, false) => "int8 narrowing upper bound",
        (MachineIntegerType::Int16, true) => "int16 narrowing lower bound",
        (MachineIntegerType::Int16, false) => "int16 narrowing upper bound",
        (MachineIntegerType::UInt16, true) => "uint16 narrowing lower bound",
        (MachineIntegerType::UInt16, false) => "uint16 narrowing upper bound",
        _ => "integer narrowing bound",
    }
}

pub(in crate::kernel) fn cast_program_value_to_type(
    value: ProgramValue,
    target_type: ProgramType,
    conversion: IntegerConversion,
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Result<ProgramValue, RuntimeError> {
    cast_program_value_to_type_with_integer_origin(
        value,
        target_type,
        conversion,
        obligations,
        assumptions,
        None,
    )
}

/// A pointer conversion, written or implicit. C11 6.3.2.3p7 gives one
/// conversion a meaning of its own: converting to a character pointer forms
/// a view of the object's bytes. That view spans the allocation (TS 6010's
/// provenance granularity), so it is not bounded by the member the operand
/// was formed from. A conversion between character types keeps the existing
/// view, and every other conversion, including to `void *`, keeps the value
/// (`design/pointer-model.md`).
///
/// Click's untyped [`ProgramType::Pointer`] is not a C type, so a cast to or
/// from it is no C conversion: it keeps the value and forms no byte view.
pub(in crate::kernel) fn cast_pointer_value(pointer: Pointer, target_type: ProgramType) -> Pointer {
    let forms_byte_view = is_character_pointer(target_type)
        && !is_character_pointer(pointer.program_type())
        && pointer.program_type() != ProgramType::Pointer;
    let pointer = pointer.with_type(target_type);
    if forms_byte_view {
        pointer.with_root_bounds()
    } else {
        pointer
    }
}

/// A pointer to a structure's initial member, converted to the structure's
/// type, points to the structure (C11 6.7.2.1p15). When the operand's array
/// object is a member starting at its address and narrower than the struct,
/// the result's array object is the `size` bytes of the struct there. An
/// operand whose bounds are not yet known keeps them: they remain the opaque
/// domain the bounds evidence of each access decides. Whether such a struct exists
/// is the effective-type question each access through the result already
/// asks (C11 6.5p7). Any other operand keeps its value: a pointer inside a
/// member is not an initial member's, and an array object that already
/// covers the struct, such as an allocation used as an array of it, is not
/// narrowed.
fn struct_view_of_initial_member(pointer: Pointer, size: u32) -> Pointer {
    if pointer.is_null() || pointer.address().base.is_function() {
        return pointer;
    }
    match pointer.bounds() {
        Some(bounds)
            if bounds.start() == pointer.address()
                && bounds.constant_width().is_some_and(|width| width < size) =>
        {
            let start = pointer.address().clone();
            pointer.with_bounds(Some(SubobjectBounds::constant(start, size)))
        }
        _ => pointer,
    }
}

fn is_character_pointer(program_type: ProgramType) -> bool {
    matches!(
        program_type,
        ProgramType::UInt8Pointer | ProgramType::Int8Pointer
    )
}

fn lp64_cast_is_null(
    word: MachineOperandView<'_>,
    assumptions: &PureFactContext,
    fact_choice: &'static str,
) -> bool {
    if word.written_unsigned64_constant() == Some(0) {
        return true;
    }
    let zero = StoredConditionTerm::pointer_word_is_zero(word);
    if assumptions.decide_boolean_operand(zero.producer_view()) == Some(true) {
        crate::kernel::fact_stability::chosen_by_facts(fact_choice);
        true
    } else {
        false
    }
}

/// Cast a plain LP64 word without treating its numeric facts as provenance.
/// Logical casts can use their exact borrowed operand without building a
/// public machine value or inventing a fresh pointer identity.
pub(in crate::kernel) fn cast_plain_lp64_operand_to_pointer(
    term: MachineOperandView<'_>,
    target_type: ProgramType,
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
    integer_pointer_origin: Option<Address>,
) -> Result<ProgramValue, RuntimeError> {
    if lp64_cast_is_null(
        term,
        assumptions,
        "null pointer from a fact that the word is zero",
    ) {
        return Ok(ProgramValue::typed_pointer(Address::null(), target_type));
    }
    // Numeric tag equations recover coordinates and source object class,
    // never the original provenance or bounds.
    match super::pointer_tags::cast_tagged_address_to_pointer_view(
        term, assumptions, obligations, target_type,
    ) {
        Ok(Some(pointer)) if pointer.address() == &Address::null() => Ok(ProgramValue::Pointer(pointer)),
        Ok(Some(pointer)) => {
            let origin = integer_pointer_origin.ok_or_else(|| RuntimeError::PointerConversion(
                "integer-to-pointer cast requires a complete representation or a fresh cast identity".into(),
            ))?;
            Ok(ProgramValue::Pointer(Pointer::new(origin, target_type)
                .with_address(pointer.address().clone())
                .with_declared_object_class(pointer.object_class())))
        }
        Ok(None) => Err(RuntimeError::PointerConversion(
            "integer-to-pointer cast requires an unchanged pointer representation, a recorded address, or zero".to_string(),
        )),
        Err(message) => Err(RuntimeError::PointerConversion(message)),
    }
}

fn cast_program_value_to_type_with_integer_origin(
    value: ProgramValue,
    target_type: ProgramType,
    conversion: IntegerConversion,
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
    integer_pointer_origin: Option<Address>,
) -> Result<ProgramValue, RuntimeError> {
    // A cast keeps a wide pointer's count: a slice pointer retypes only to
    // another slice pointer type, as Rust's `as` between `*const [T]` and
    // `*const [U]` does. A cast never builds a slice from a thin pointer or
    // an integer, and never drops a slice's count
    // (`design/rust-slice-values.md`, "Representation").
    let wide_source = matches!(&value, ProgramValue::Pointer(pointer) if pointer.is_wide());
    if wide_source || target_type.is_slice_pointer() {
        return match value {
            ProgramValue::Pointer(pointer) if wide_source && target_type.is_slice_pointer() => {
                Ok(ProgramValue::Pointer(pointer.with_type(target_type)))
            }
            _ => Err(RuntimeError::ThinPointerRequired {
                operation: if wide_source {
                    "a cast of a slice"
                } else {
                    "a cast to a slice pointer type"
                },
            }),
        };
    }
    if target_type.is_pointer() {
        match value {
            ProgramValue::PointerInteger(record)
                if !matches!(target_type, ProgramType::FunctionPointer(_)) =>
            {
                // Numeric observations cannot choose the representation carrier.
                // A checked tagged value must have its tag removed before use.
                let pointer = match record.kind {
                    PointerIntegerKind::Exact => *record.pointer,
                    PointerIntegerKind::Word {
                        changed_bits,
                        unchecked,
                    } => {
                        if changed_bits != 0 {
                            return Err(RuntimeError::PointerConversion(
                                "integer-to-pointer cast requires modified tag bits cleared".into(),
                            ));
                        }
                        // Facts only discharge or refute the recorded checks;
                        // the pointer below never depends on them.
                        for check in &unchecked {
                            super::pointer_tags::discharge_word_tag_check(
                                check,
                                assumptions,
                                obligations,
                            )
                            .map_err(RuntimeError::PointerConversion)?;
                        }
                        // A logical cast must name the same value before its
                        // own relationship is assumed. Numeric address choices
                        // belong to execution, never to this carrier's name.
                        record.pointer.with_address(
                            Address::from_numeric_program_word(&record.numeric)
                                .ok_or(RuntimeError::TypeMismatch)?,
                        )
                    }
                    PointerIntegerKind::Tagged => {
                        let (_, bits) = record
                            .numeric
                            .written_integer_operand()
                            .ok_or(RuntimeError::TypeMismatch)?;
                        let recovered = super::pointer_tags::cast_tagged_address_to_pointer_view(
                            bits,
                            assumptions,
                            obligations,
                            target_type,
                        )
                        .map_err(RuntimeError::PointerConversion)?;
                        if recovered.as_ref().map(Pointer::address)
                            != Some(record.pointer.address())
                        {
                            return Err(RuntimeError::PointerConversion(
                                "integer-to-pointer cast requires the original pointer with its tag cleared".into(),
                            ));
                        }
                        *record.pointer
                    }
                };
                return Ok(ProgramValue::Pointer(pointer.with_type(target_type)));
            }
            ProgramValue::Pointer(pointer) => {
                return Ok(ProgramValue::Pointer(cast_pointer_value(
                    pointer,
                    target_type,
                )));
            }
            // An address without a complete representation record reconstructs
            // an opaque provenance. Numeric facts cannot supply pointer bounds.
            value @ (ProgramValue::UInt64(_) | ProgramValue::Int64(_))
                if !matches!(target_type, ProgramType::FunctionPointer(_)) =>
            {
                let (_, term) = value.written_integer_operand().expect("plain LP64 operand");
                return cast_plain_lp64_operand_to_pointer(
                    term,
                    target_type,
                    obligations,
                    assumptions,
                    integer_pointer_origin,
                );
            }
            value => {
                return coerce_program_value_to_type_as(
                    value,
                    target_type,
                    conversion,
                    obligations,
                    assumptions,
                )
                .ok_or(RuntimeError::TypeMismatch);
            }
        }
    }
    if let ProgramValue::Pointer(pointer) = &value {
        // Pointer-to-integer conversion under LP64: the integer is the
        // pointer's address term, which keeps the exact source pointer. Null
        // is the integer zero; function addresses are not modeled.
        if !matches!(target_type, ProgramType::UInt64 | ProgramType::Int64) {
            return Err(RuntimeError::PointerConversion(
                "pointer-to-integer cast requires a 64-bit integer type under the LP64 \
                 profile; a narrower integer cannot hold a pointer"
                    .to_string(),
            ));
        }
        if pointer.base.is_function()
            || matches!(pointer.program_type(), ProgramType::FunctionPointer(_))
        {
            return Err(RuntimeError::PointerConversion(
                "function addresses do not convert to integers".to_string(),
            ));
        }
        let numeric = if target_type == ProgramType::UInt64 {
            ProgramValue::UInt64(RetainedUInt64::from_pointer_address(pointer))
        } else {
            let root = KernelTerm::rewritten_integer_address(
                MachineIntegerType::Int64,
                pointer.address(),
                pointer.object_class(),
            );
            ProgramValue::Int64(
                crate::kernel::RetainedInt64::from_operator_result(root)
                    .map_err(|_| RuntimeError::TypeMismatch)?,
            )
        };
        return Ok(ProgramValue::PointerInteger(PointerIntegerValue {
            numeric: Box::new(numeric),
            pointer: Box::new(pointer.clone()),
            kind: PointerIntegerKind::Exact,
        }));
    }
    coerce_program_value_to_type_as(value, target_type, conversion, obligations, assumptions)
        .ok_or(RuntimeError::TypeMismatch)
}

/// The undefined behavior of operating on `value` when it is a pointer into
/// an allocation the current state has freed.
///
/// C11 6.2.4p2 makes a pointer's value indeterminate when its pointee's
/// lifetime ends, and Annex J.2 lists using such a value as undefined. Reading
/// the pointer out of a cell, storing it, or passing or returning it as a
/// pointer is not such a use in Click's model; comparing it (with anything,
/// null included), subtracting or offsetting it, testing its truth, or
/// converting it to an integer or `_Bool` (by a cast, or implicitly at an
/// assignment, a `return`, or a call argument) is. The evidence is positive: the pointer's own block holds an
/// exact deallocated base or an offset into one (see
/// [`SymbolicMemory::deallocated_heap_allocation_holding`]). A pointer whose block
/// is neither shown freed nor shown live keeps its ordinary meaning.
pub(in crate::kernel) fn freed_pointer_use(
    state: &ExecutionState,
    value: &ProgramValue,
    assumptions: &PureFactContext,
) -> Option<UndefinedBehavior> {
    let ProgramValue::Pointer(pointer) = value else {
        return None;
    };
    freed_shared_pointer_use(state, pointer.shared(), assumptions)
}

/// [`freed_pointer_use`] for a retained pointer handle, read in place.
pub(in crate::kernel) fn freed_shared_pointer_use(
    state: &ExecutionState,
    pointer: &crate::kernel::SharedPointer,
    assumptions: &PureFactContext,
) -> Option<UndefinedBehavior> {
    let address = &pointer.node().address;
    if address.is_null()
        || address.atom().is_function()
        || state.memory().heap_has_no_deallocations()
    {
        return None;
    }
    // The freed bases are written addresses; an observation key's inline
    // call block takes its written identity here, as the pointer's export did.
    let address = address.export().expect("retained pointer address");
    state
        .memory()
        .deallocated_heap_allocation_holding(&address, assumptions)?;
    Some(UndefinedBehavior::FreedPointerUse)
}

/// Refuses each value path whose value is a pointer into a freed allocation;
/// see [`freed_pointer_use`]. Every other path is kept as it is.
pub(in crate::kernel) fn refuse_freed_pointer_value_paths(
    state: &ExecutionState,
    paths: Vec<ExpressionPath>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    if state.memory().heap_has_no_deallocations() {
        return paths;
    }
    paths
        .into_iter()
        .map(|path| match &path.outcome {
            ExpressionOutcome::Value(value) => match freed_pointer_use(state, value, assumptions) {
                Some(undefined_behavior) => ExpressionPath {
                    outcome: ExpressionOutcome::UndefinedBehavior(undefined_behavior),
                    ..path
                },
                None => path,
            },
            _ => path,
        })
        .collect()
}

/// Evaluates a controlling expression whose value will be tested for truth
/// (`if`, loops, `?:`, `!`, `&&`, `||`, `assert`). Testing a freed pointer's
/// truth compares it with null, so such a value is refused here; see
/// [`freed_pointer_use`].
pub(in crate::kernel) fn evaluate_program_condition_paths(
    state: &ExecutionState,
    condition: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    Ok(
        evaluate_retained_condition_paths(state, condition, assumptions, budget)?
            .into_iter()
            .map(ExecutionValuePath::into_native)
            .collect(),
    )
}

pub(in crate::kernel) fn evaluate_retained_condition_paths(
    state: &ExecutionState,
    condition: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExecutionValuePath>> {
    let mut paths = evaluate_expression_value_paths(state, condition, assumptions, budget)?;
    for path in &mut paths {
        let ExpressionOutcome::Value(value) = &path.outcome else {
            continue;
        };
        let Some(pointer) = value.pointer() else {
            continue;
        };
        if !state.memory().heap_has_no_deallocations()
            && let Some(error) =
                retained_expression::freed_expression_value_pointer_use(state, value, assumptions)
        {
            path.outcome = ExpressionOutcome::UndefinedBehavior(error);
        } else if pointer.is_wide() {
            path.outcome = ExpressionOutcome::RuntimeError(RuntimeError::ThinPointerRequired {
                operation: "a truth test",
            });
        }
    }
    Ok(paths)
}

pub(in crate::kernel) fn coerce_program_null_pointer_constant(
    value: ProgramValue,
    target_type: ProgramType,
) -> Option<ProgramValue> {
    if target_type.accepts(&value) {
        return Some(match value {
            ProgramValue::Pointer(pointer) => ProgramValue::Pointer(pointer.with_type(target_type)),
            value => value,
        });
    }
    match (target_type, value) {
        (target_type, ProgramValue::Int32(literal_word))
            if let Some(0) =
                MachineOperandView::Shared(literal_word.operand_root()).written_word32_bits()
                && target_type.is_pointer() =>
        {
            Some(ProgramValue::typed_pointer(Address::null(), target_type))
        }
        _ => None,
    }
}

/// Explicit compatibility boundary for consumers that still require native values.
pub(in crate::kernel) fn evaluate_program_expression_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    Ok(
        evaluate_expression_value_paths(state, expression, assumptions, budget)?
            .into_iter()
            .map(|path| path.map_value(crate::kernel::execution_value::ExecutionValue::into_native))
            .collect(),
    )
}

/// A wide scalar carries either a variable or a value produced at its own
/// 128-bit format. This also applies to literals substituted into a program.
pub(super) fn valid_expression_carrier(value: &ProgramValue) -> bool {
    !matches!(value, ProgramValue::Int128(_) | ProgramValue::UInt128(_))
        || value.program_type().accepts(value)
}

pub(super) fn evaluate_native_expression_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    budget.consume_expression_step()?;
    let mut paths = match expression {
        ProgramExpression::Value(value) if value.program_type() == ProgramType::Void => {
            vec![ExpressionPath {
                outcome: ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
                facts: Vec::new().into(),
                obligations: Vec::new(),
            }]
        }
        ProgramExpression::Value(value) => {
            // A value the kernel substituted into an expression is introduced
            // to it here, as a read introduces a stored one.
            let mut facts = ExecutionFacts::new();
            super::expression::add_retained_local_range_facts(
                &mut facts,
                assumptions,
                value.value(),
            );
            vec![ExpressionPath {
                outcome: ExpressionOutcome::Value(value.old_form().clone()),
                facts,
                obligations: Vec::new(),
            }]
        }
        ProgramExpression::Variable(name)
            if state.locals.binding(name).is_none()
                && name
                    .static_id()
                    .and_then(|id| id.metadata())
                    .is_some_and(|metadata| {
                        metadata.aggregate || metadata.array_shape.is_some()
                    }) =>
        {
            let metadata = name
                .static_id()
                .and_then(|id| id.metadata())
                .expect("prepared static object");
            let pointer_type = if metadata.aggregate {
                ProgramType::UInt8Pointer
            } else {
                metadata
                    .program_type
                    .array_element_type()
                    .and_then(ProgramType::pointer_to)
                    .expect("static scalar array element has a pointer type")
            };
            vec![ExpressionPath {
                outcome: ExpressionOutcome::Value(ProgramValue::typed_pointer(
                    SymbolicMemory::global_pointer(name),
                    pointer_type,
                )),
                facts: Vec::new().into(),
                obligations: Vec::new(),
            }]
        }
        ProgramExpression::Variable(name)
            if state.locals.is_array_object(name) || state.locals.is_aggregate_object(name) =>
        {
            let pointer = state
                .locals
                .slot(name)
                .expect("array binding must carry a stack slot")
                .clone();
            vec![ExpressionPath {
                outcome: if state.memory().has_block(&pointer.base) {
                    ExpressionOutcome::Value(ProgramValue::typed_pointer(
                        pointer,
                        if state.locals.is_aggregate_object(name) {
                            ProgramType::UInt8Pointer
                        } else {
                            state
                                .locals
                                .object_type(name)
                                .and_then(ProgramType::pointer_to)
                                .unwrap_or(ProgramType::Int32Pointer)
                        },
                    ))
                } else {
                    ExpressionOutcome::RuntimeError(RuntimeError::UnboundVariable(name.to_string()))
                },
                facts: Vec::new().into(),
                obligations: Vec::new(),
            }]
        }
        ProgramExpression::Variable(_) => {
            read_program_lvalue_expression_paths(state, expression, assumptions, budget)?
        }
        // The term this statement's own call step returned.
        ProgramExpression::StringLiteral(identity) => vec![ExpressionPath {
            outcome: state
                .literal_values
                .get(identity)
                .map(|value| ExpressionOutcome::Value(value.native().into_owned()))
                .unwrap_or_else(|| {
                    ExpressionOutcome::RuntimeError(RuntimeError::UnboundVariable(
                        identity.to_string(),
                    ))
                }),
            facts: Vec::new().into(),
            obligations: Vec::new(),
        }],
        ProgramExpression::StepResult { step, .. } => vec![ExpressionPath {
            outcome: match state
                .step_results
                .as_ref()
                .and_then(|results| results.get(step))
            {
                Some(value) => ExpressionOutcome::Value(value.native().into_owned()),
                None => ExpressionOutcome::RuntimeError(RuntimeError::UnboundVariable(format!(
                    "the result of step {step}, read before the step ran"
                ))),
            },
            facts: Vec::new().into(),
            obligations: Vec::new(),
        }],
        ProgramExpression::FunctionAddress(name) => vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(ProgramValue::typed_pointer(
                Address::function(name.clone()),
                ProgramType::FunctionPointer(CallbackSignature::UNSPECIFIED),
            )),
            facts: Vec::new().into(),
            obligations: Vec::new(),
        }],
        ProgramExpression::Cast {
            expression,
            target_type,
            integer_mode,
            pointee_struct: _,
            pointee_struct_size,
            // The pointee's volatility belongs to an access through the
            // result, which carries it from its own lvalue type.
            pointee_volatile: _,
            pointee_constant: _,
            explicit_qualification,
        } => evaluate_program_cast_paths(
            state,
            expression,
            *target_type,
            *integer_mode,
            *pointee_struct_size,
            *explicit_qualification,
            assumptions,
            budget,
        )?,
        ProgramExpression::Ternary {
            condition,
            then_branch,
            else_branch,
        } => evaluate_program_conditional_paths(
            state,
            condition,
            then_branch,
            else_branch,
            assumptions,
            budget,
        )?,
        ProgramExpression::Negate(expression) => {
            evaluate_program_negate_paths(state, expression, assumptions, budget)?
        }
        ProgramExpression::FloatNegate(expression) => {
            super::retained_expression::float_negate_paths(state, expression, assumptions, budget)?
                .into_iter()
                .map(ExpressionPath::into_native)
                .collect()
        }
        ProgramExpression::EnumConstruct {
            enum_type,
            variant,
            fields,
        } => evaluate_program_enum_construct_paths(
            state,
            *enum_type,
            variant,
            fields,
            assumptions,
            budget,
        )?
        .into_iter()
        .map(ExpressionPath::into_native)
        .collect(),
        ProgramExpression::EnumField {
            value,
            variant,
            index,
        } => evaluate_program_enum_field_paths(state, value, variant, *index, assumptions, budget)?
            .into_iter()
            .map(ExpressionPath::into_native)
            .collect(),
        ProgramExpression::EnumIs { value, variant } => {
            evaluate_program_enum_is_paths(state, value, variant, assumptions, budget)?
        }
        ProgramExpression::SliceLength(slice) => evaluate_program_slice_component_paths(
            state,
            slice,
            "`.len()`",
            |slice| slice.retained_element_count().map(ProgramValue::UInt64),
            assumptions,
            budget,
        )?,
        ProgramExpression::SliceData(slice) => evaluate_program_slice_component_paths(
            state,
            slice,
            "`.as_ptr()`",
            |slice| Some(ProgramValue::Pointer(slice.as_ptr())),
            assumptions,
            budget,
        )?,
        ProgramExpression::SliceFromRawParts { data, count } => {
            evaluate_program_value_binary_paths(
                state,
                data,
                count,
                assumptions,
                budget,
                |data, count, facts, obligations| {
                    vec![ExpressionPath {
                        outcome: crate::kernel::spec::slice_from_raw_parts_outcome(data, count),
                        facts,
                        obligations,
                    }]
                },
            )?
        }
        ProgramExpression::FloatClassification {
            expression,
            classification,
        } => evaluate_program_float_classification_paths(
            state,
            expression,
            *classification,
            assumptions,
            budget,
        )?,
        ProgramExpression::AddressOf(target)
            if retains_written_statement_domains(assumptions)
                && let ProgramExpression::Index(base, index) = target.as_ref() =>
        {
            retained_expression::evaluate_index_address_paths(
                state,
                target,
                [base, index],
                retained_expression::PointerResultUse::Value,
                assumptions,
                budget,
            )?
        }
        ProgramExpression::AddressOf(target) => {
            address_of_lvalue_paths(state, target, assumptions, budget)?
        }
        ProgramExpression::CheckedObjectAddress(target) => {
            let width = program_expression_lvalue_type(state, target)
                .map(|ty| ty.byte_width())
                .filter(|width| *width > 0);
            let mut paths = address_of_lvalue_paths(state, target, assumptions, budget)?;
            for path in &mut paths {
                if let ExpressionOutcome::Value(ProgramValue::Pointer(pointer)) = &path.outcome {
                    let Some(width) = width else {
                        path.outcome = ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch);
                        continue;
                    };
                    let outside_known_block = match (
                        pointer.address().offset.as_const(),
                        state
                            .memory()
                            .block_size(&pointer.address().base)
                            .and_then(|size| size.as_const()),
                    ) {
                        (Some(offset), Some(size)) => {
                            offset < 0
                                || offset
                                    .checked_add(i64::from(width))
                                    .is_none_or(|end| end > i64::from(size))
                        }
                        _ => false,
                    };
                    if pointer.address().is_in_null_block()
                        || outside_known_block
                        || state.memory().is_ended_local_address(pointer.address())
                        || state
                            .memory()
                            .is_deallocated_heap_address(pointer.address(), assumptions)
                    {
                        path.outcome =
                            ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::InvalidMemory);
                        continue;
                    }
                    let loadable = || {
                        Proposition::memory_loadable(
                            state.memory(),
                            state.memory_point(),
                            pointer.address().clone(),
                            OldMachineTerm::constant(width).into(),
                            false,
                        )
                    };
                    let context =
                        "reference binding requires live storage for the complete referent";
                    if retains_written_statement_domains(assumptions) {
                        if !state.memory().access_in_bounds(pointer.address(), width) {
                            path.obligations.push(
                                ProofObligation::verification_condition(loadable())
                                    .with_context(context)
                                    .with_statement_entry_required(true),
                            );
                        }
                        continue;
                    }
                    // A wide range states no loadable fact, which counts
                    // bytes in 32 bits. A held range that permits reading
                    // the whole referent is the same evidence of live
                    // storage, and is what a load of it would rest on.
                    if !assumptions.proves_memory_loadable(
                        state.memory(),
                        &state.memory_point(),
                        pointer.address(),
                        &OldMachineTerm::constant(width),
                    ) && state.resources().permits_memory_read(
                        pointer.address(),
                        width,
                        assumptions,
                    ) {
                        continue;
                    }
                    let _ = add_proof_obligation_with_context(
                        &mut path.obligations,
                        assumptions,
                        loadable(),
                        Some(context),
                    );
                }
            }
            paths
        }
        ProgramExpression::Subobject { pointer, width } => {
            evaluate_expression_value_paths(state, pointer, assumptions, budget)?
                .into_iter()
                .flat_map(|path| match path.outcome {
                    ExpressionOutcome::Value(ref value) if let Some(pointer) = value.pointer() => {
                        subobject_paths(
                            pointer.clone(),
                            *width,
                            path.facts,
                            path.obligations,
                            assumptions,
                            state.resources(),
                        )
                    }
                    ExpressionOutcome::Value(_) => vec![ExpressionPath {
                        outcome: ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
                        facts: path.facts,
                        obligations: path.obligations,
                    }],
                    outcome => vec![ExpressionPath {
                        outcome: outcome.map_value(|_| unreachable!("handled value path")),
                        facts: path.facts,
                        obligations: path.obligations,
                    }],
                })
                .collect()
        }
        ProgramExpression::PointerOffsetBytes { pointer, bytes } => {
            evaluate_expression_value_paths(state, pointer, assumptions, budget)?
                .into_iter()
                .flat_map(|path| match path.outcome {
                    ExpressionOutcome::Value(ref value) if let Some(pointer) = value.pointer() => {
                        pointer_offset_by_bytes_paths(
                            state,
                            pointer.clone(),
                            *bytes,
                            path.facts,
                            path.obligations,
                            assumptions,
                        )
                    }
                    ExpressionOutcome::Value(_) => vec![ExpressionPath {
                        outcome: ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
                        facts: path.facts,
                        obligations: path.obligations,
                    }],
                    outcome => vec![ExpressionPath {
                        outcome: outcome.map_value(|_| unreachable!("handled value path")),
                        facts: path.facts,
                        obligations: path.obligations,
                    }],
                })
                .collect()
        }
        ProgramExpression::LessThan(left, right) => evaluate_program_comparison_paths(
            state,
            left,
            right,
            assumptions,
            budget,
            ComparisonOperator::LessThan,
        )?,
        ProgramExpression::LessEqual(left, right) => evaluate_program_comparison_paths(
            state,
            left,
            right,
            assumptions,
            budget,
            ComparisonOperator::LessEqual,
        )?,
        ProgramExpression::GreaterThan(left, right) => evaluate_program_comparison_paths(
            state,
            left,
            right,
            assumptions,
            budget,
            ComparisonOperator::GreaterThan,
        )?,
        ProgramExpression::GreaterEqual(left, right) => evaluate_program_comparison_paths(
            state,
            left,
            right,
            assumptions,
            budget,
            ComparisonOperator::GreaterEqual,
        )?,
        ProgramExpression::Equal(left, right) => {
            evaluate_program_equal_paths(state, left, right, assumptions, budget)?
        }
        ProgramExpression::NotEqual(left, right) => {
            evaluate_program_not_equal_paths(state, left, right, assumptions, budget)?
        }
        ProgramExpression::Not(expression) => {
            evaluate_program_not_paths(state, expression, assumptions, budget)?
        }
        ProgramExpression::And(left, right) => {
            evaluate_program_logical_and_paths(state, left, right, assumptions, budget)?
        }
        ProgramExpression::Or(left, right) => {
            evaluate_program_logical_or_paths(state, left, right, assumptions, budget)?
        }
        ProgramExpression::Add(left, right) => {
            evaluate_program_add_paths(state, left, right, assumptions, budget)?
        }
        ProgramExpression::Subtract(left, right) => {
            evaluate_program_subtract_paths(state, left, right, assumptions, budget)?
        }
        ProgramExpression::Multiply(left, right) => evaluate_program_value_binary_paths(
            state,
            left,
            right,
            assumptions,
            budget,
            |left, right, facts, obligations| {
                apply_program_multiply(left, right, facts, obligations, assumptions)
            },
        )?,
        ProgramExpression::Divide(left, right) => evaluate_program_value_binary_paths(
            state,
            left,
            right,
            assumptions,
            budget,
            |left, right, facts, obligations| {
                apply_program_divide(left, right, facts, obligations, assumptions)
            },
        )?,
        ProgramExpression::Remainder(left, right) => evaluate_program_value_binary_paths(
            state,
            left,
            right,
            assumptions,
            budget,
            |left, right, facts, obligations| {
                apply_program_remainder(left, right, facts, obligations, assumptions)
            },
        )?,
        ProgramExpression::ShiftLeft(left, right) => evaluate_program_value_binary_paths(
            state,
            left,
            right,
            assumptions,
            budget,
            |left, right, facts, obligations| {
                apply_program_shift_left(left, right, facts, obligations, assumptions)
            },
        )?,
        ProgramExpression::RustShiftLeft(left, right) => evaluate_program_value_binary_paths(
            state,
            left,
            right,
            assumptions,
            budget,
            |left, right, facts, obligations| {
                apply_rust_shift_left(left, right, facts, obligations, assumptions)
            },
        )?,
        ProgramExpression::ShiftRight(left, right) => evaluate_program_value_binary_paths(
            state,
            left,
            right,
            assumptions,
            budget,
            |left, right, facts, obligations| {
                apply_program_shift_right(left, right, facts, obligations, assumptions)
            },
        )?,
        ProgramExpression::RustShiftRight(left, right) => evaluate_program_value_binary_paths(
            state,
            left,
            right,
            assumptions,
            budget,
            |left, right, facts, obligations| {
                apply_rust_shift_right(left, right, facts, obligations, assumptions)
            },
        )?,
        ProgramExpression::BitwiseAnd(left, right) => evaluate_program_value_binary_paths(
            state,
            left,
            right,
            assumptions,
            budget,
            |left, right, facts, obligations| {
                apply_program_bitwise_binary(
                    left,
                    right,
                    facts,
                    obligations,
                    assumptions,
                    BitwiseOperation::And,
                )
            },
        )?,
        ProgramExpression::BitwiseOr(left, right) => evaluate_program_value_binary_paths(
            state,
            left,
            right,
            assumptions,
            budget,
            |left, right, facts, obligations| {
                apply_program_bitwise_binary(
                    left,
                    right,
                    facts,
                    obligations,
                    assumptions,
                    BitwiseOperation::Or,
                )
            },
        )?,
        ProgramExpression::BitwiseXor(left, right) => evaluate_program_value_binary_paths(
            state,
            left,
            right,
            assumptions,
            budget,
            |left, right, facts, obligations| {
                apply_program_bitwise_binary(
                    left,
                    right,
                    facts,
                    obligations,
                    assumptions,
                    BitwiseOperation::Xor,
                )
            },
        )?,
        ProgramExpression::BitwiseNot(expression) => {
            let mut paths = Vec::new();
            for path in evaluate_program_expression_paths(state, expression, assumptions, budget)? {
                match path.outcome {
                    ExpressionOutcome::Value(value) => paths.extend(apply_program_bitwise_not(
                        value,
                        path.facts,
                        path.obligations,
                    )),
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
            paths
        }
        ProgramExpression::TypedLoad {
            pointer,
            value_type,
            ..
        } if let Some(element_type) = value_type.array_element_type() => {
            super::retained_expression::inline_array_address_paths(
                state,
                pointer,
                element_type,
                assumptions,
                budget,
            )?
            .into_iter()
            .map(ExpressionPath::into_native)
            .collect()
        }
        ProgramExpression::Load(_)
        | ProgramExpression::TypedLoad { .. }
        | ProgramExpression::Index(_, _) => {
            read_program_lvalue_expression_paths(state, expression, assumptions, budget)?
        }
    };
    // A wide wrapper cannot reinterpret a legacy word or arithmetic node.
    // Inspect the root only, including values read from locals or call results.
    for path in &mut paths {
        if let ExpressionOutcome::Value(value) = &path.outcome
            && !valid_expression_carrier(value)
        {
            path.outcome = ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch);
        }
    }
    budget.check_path_width(paths.len())?;
    for path in &paths {
        if let ExpressionOutcome::Value(value) = &path.outcome {
            crate::kernel::debug_assert_widths(
                "an evaluated expression",
                || crate::kernel::value_mismatch(value),
                value,
            );
        }
    }
    Ok(paths)
}

/// A Rust `Bool` value (Stage 5, decision D5): `expression`, a comparison,
/// `!` or connective, evaluated as the `Bool` it tests, with no path split
/// ([`ConditionValueScope`]). Its operands are evaluated as usual.
fn evaluate_bool_value_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    let paths = {
        let _condition_values = ConditionValueScope::enter();
        evaluate_expression_value_paths(state, expression, assumptions, budget)?
    };
    // A Rust comparison whose operands are written without a cast compares
    // values of one type; at 8 or 16 bits it is native at that type, so the
    // promoted comparison the evaluator built is read back as it (rule K8).
    // An operand written with `as` keeps the comparison at the cast's type.
    let native_comparison = match expression {
        ProgramExpression::Equal(left, right)
        | ProgramExpression::NotEqual(left, right)
        | ProgramExpression::LessThan(left, right)
        | ProgramExpression::LessEqual(left, right)
        | ProgramExpression::GreaterThan(left, right)
        | ProgramExpression::GreaterEqual(left, right) => {
            !matches!(left.as_ref(), ProgramExpression::Cast { .. })
                && !matches!(right.as_ref(), ProgramExpression::Cast { .. })
        }
        _ => false,
    };
    Ok(paths
        .into_iter()
        .map(|path| ExpressionPath {
            outcome: match path.outcome {
                ExpressionOutcome::Value(value) => retained_program_nonzero_test(&value)
                    .map(|condition| {
                        if native_comparison
                            && let Some(narrow) = condition.native_narrow_comparison()
                        {
                            return narrow;
                        }
                        condition
                    })
                    .map(ProgramValue::of_stored_bool)
                    .map(ExpressionOutcome::Value)
                    .unwrap_or(ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch)),
                outcome => outcome.map_value(|_| unreachable!("handled value path")),
            },
            facts: path.facts,
            obligations: path.obligations,
        })
        .collect())
}

/// A Rust operator on 8- or 16-bit values (`IntegerCastMode::NarrowArithmetic`):
/// Evaluate operands in order. Most operators build a native node at
/// `target_type`. Signed division and remainder check the narrow domain
/// and retain the promoted result's conversion.
fn evaluate_narrow_arithmetic_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    target_type: ProgramType,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    use crate::kernel::MachineBinaryOp as Op;
    let format = MachineIntegerType::from_program_type(target_type)
        .filter(|format| super::operators::is_narrow_format(*format));
    let outcome = |value: Option<ProgramValue>| match value {
        Some(value) => ExpressionOutcome::Value(value),
        None => ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
    };
    let (op, left, right) = match expression {
        ProgramExpression::Add(left, right) => (Op::Add, left, right),
        ProgramExpression::Subtract(left, right) => (Op::Subtract, left, right),
        ProgramExpression::Multiply(left, right) => (Op::Multiply, left, right),
        ProgramExpression::BitwiseAnd(left, right) => (Op::BitwiseAnd, left, right),
        ProgramExpression::BitwiseOr(left, right) => (Op::BitwiseOr, left, right),
        ProgramExpression::BitwiseXor(left, right) => (Op::BitwiseXor, left, right),
        ProgramExpression::ShiftLeft(left, right) => (Op::ShiftLeft, left, right),
        ProgramExpression::Divide(left, right) => (Op::Divide, left, right),
        ProgramExpression::Remainder(left, right) => (Op::Remainder, left, right),
        ProgramExpression::BitwiseNot(operand) => {
            return Ok(
                evaluate_program_expression_paths(state, operand, assumptions, budget)?
                    .into_iter()
                    .map(|path| ExpressionPath {
                        outcome: match path.outcome {
                            ExpressionOutcome::Value(value) => outcome(format.and_then(|format| {
                                super::operators::native_narrow_not(format, &value)
                            })),
                            outcome => outcome,
                        },
                        ..path
                    })
                    .collect(),
            );
        }
        _ => {
            return Ok(vec![ExpressionPath {
                outcome: outcome(None),
                facts: ExecutionFacts::new(),
                obligations: Vec::new(),
            }]);
        }
    };
    evaluate_program_value_binary_paths(
        state,
        left,
        right,
        assumptions,
        budget,
        |left, right, facts, obligations| {
            if matches!(op, Op::Divide | Op::Remainder)
                && let Some(format @ (MachineIntegerType::Int8 | MachineIntegerType::Int16)) =
                    format
            {
                return super::operators::apply_rust_narrow_signed_division(
                    format,
                    op,
                    left,
                    right,
                    facts,
                    obligations,
                    assumptions,
                );
            }
            vec![ExpressionPath {
                outcome: outcome(format.and_then(|format| {
                    super::operators::native_narrow_binary(format, op, &left, &right)
                })),
                facts,
                obligations,
            }]
        },
    )
}

#[allow(clippy::too_many_arguments)] // Cast mode and pointee qualifiers are independent.
fn evaluate_program_cast_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    target_type: ProgramType,
    integer_mode: IntegerCastMode,
    pointee_struct_size: Option<u32>,
    explicit_qualification: bool,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    if integer_mode == IntegerCastMode::BoolValue {
        return evaluate_bool_value_paths(state, expression, assumptions, budget);
    }
    if integer_mode == IntegerCastMode::NarrowArithmetic {
        return evaluate_narrow_arithmetic_paths(
            state,
            expression,
            target_type,
            assumptions,
            budget,
        );
    }
    Ok(evaluate_cast_value_paths(
        state,
        expression,
        target_type,
        integer_mode,
        pointee_struct_size,
        explicit_qualification,
        assumptions,
        budget,
    )?
    .into_iter()
    .map(ExpressionPath::into_native)
    .collect())
}

/// The cast of a thin pointer to the thin pointer type `target_type`, by the
/// rules `evaluate_cast_value_paths` applies to a native pointer operand:
/// a pointer coercion or an implicit C conversion retypes it, any other
/// pointer conversion is [`cast_pointer_value`], and a view of a struct's
/// initial member widens to the struct. `None` for a cast mode those rules
/// do not convert a pointer under.
fn thin_pointer_cast(
    pointer: &Pointer,
    target_type: ProgramType,
    integer_mode: IntegerCastMode,
    explicit_qualification: bool,
    pointee_struct_size: Option<u32>,
) -> Option<Result<Pointer, RuntimeError>> {
    let implicit = matches!(
        integer_mode,
        IntegerCastMode::CConversion | IntegerCastMode::ResultConversion
    ) && !explicit_qualification;
    let cast = if integer_mode == IntegerCastMode::PointerCoercion || implicit {
        if integer_mode != IntegerCastMode::PointerCoercion
            || !matches!(target_type, ProgramType::VoidPointer | ProgramType::Pointer)
            || pointer.program_type().is_object_pointer()
        {
            Ok(
                if implicit && pointer.program_type() == ProgramType::VoidPointer {
                    cast_pointer_value(pointer.clone(), target_type)
                } else {
                    pointer.clone().with_type(target_type)
                },
            )
        } else {
            Err(RuntimeError::TypeMismatch)
        }
    } else if matches!(
        integer_mode,
        IntegerCastMode::Standard
            | IntegerCastMode::CConversion
            | IntegerCastMode::ResultConversion
    ) {
        Ok(cast_pointer_value(pointer.clone(), target_type))
    } else {
        return None;
    };
    Some(cast.map(|pointer| match pointee_struct_size {
        Some(size) => struct_view_of_initial_member(pointer, size),
        None => pointer,
    }))
}

pub(super) fn evaluate_cast_value_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    target_type: ProgramType,
    integer_mode: IntegerCastMode,
    pointee_struct_size: Option<u32>,
    explicit_qualification: bool,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath<ExecutionValue>>> {
    let _word_representation = target_type
        .is_pointer()
        .then(|| WordRepresentationScope::enter(true));
    let mut paths = Vec::new();
    let destination = MachineIntegerType::from_program_type(target_type);
    for path in evaluate_expression_value_paths(state, expression, assumptions, budget)? {
        if let (Some(destination), ExpressionOutcome::Value(value)) = (destination, &path.outcome)
            && let Some(result) =
                crate::kernel::spec::execution_machine_cast(value, destination, integer_mode)
        {
            let result = super::retained_expression::retain_read_for_signed_widening(result);
            paths.push(path.map_value(|_| ExecutionValue::Shared(result)));
            continue;
        }
        // A retained thin pointer cast to a thin pointer type reads the
        // handle's written view; the native rules below apply unchanged.
        if target_type.is_pointer()
            && !target_type.is_slice_pointer()
            && let ExpressionOutcome::Value(value) = &path.outcome
            && value.shared().is_some()
            && let Some(pointer) = value.pointer()
            && !pointer.is_wide()
            && let Some(cast) = thin_pointer_cast(
                pointer,
                target_type,
                integer_mode,
                explicit_qualification,
                pointee_struct_size,
            )
        {
            paths.push(ExpressionPath {
                outcome: match cast {
                    Ok(pointer) => ExpressionOutcome::Value(ExecutionValue::Native(
                        ProgramValue::Pointer(pointer),
                    )),
                    Err(error) => ExpressionOutcome::RuntimeError(error),
                },
                facts: path.facts,
                obligations: path.obligations,
            });
            continue;
        }
        let ExpressionPath {
            outcome,
            mut facts,
            mut obligations,
        } = path.into_native();
        // Converting a freed pointer to an integer (or to `_Bool`) uses its
        // indeterminate value; a pointer-to-pointer cast only retags it, like
        // a store. See `freed_pointer_use`.
        let outcome = match outcome {
            ExpressionOutcome::Value(value) if !target_type.is_pointer() => {
                match freed_pointer_use(state, &value, assumptions) {
                    Some(undefined_behavior) => {
                        ExpressionOutcome::UndefinedBehavior(undefined_behavior)
                    }
                    None => ExpressionOutcome::Value(value),
                }
            }
            outcome => outcome,
        };
        let outcome = match outcome {
            ExpressionOutcome::Value(value) => {
                let effective_assumptions =
                    assumptions_with_path_context(assumptions, &facts, &obligations);
                // A cast C source wrote, a C++20 integral conversion and a
                // Rust `as` convert modulo 2^N and owe nothing; any other
                // `Standard` cast owes the range. A modular conversion files
                // no identity with its operand: its node is the same
                // generic `Cast` a checked one builds, but nothing
                // establishes the range the identity needs.
                let conversion = if matches!(
                    integer_mode,
                    IntegerCastMode::CConversion
                        | IntegerCastMode::ResultConversion
                        | IntegerCastMode::Modulo
                ) {
                    IntegerConversion::Modular
                } else {
                    IntegerConversion::Checked
                };
                // A checked narrowing into an 8- or 16-bit type keeps its
                // operand, whose identity with the result it files below.
                let checked_source = (conversion == IntegerConversion::Checked
                    && matches!(
                        target_type,
                        ProgramType::Int8
                            | ProgramType::UInt8
                            | ProgramType::Int16
                            | ProgramType::UInt16
                    ))
                .then(|| value.clone());
                let needs_integer_origin = target_type.is_pointer()
                    && value
                        .written_integer_operand()
                        .is_some_and(|(format, bits)| {
                            format.format().bits() == 64
                                && !lp64_cast_is_null(
                                    bits,
                                    &effective_assumptions,
                                    "no integer origin, by a fact that the word is zero",
                                )
                        });
                let integer_pointer_origin = if needs_integer_origin {
                    Some(Address::symbolic(budget.allocate_kernel_variable()?))
                } else {
                    None
                };
                let pointer_word = match &value {
                    ProgramValue::PointerInteger(record)
                        if target_type.is_pointer()
                            && matches!(record.kind, PointerIntegerKind::Word { .. })
                            && !SPECIFICATION_READS.with(|depth| depth.get() > 0) =>
                    {
                        Some(record.numeric.clone())
                    }
                    _ => None,
                };
                let first_conversion_obligation = obligations.len();
                let float_to_integer =
                    matches!(value, ProgramValue::Float32(_) | ProgramValue::Float64(_))
                        && matches!(
                            target_type,
                            ProgramType::Int8
                                | ProgramType::UInt8
                                | ProgramType::Int16
                                | ProgramType::UInt16
                                | ProgramType::Int32
                                | ProgramType::UInt32
                                | ProgramType::Int64
                                | ProgramType::UInt64
                        )
                        && matches!(
                            integer_mode,
                            IntegerCastMode::Standard
                                | IntegerCastMode::CConversion
                                | IntegerCastMode::ResultConversion
                        )
                        && !SpecificationAccessScope::is_active();
                let pointer_operand = matches!(&value, ProgramValue::Pointer(_));
                let implicit_pointer_conversion = matches!(
                    integer_mode,
                    IntegerCastMode::CConversion | IntegerCastMode::ResultConversion
                ) && !explicit_qualification
                    && target_type.is_pointer()
                    && matches!(&value, ProgramValue::Pointer(_));
                let coerced = if integer_mode == IntegerCastMode::PointerCoercion
                    || implicit_pointer_conversion
                {
                    match value {
                        // A coercion keeps the value; a slice's count is
                        // never dropped by one.
                        ProgramValue::Pointer(pointer) if pointer.is_wide() => {
                            Err(RuntimeError::ThinPointerRequired {
                                operation: "a pointer coercion",
                            })
                        }
                        ProgramValue::Pointer(pointer)
                            if target_type.is_pointer()
                                && (integer_mode != IntegerCastMode::PointerCoercion
                                    || !matches!(
                                        target_type,
                                        ProgramType::VoidPointer | ProgramType::Pointer
                                    )
                                    || pointer.program_type().is_object_pointer()) =>
                        {
                            // Of C's implicit pointer conversions, only one
                            // from `void *` reaches a character pointer, and
                            // it forms the byte view as a written one does.
                            // A coercion lowering inserts is a retype that
                            // keeps the value.
                            Ok(ProgramValue::Pointer(
                                if implicit_pointer_conversion
                                    && pointer.program_type() == ProgramType::VoidPointer
                                {
                                    cast_pointer_value(pointer, target_type)
                                } else {
                                    pointer.with_type(target_type)
                                },
                            ))
                        }
                        _ => Err(RuntimeError::TypeMismatch),
                    }
                } else if integer_mode == IntegerCastMode::Modulo {
                    MachineIntegerType::from_program_type(target_type)
                        .and_then(|destination| {
                            crate::kernel::machine_integer::conversion::convert_value(
                                value,
                                destination,
                            )
                        })
                        .ok_or(RuntimeError::TypeMismatch)
                } else if integer_mode == IntegerCastMode::UInt64BitsToInt64 {
                    let numeric = value.numeric_value();
                    match (target_type, numeric) {
                        (ProgramType::Int64, ProgramValue::UInt64(_)) => {
                            let format = MachineIntegerType::Int64;
                            let retained = ExecutionValue::Native(numeric.clone());
                            crate::kernel::spec::execution_machine_cast(&retained, format, integer_mode)
                                .and_then(|root| crate::kernel::RetainedInt64::from_operator_result(root).ok())
                                .or_else(|| {
                                    let written = crate::kernel::spec::program_value_bitvector_term(numeric)?;
                                    crate::kernel::RetainedInt64::from_exact_word(
                                        crate::kernel::machine_integer::conversion::reinterpret_uint64_as_signed(written),
                                    )
                                })
                                .map(ProgramValue::Int64)
                                .ok_or(RuntimeError::TypeMismatch)
                        }
                        _ => Err(RuntimeError::TypeMismatch),
                    }
                } else if target_type == ProgramType::Int32 {
                    match value {
                        value @ (ProgramValue::Int8(_)
                        | ProgramValue::Int16(_)
                        | ProgramValue::UInt8(_)
                        | ProgramValue::UInt16(_)) => {
                            promote_program_path_value(value, MachineIntegerType::Int32)
                                .map(crate::kernel::int32)
                                .ok_or(RuntimeError::TypeMismatch)
                        }
                        value => cast_program_value_to_type_with_integer_origin(
                            value,
                            target_type,
                            conversion,
                            &mut obligations,
                            &effective_assumptions,
                            integer_pointer_origin,
                        ),
                    }
                } else if target_type == ProgramType::UInt32
                    && matches!(
                        value,
                        ProgramValue::Int8(_)
                            | ProgramValue::Int16(_)
                            | ProgramValue::UInt8(_)
                            | ProgramValue::UInt16(_)
                    )
                {
                    // A narrow value's range was filed where the value was
                    // produced, in both orders for an unsigned type, so the
                    // widened word needs no fact of its own.
                    promote_program_path_value(value, MachineIntegerType::UInt32)
                        .map(crate::kernel::uint32)
                        .ok_or(RuntimeError::TypeMismatch)
                } else {
                    cast_program_value_to_type_with_integer_origin(
                        value,
                        target_type,
                        conversion,
                        &mut obligations,
                        &effective_assumptions,
                        integer_pointer_origin,
                    )
                };
                if float_to_integer {
                    // Cast bounds belong to the statement's proof driver.
                    // Evaluation cannot assume them on its tentative path.
                    for obligation in &mut obligations[first_conversion_obligation..] {
                        obligation.assumable = false;
                        obligation.float_to_integer_bound = true;
                    }
                }
                if let (Some(source), Ok(converted)) = (&checked_source, &coerced) {
                    facts.extend(
                        checked_narrowing_identity(source, converted)
                            .into_iter()
                            .map(ExecutionPureFact::certified),
                    );
                }
                let coerced = coerced.and_then(|value| {
                    let (Some(word), ProgramValue::Pointer(pointer)) = (&pointer_word, &value)
                    else {
                        return Ok(value);
                    };
                    let written;
                    let bits = match word.numeric_value() {
                        ProgramValue::UInt64(word)
                            if word.written_read().is_some()
                                || matches!(
                                    word.written_leaf(),
                                    Some(WrittenMachineLeaf::Literal(
                                        MachineIntegerType::UInt64,
                                        _
                                    ))
                                ) =>
                        {
                            MachineOperandView::Shared(word.operand_root())
                        }
                        _ => {
                            let Some(bits) =
                                crate::kernel::spec::program_value_bitvector_term(word)
                            else {
                                return Ok(value);
                            };
                            written = bits;
                            MachineOperandView::Old(&written)
                        }
                    };
                    if effective_assumptions.decide_boolean_operand(
                        StoredConditionTerm::pointer_word_is_zero(bits).producer_view(),
                    ) == Some(true)
                    {
                        crate::kernel::fact_stability::chosen_by_facts(
                            "null pointer from a fact that the word is zero",
                        );
                        return Ok(ProgramValue::typed_pointer(Address::null(), target_type));
                    }
                    // Conversion retains the pointer's structural domain. Checks
                    // resolve complete-value bounds without rewriting the value.
                    let pointer = pointer.clone();
                    let address = super::pointer_tags::cast_tagged_address_to_pointer_view(
                        bits,
                        &effective_assumptions,
                        &mut obligations,
                        target_type,
                    )
                    .map_err(RuntimeError::PointerConversion)?;
                    // The cast keeps its own address, the word's integer
                    // address, and the carrier's provenance: facts discharge
                    // the tag obligation but never choose the address.
                    Ok(ProgramValue::Pointer(match address {
                        Some(address) => {
                            let class = pointer.object_class().or_else(|| address.object_class());
                            pointer.with_declared_object_class(class)
                        }
                        None => pointer,
                    }))
                });
                // A C conversion, a C++20 integral conversion or a Rust `as`
                // into a narrow type lands in that type's range whatever its
                // operand; file the range where the value is produced, as a
                // narrow read does.
                if let Ok(value) = &coerced
                    && matches!(
                        integer_mode,
                        IntegerCastMode::CConversion
                            | IntegerCastMode::ResultConversion
                            | IntegerCastMode::Modulo
                    )
                    && crate::kernel::program_narrow_integer_range(value).is_some_and(
                        |(operand, _, _)| {
                            matches!(operand.cast(), Some((MachineCastSpelling::Generic, ..)))
                        },
                    )
                {
                    add_narrow_integer_range_execution_pure_facts(&mut facts, assumptions, value);
                }
                let coerced = match (coerced, pointee_struct_size) {
                    (Ok(ProgramValue::Pointer(pointer)), Some(size)) if pointer_operand => Ok(
                        ProgramValue::Pointer(struct_view_of_initial_member(pointer, size)),
                    ),
                    (coerced, _) => coerced,
                };
                match coerced {
                    Ok(value) => {
                        // A cast the source wrote yields exactly the
                        // destination's qualification. Any other cast keeps
                        // a const source view. Neither affects whether the
                        // storage itself may be written.
                        ExpressionOutcome::Value(value)
                    }
                    Err(RuntimeError::TypeMismatch) if float_to_integer => {
                        ExpressionOutcome::UndefinedBehavior(
                            UndefinedBehavior::FloatToIntegerOutOfRange,
                        )
                    }
                    Err(error) => ExpressionOutcome::RuntimeError(error),
                }
            }
            ExpressionOutcome::UndefinedBehavior(error) => {
                ExpressionOutcome::UndefinedBehavior(error)
            }
            ExpressionOutcome::RuntimeError(error) => ExpressionOutcome::RuntimeError(error),
        };
        paths.push(ExpressionPath {
            outcome: outcome.map_value(ExecutionValue::Native),
            facts,
            obligations,
        });
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

fn evaluate_program_float_classification_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    classification: FloatClassification,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    let mut paths = Vec::new();
    for path in evaluate_expression_value_paths(state, expression, assumptions, budget)? {
        match path.outcome {
            ExpressionOutcome::Value(ref value)
                if let Some(classified) = value.classify_float(classification) =>
            {
                let condition = StoredConditionTerm::from_root(classified)
                    .expect("float classification is Boolean");
                paths.extend(condition_as_program_int32_paths(
                    condition,
                    path.facts,
                    path.obligations,
                    assumptions,
                ));
            }
            ExpressionOutcome::Value(_) => paths.push(ExpressionPath {
                outcome: ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
                facts: path.facts,
                obligations: path.obligations,
            }),
            ExpressionOutcome::UndefinedBehavior(error) => paths.push(ExpressionPath {
                outcome: ExpressionOutcome::UndefinedBehavior(error),
                facts: path.facts,
                obligations: path.obligations,
            }),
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

/// An enum value of `variant` built from `fields`, evaluated in order. Each
/// field must have its declared type: the frontend's types are checked, not
/// trusted.
pub(super) fn evaluate_program_enum_construct_paths(
    state: &ExecutionState,
    enum_type: TypeParameterName,
    variant: &str,
    fields: &[ProgramExpression],
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath<crate::kernel::execution_value::ExecutionValue>>> {
    let algebraic_type = enum_type.algebraic_type();
    let declared = algebraic_type
        .variants
        .iter()
        .find(|declared| declared.name == variant)
        .map(|declared| declared.fields.clone());
    let mut paths = Vec::new();
    for path in crate::kernel::functions::evaluate_retained_program_arguments_paths(
        state,
        fields,
        assumptions,
        budget,
        None,
    )? {
        let outcome = match path.outcome {
            Some(FunctionOutcome::UndefinedBehavior(error)) => {
                ExpressionOutcome::UndefinedBehavior(error)
            }
            Some(FunctionOutcome::RuntimeError(error)) => ExpressionOutcome::RuntimeError(error),
            Some(_) => ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
            None => match &declared {
                Some(declared)
                    if !algebraic_type.rigid
                        && declared.len() == path.values.len()
                        && let Some(fields) = declared
                            .iter()
                            .zip(path.values)
                            .map(|(declared, value)| retained_enum_field_value(declared, value))
                            .collect::<Option<Vec<_>>>() =>
                {
                    ExpressionOutcome::Value(
                        crate::kernel::KernelConstructor {
                            algebraic_type: algebraic_type.clone(),
                            variant: variant.to_string(),
                            fields,
                        }
                        .into_term()
                        .into(),
                    )
                }
                _ => ExpressionOutcome::RuntimeError(RuntimeError::EnumVariant(format!(
                    "`{}::{variant}` is not a variant of these field types",
                    algebraic_type.name
                ))),
            },
        };
        paths.push(ExpressionPath {
            outcome,
            facts: path.facts,
            obligations: path.obligations,
        });
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

/// Preserve the selected field's root, while retaining the native distinction
/// between logical algebraic fields and program-carried type parameters.
fn retained_enum_field_value(
    declared: &AlgebraicValueType,
    value: crate::kernel::execution_value::ExecutionValue,
) -> Option<KernelTerm> {
    use crate::kernel::execution_value::ExecutionValue;

    // A logical field holds the value's mathematical observation, never a C
    // representation record: a 64-bit C integer that may carry pointer
    // provenance is stored as the plain `int64` a Click expression writes,
    // so the constructor a C call builds is the one a proof writes.
    if matches!(declared, AlgebraicValueType::Program(_)) {
        let written = match &value {
            ExecutionValue::Native(value) => Some(value),
            ExecutionValue::Shared(root)
                if matches!(
                    root.node(),
                    KernelTermNode::NativeDescriptor(_)
                        | KernelTermNode::CallArgument(_)
                        | KernelTermNode::ObservedArgument(_)
                ) =>
            {
                match root.written_argument() {
                    Some(PureFunctionArgument::Value(value)) => Some(value),
                    _ => None,
                }
            }
            ExecutionValue::Shared(_) => None,
        };
        if let Some(value @ ProgramValue::PointerInteger(_)) = written {
            return enum_field_value(declared, value.numeric_value().clone())
                .map(|field| KernelTermImport::default().match_field(&field));
        }
    }
    if let Some(root) = value.shared() {
        if matches!(declared, AlgebraicValueType::Algebraic { .. })
            && let KernelType::Algebraic(ty) = root.ty()
            && ty.value_type() == *declared
        {
            return Some(root.clone());
        }
        if matches!(declared, AlgebraicValueType::Program(ty)
            if *ty == value.program_type() && !matches!(ty, ProgramType::Parameter(_)))
        {
            return Some(root.clone());
        }
    }
    enum_field_value(declared, value.into_native())
        .map(|field| KernelTermImport::default().match_field(&field))
}

/// The field a constructor stores for C value `value` of a field declared
/// `declared`: the value itself, or, for a field of a nested enum type such
/// as `Result<u32, ParseError>`'s error, the enum value a C local of that
/// enum holds.
fn enum_field_value(declared: &AlgebraicValueType, value: ProgramValue) -> Option<AlgebraicValue> {
    match (declared, value) {
        (AlgebraicValueType::Algebraic { .. }, ProgramValue::Parameter(term))
            if term.algebraic_type.value_type() == *declared =>
        {
            Some(AlgebraicValue::Algebraic(*term))
        }
        (declared, value) => declared
            .accepts_program_value(&value)
            .then_some(AlgebraicValue::Program(value)),
    }
}

/// Field `index` of an enum value. The value must be a constructor of
/// `variant`: a `match` arm makes the value it matches one, so a field a
/// Rust arm reads is always that arm's. Anything else is refused rather than
/// given an unconstrained value.
pub(super) fn evaluate_program_enum_field_paths(
    state: &ExecutionState,
    value: &ProgramExpression,
    variant: &str,
    index: usize,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath<crate::kernel::execution_value::ExecutionValue>>> {
    use crate::kernel::execution_value::ExecutionValue;

    let mut paths = Vec::new();
    for path in super::retained_expression::evaluate_expression_value_paths(
        state,
        value,
        assumptions,
        budget,
    )? {
        let ExpressionPath {
            outcome,
            facts,
            obligations,
        } = path;
        if let ExpressionOutcome::Value(value) = &outcome
            && let Some(root) = value.shared()
            && let KernelTermNode::Constructor(constructor) = root.node()
        {
            let outcome = if constructor.variant != variant {
                ExpressionOutcome::RuntimeError(RuntimeError::EnumVariant(format!(
                    "a field of `{}::{variant}` is read from a value not known to be that variant",
                    constructor.algebraic_type.name
                )))
            } else if let Some(field) = constructor.field(variant, index) {
                if field.ty() == &KernelType::Integer {
                    ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch)
                } else if let Some(read) = field
                    .written_machine_slot()
                    .and_then(|slot| slot.written_operand_root())
                    .filter(|read| {
                        read.ty() == field.ty()
                            && matches!(read.node(), KernelTermNode::MemoryLoad { .. })
                    })
                {
                    // The slot already owns the selected read and its carrier.
                    ExpressionOutcome::Value(read.clone().into())
                } else if let KernelTermNode::ImportedScalar(input) = field.node()
                    && let Some((carrier, read)) = input.exact_machine_read()
                    && let Some(root) = read.producer(carrier)
                {
                    ExpressionOutcome::Value(root.into())
                } else if field.requires_native_argument_input() {
                    let value = field
                        .program_value_native_compat()
                        .expect("program enum field");
                    ExpressionOutcome::Value(ExecutionValue::retain_native(value.clone()))
                } else {
                    ExpressionOutcome::Value(field.clone().into())
                }
            } else {
                ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch)
            };
            paths.push(ExpressionPath {
                outcome,
                facts,
                obligations,
            });
            continue;
        }
        // Only algebraic scrutinees need a constructor witness. Inspect the
        // retained carrier before opening its algebraic compatibility view.
        let outcome = match outcome {
            ExpressionOutcome::Value(value) => {
                let term = match &value {
                    ExecutionValue::Native(ProgramValue::Parameter(term)) => Some(term.as_ref()),
                    ExecutionValue::Shared(root) => match root.ty() {
                        KernelType::Algebraic(_) => root.algebraic_native_term(),
                        KernelType::Program(ProgramType::Parameter(_)) => match root.node() {
                            KernelTermNode::ProgramParameter { operand } => {
                                operand.algebraic_native_term()
                            }
                            _ => match root.written_argument() {
                                Some(PureFunctionArgument::Value(ProgramValue::Parameter(
                                    term,
                                ))) => Some(term.as_ref()),
                                _ => None,
                            },
                        },
                        _ => None,
                    },
                    _ => None,
                };
                let Some(term) = term else {
                    paths.push(ExpressionPath {
                        outcome: ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
                        facts,
                        obligations,
                    });
                    continue;
                };
                let known = known_enum_constructor(term, &facts, assumptions);
                // A value of a type of one variant, as a tuple is, is always
                // that variant: its field is the projection match, as a
                // contract's `t.0` is.
                if known.is_none()
                    && !term.algebraic_type.rigid
                    && matches!(term.algebraic_type.variants.as_ref(), [only] if only.name == variant)
                    && let Some(field) = crate::kernel::spec::one_variant_field_match(
                        state,
                        term,
                        index,
                        assumptions,
                        budget,
                    )?
                {
                    paths.push(ExpressionPath {
                        outcome: ExpressionOutcome::Value(field),
                        facts,
                        obligations,
                    });
                    continue;
                }
                match &known.as_ref().unwrap_or(term).node {
                    AlgebraicTermNode::Constructor {
                        variant: actual,
                        fields,
                    } if actual == variant => enum_constructor_field(fields.get(index)),
                    _ => ExpressionOutcome::RuntimeError(RuntimeError::EnumVariant(format!(
                        "a field of `{}::{variant}` is read from a value not known to be that variant",
                        term.algebraic_type.name
                    ))),
                }
            }
            outcome => outcome,
        };
        paths.push(ExpressionPath {
            outcome,
            facts,
            obligations,
        });
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

/// A selected constructor field is a program value or a nested enum value.
fn enum_constructor_field(
    field: Option<&AlgebraicValue>,
) -> ExpressionOutcome<crate::kernel::execution_value::ExecutionValue> {
    use crate::kernel::execution_value::ExecutionValue;

    match field {
        Some(AlgebraicValue::Program(field)) => {
            ExpressionOutcome::Value(ExecutionValue::retain_native(field.clone()))
        }
        Some(AlgebraicValue::Algebraic(field)) => {
            ExpressionOutcome::Value(KernelTermImport::default().algebraic(field).into())
        }
        _ => ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
    }
}

/// The constructor `term` is known to be: itself, or one the facts equate
/// it to. Reads the path's own facts and the context's index; never
/// rebuilds a context.
pub(in crate::kernel) fn known_enum_constructor(
    term: &AlgebraicTerm,
    facts: &ExecutionFacts,
    assumptions: &PureFactContext,
) -> Option<AlgebraicTerm> {
    if matches!(term.node, AlgebraicTermNode::Constructor { .. }) {
        return Some(term.clone());
    }
    facts
        .fact_iter()
        .find_map(|fact| match fact.proposition() {
            Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right))
                if left.old_form() == term
                    && matches!(right.old_form().node, AlgebraicTermNode::Constructor { .. }) =>
            {
                Some(right.old_form().clone())
            }
            _ => None,
        })
        .or_else(|| assumptions.known_algebraic_constructor(term))
}

/// One path per variant `term` can still be, each with the constructor it
/// is: the known one alone, or a constructor of fresh fields, ranged over
/// their types, with the equation a proof `match` arm states as a path
/// fact. Variants the facts refute get no path.
pub(in crate::kernel) fn enum_variant_paths(
    term: &AlgebraicTerm,
    facts: &ExecutionFacts,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Result<Vec<(AlgebraicTerm, ExecutionFacts)>, RuntimeError>> {
    if let Some(known) = known_enum_constructor(term, facts, assumptions) {
        return Ok(Ok(vec![(known, facts.clone())]));
    }
    let mut paths = Vec::new();
    for variant in term.algebraic_type.variants.iter() {
        let mut fields = Vec::with_capacity(variant.fields.len());
        for field in &variant.fields {
            let variable = budget.allocate_kernel_variable()?;
            // A nested enum field is a fresh value of that enum.
            if let AlgebraicValueType::Algebraic { .. } = field
                && let Some(nested) = term.algebraic_type.resolve_nested_type(field)
            {
                fields.push(AlgebraicValue::Algebraic(AlgebraicTerm {
                    algebraic_type: nested,
                    node: AlgebraicTermNode::Variable(variable),
                }));
                continue;
            }
            let Some(value) = field.symbolic_program_value(variable) else {
                return Ok(Err(RuntimeError::EnumVariant(format!(
                    "`{}::{}` has a field that is not a C value",
                    term.algebraic_type.name, variant.name
                ))));
            };
            fields.push(AlgebraicValue::Program(value));
        }
        let mut case_facts = facts.clone();
        // A fresh narrow field ranges over its type's values only.
        for field in &fields {
            if let AlgebraicValue::Program(value) = field {
                add_narrow_integer_range_execution_pure_facts(&mut case_facts, assumptions, value);
            }
        }
        let constructor = AlgebraicTerm {
            algebraic_type: term.algebraic_type.clone(),
            node: AlgebraicTermNode::Constructor {
                variant: variant.name.clone(),
                fields,
            },
        };
        let condition = StoredConditionTerm::algebraic_equal(term, &constructor);
        match crate::kernel::reasoning::decide_stored_with_facts(
            assumptions,
            &case_facts,
            &condition,
        ) {
            Some(false) => continue,
            Some(true) => {}
            None => {
                if add_path_fact(
                    &mut case_facts,
                    assumptions,
                    Proposition::Equal(
                        Term::Algebraic(term.clone().into()),
                        Term::Algebraic(constructor.clone().into()),
                    ),
                )
                .is_none()
                {
                    continue;
                }
            }
        }
        paths.push((constructor, case_facts));
    }
    Ok(Ok(paths))
}

/// `value is variant` as a `bool`, on each path [`enum_variant_paths`]
/// splits `value` into.
/// `term is variant` as one `Bool`, without splitting `term` into its
/// variants: beside a live state a split cannot invent the fields' witnesses
/// ([`ExecutionBudget::beside_live_state`]). A variant without fields is the
/// equation with its constructor; when every other variant is without
/// fields, as `Option::Some` is, it is unequal to each of theirs. `None` for
/// a type with two variants that carry fields.
fn enum_is_without_witnesses(term: &AlgebraicTerm, variant: &str) -> Option<StoredConditionTerm> {
    let equals = |name: &str| {
        StoredConditionTerm::algebraic_equal(
            term,
            &AlgebraicTerm {
                algebraic_type: term.algebraic_type.clone(),
                node: AlgebraicTermNode::Constructor {
                    variant: name.to_owned(),
                    fields: vec![],
                },
            },
        )
    };
    let variants = &term.algebraic_type.variants;
    let tested = variants.iter().find(|schema| schema.name == variant)?;
    if tested.fields.is_empty() {
        return Some(equals(variant));
    }
    let others = variants.iter().filter(|schema| schema.name != variant);
    if others.clone().any(|schema| !schema.fields.is_empty()) {
        return None;
    }
    let yes = KernelTerm::boolean_literal(true);
    let no = KernelTerm::boolean_literal(false);
    let excluded = others.fold(yes, |all, schema| {
        KernelTerm::boolean_if([
            all,
            equals(&schema.name).negated().kernel_operand(),
            no.clone(),
        ])
    });
    StoredConditionTerm::from_root(excluded)
}

/// A component of the slice `slice` evaluates to, read in place as the spec
/// operations read it (`design/rust-slice-values.md`, step 3): `s.len()` or
/// `s.as_ptr()` of any wide pointer, with no fact read. A thin pointer or a
/// scalar is refused, naming `operation`.
fn evaluate_program_slice_component_paths(
    state: &ExecutionState,
    slice: &ProgramExpression,
    operation: &'static str,
    component: impl Fn(&Pointer) -> Option<ProgramValue>,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    Ok(
        evaluate_expression_value_paths(state, slice, assumptions, budget)?
            .into_iter()
            .map(|path| ExpressionPath {
                outcome: match path.outcome {
                    ExpressionOutcome::Value(value) => match value.pointer() {
                        Some(slice) if slice.is_wide() => match component(slice) {
                            Some(value) => ExpressionOutcome::Value(value),
                            None => ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
                        },
                        _ => ExpressionOutcome::RuntimeError(RuntimeError::SliceTypeMismatch {
                            operation,
                        }),
                    },
                    outcome => outcome.map_value(|_| unreachable!("handled value path")),
                },
                facts: path.facts,
                obligations: path.obligations,
            })
            .collect(),
    )
}

fn evaluate_program_enum_is_paths(
    state: &ExecutionState,
    value: &ProgramExpression,
    variant: &str,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    let mut paths = Vec::new();
    for path in evaluate_expression_value_paths(state, value, assumptions, budget)? {
        let ExpressionPath {
            outcome,
            facts,
            obligations,
        } = path;
        if let ExpressionOutcome::Value(value) = &outcome
            && value.shared().is_some()
            && let Some(root) = value.algebraic()
            && let KernelTermNode::Constructor(constructor) = root.node()
            && !constructor.algebraic_type.rigid
        {
            paths.push(ExpressionPath {
                outcome: ExpressionOutcome::Value(ProgramValue::bool_constant(
                    constructor.variant == variant,
                )),
                facts,
                obligations,
            });
            continue;
        }
        let term = match outcome.map_value(|value| {
            matches!(value.program_type(), ProgramType::Parameter(_)).then(|| value.into_native())
        }) {
            ExpressionOutcome::Value(Some(ProgramValue::Parameter(term)))
                if !term.algebraic_type.rigid =>
            {
                term
            }
            ExpressionOutcome::Value(_) => {
                paths.push(ExpressionPath {
                    outcome: ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
                    facts,
                    obligations,
                });
                continue;
            }
            error => {
                paths.push(ExpressionPath {
                    outcome: error.map_value(|_| unreachable!("value outcomes were handled")),
                    facts,
                    obligations,
                });
                continue;
            }
        };
        if budget.refuses_execution_identities()
            && known_enum_constructor(&term, &facts, assumptions).is_none()
            && let Some(test) = enum_is_without_witnesses(&term, variant)
        {
            paths.push(ExpressionPath {
                outcome: ExpressionOutcome::Value(ProgramValue::of_stored_bool(test)),
                facts,
                obligations,
            });
            continue;
        }
        match enum_variant_paths(&term, &facts, assumptions, budget)? {
            Ok(cases) => {
                for (constructor, case_facts) in cases {
                    let AlgebraicTermNode::Constructor {
                        variant: actual, ..
                    } = &constructor.node
                    else {
                        unreachable!("variant paths carry constructors");
                    };
                    paths.push(ExpressionPath {
                        outcome: ExpressionOutcome::Value(ProgramValue::bool_constant(
                            actual == variant,
                        )),
                        facts: case_facts,
                        obligations: obligations.clone(),
                    });
                }
            }
            Err(error) => paths.push(ExpressionPath {
                outcome: ExpressionOutcome::RuntimeError(error),
                facts,
                obligations,
            }),
        }
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

fn evaluate_program_conditional_paths(
    state: &ExecutionState,
    condition: &ProgramExpression,
    then_branch: &ProgramExpression,
    else_branch: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    let mut paths = Vec::new();
    for condition_path in evaluate_program_condition_paths(state, condition, assumptions, budget)? {
        let ExpressionPath {
            outcome,
            facts,
            obligations,
        } = condition_path;
        let ExpressionOutcome::Value(value) = outcome else {
            paths.push(ExpressionPath {
                outcome,
                facts,
                obligations,
            });
            continue;
        };

        for truthiness in program_truthiness_paths(value, facts, obligations, assumptions) {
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
            for mut branch_path in evaluate_conditional_operand(|| {
                evaluate_program_expression_paths(state, branch, &branch_assumptions, budget)
            })? {
                guard_conditional_arithmetic(&truthiness.facts, &mut branch_path.obligations);
                let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations(
                    &truthiness.facts,
                    &truthiness.obligations,
                    &branch_path.facts,
                    &branch_path.obligations,
                    assumptions,
                ) else {
                    continue;
                };
                paths.push(ExpressionPath {
                    outcome: branch_path.outcome,
                    facts,
                    obligations,
                });
            }
        }
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

pub(in crate::kernel) fn evaluate_program_lvalue_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<LValuePath>> {
    evaluate_program_lvalue_paths_with_bounds(
        state,
        expression,
        assumptions,
        budget,
        retained_expression::PointerResultUse::Access,
    )
}

pub(super) fn evaluate_program_lvalue_paths_with_bounds(
    state: &ExecutionState,
    expression: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
    result_use: retained_expression::PointerResultUse,
) -> ExecutionResult<Vec<LValuePath>> {
    budget.consume_expression_step()?;
    let paths = match expression {
        ProgramExpression::Variable(name) => vec![LValuePath {
            outcome: match state.locals.binding(name) {
                Some(LocalBinding::Object {
                    program_type,
                    volatile,
                    pointee_volatile,
                    constant,
                    pointee_constant,
                    ..
                })
                | Some(LocalBinding::UninitializedObject {
                    program_type,
                    volatile,
                    pointee_volatile,
                    constant,
                    pointee_constant,
                    ..
                }) => {
                    let lvalue = LValue::local_with_qualifiers(
                        name.clone(),
                        *program_type,
                        *volatile,
                        *pointee_volatile,
                    )
                    .with_constant(*constant)
                    .with_pointee_constant(*pointee_constant);
                    LValueOutcome::LValue(lvalue)
                }
                Some(LocalBinding::GlobalObject {
                    program_type,
                    slot,
                    volatile,
                    pointee_volatile,
                    constant,
                    pointee_constant,
                    ..
                }) => LValueOutcome::LValue(
                    LValue::memory_with_qualifiers(
                        slot.clone(),
                        *program_type,
                        *volatile,
                        *pointee_volatile,
                    )
                    .with_constant(*constant)
                    .with_pointee_constant(*pointee_constant),
                ),
                Some(LocalBinding::ArrayObject { .. }) => {
                    LValueOutcome::RuntimeError(RuntimeError::TypeMismatch)
                }
                // A struct object is an lvalue whose address is the object's
                // slot; its value type is the byte array holding it.
                Some(LocalBinding::AggregateObject { layout, .. }) => LValueOutcome::LValue(
                    LValue::local(name.clone(), ProgramType::UInt8Array(layout.size_bytes())),
                ),
                None => match name.static_id().and_then(|id| id.metadata()) {
                    Some(metadata) if metadata.array_shape.is_none() => LValueOutcome::LValue(
                        LValue::memory_with_qualifiers(
                            SymbolicMemory::global_pointer(name),
                            metadata.program_type,
                            metadata.volatile,
                            metadata.pointee_volatile,
                        )
                        .with_constant(metadata.constant)
                        .with_pointee_constant(metadata.pointee_constant),
                    ),
                    Some(_) => LValueOutcome::RuntimeError(RuntimeError::TypeMismatch),
                    None => {
                        LValueOutcome::RuntimeError(RuntimeError::UnboundVariable(name.to_string()))
                    }
                },
            },
            facts: Vec::new().into(),
            obligations: Vec::new(),
        }],
        ProgramExpression::Load(pointer_expression) => {
            let Some(value_type) = program_expression_pointee_type(state, pointer_expression)
            else {
                return Ok(vec![LValuePath {
                    outcome: LValueOutcome::RuntimeError(RuntimeError::IndeterminatePointeeType),
                    facts: Vec::new().into(),
                    obligations: Vec::new(),
                }]);
            };
            let mut paths = Vec::new();
            for pointer_path in retained_expression::evaluate_access_address_paths(
                state,
                pointer_expression,
                result_use,
                assumptions,
                budget,
            )? {
                let outcome = pointer_path
                    .outcome
                    .map_value(|value| value.pointer().cloned());
                paths.push(match outcome {
                    // A dereference reads through a thin pointer; a slice's
                    // elements are read through `s.as_ptr()`.
                    ExpressionOutcome::Value(Some(pointer)) if pointer.is_wide() => LValuePath {
                        outcome: LValueOutcome::RuntimeError(RuntimeError::ThinPointerRequired {
                            operation: "a dereference",
                        }),
                        facts: pointer_path.facts,
                        obligations: pointer_path.obligations,
                    },
                    ExpressionOutcome::Value(Some(pointer)) => LValuePath {
                        outcome: LValueOutcome::LValue(
                            LValue::memory_with_volatile(
                                pointer.address().clone(),
                                value_type,
                                false,
                            )
                            .with_bounds_of(&pointer)
                            .with_access_class(CAccessClass::of_kernel_type(value_type)),
                        ),
                        facts: pointer_path.facts,
                        obligations: pointer_path.obligations,
                    },
                    ExpressionOutcome::Value(None) => LValuePath {
                        outcome: LValueOutcome::RuntimeError(RuntimeError::TypeMismatch),
                        facts: pointer_path.facts,
                        obligations: pointer_path.obligations,
                    },
                    ExpressionOutcome::UndefinedBehavior(undefined_behavior) => LValuePath {
                        outcome: LValueOutcome::UndefinedBehavior(undefined_behavior),
                        facts: pointer_path.facts,
                        obligations: pointer_path.obligations,
                    },
                    ExpressionOutcome::RuntimeError(error) => LValuePath {
                        outcome: LValueOutcome::RuntimeError(error),
                        facts: pointer_path.facts,
                        obligations: pointer_path.obligations,
                    },
                });
            }
            paths
        }
        ProgramExpression::TypedLoad {
            pointer: pointer_expression,
            value_type,
            volatile,
            pointee_constant,
            access_class,
            ..
        } => {
            let access_class = access_class
                .clone()
                .or_else(|| CAccessClass::of_kernel_type(*value_type));
            let mut paths = Vec::new();
            for pointer_path in retained_expression::evaluate_access_address_paths(
                state,
                pointer_expression,
                result_use,
                assumptions,
                budget,
            )? {
                let outcome = pointer_path
                    .outcome
                    .map_value(|value| value.pointer().cloned());
                paths.push(match outcome {
                    // A dereference reads through a thin pointer; a slice's
                    // elements are read through `s.as_ptr()`.
                    ExpressionOutcome::Value(Some(pointer)) if pointer.is_wide() => LValuePath {
                        outcome: LValueOutcome::RuntimeError(RuntimeError::ThinPointerRequired {
                            operation: "a dereference",
                        }),
                        facts: pointer_path.facts,
                        obligations: pointer_path.obligations,
                    },
                    ExpressionOutcome::Value(Some(pointer)) => LValuePath {
                        outcome: LValueOutcome::LValue(
                            LValue::memory_with_volatile(
                                pointer.address().clone(),
                                *value_type,
                                *volatile,
                            )
                            .with_pointee_constant(*pointee_constant)
                            .with_bounds_of(&pointer)
                            .with_access_class(access_class.clone()),
                        ),
                        facts: pointer_path.facts,
                        obligations: pointer_path.obligations,
                    },
                    ExpressionOutcome::Value(None) => LValuePath {
                        outcome: LValueOutcome::RuntimeError(RuntimeError::TypeMismatch),
                        facts: pointer_path.facts,
                        obligations: pointer_path.obligations,
                    },
                    ExpressionOutcome::UndefinedBehavior(undefined_behavior) => LValuePath {
                        outcome: LValueOutcome::UndefinedBehavior(undefined_behavior),
                        facts: pointer_path.facts,
                        obligations: pointer_path.obligations,
                    },
                    ExpressionOutcome::RuntimeError(error) => LValuePath {
                        outcome: LValueOutcome::RuntimeError(error),
                        facts: pointer_path.facts,
                        obligations: pointer_path.obligations,
                    },
                });
            }
            paths
        }
        ProgramExpression::Index(base, index) => {
            let Some(value_type) = program_expression_pointee_type(state, base) else {
                return Ok(vec![LValuePath {
                    outcome: LValueOutcome::RuntimeError(RuntimeError::IndeterminatePointeeType),
                    facts: Vec::new().into(),
                    obligations: Vec::new(),
                }]);
            };
            let mut paths = Vec::new();
            let pointer_paths =
                if !matches!(result_use, retained_expression::PointerResultUse::Access) {
                    retained_expression::evaluate_index_address_paths(
                        state,
                        expression,
                        [base, index],
                        result_use,
                        assumptions,
                        budget,
                    )?
                } else {
                    evaluate_program_add_paths(state, base, index, assumptions, budget)?
                };
            for pointer_path in pointer_paths {
                paths.push(match pointer_path.outcome {
                    ExpressionOutcome::Value(ProgramValue::Pointer(pointer)) => LValuePath {
                        outcome: LValueOutcome::LValue(
                            LValue::memory_with_volatile(
                                pointer.address().clone(),
                                value_type,
                                false,
                            )
                            .with_bounds_of(&pointer)
                            .with_access_class(CAccessClass::of_kernel_type(value_type)),
                        ),
                        facts: pointer_path.facts,
                        obligations: pointer_path.obligations,
                    },
                    ExpressionOutcome::Value(_) => LValuePath {
                        outcome: LValueOutcome::RuntimeError(RuntimeError::TypeMismatch),
                        facts: pointer_path.facts,
                        obligations: pointer_path.obligations,
                    },
                    ExpressionOutcome::UndefinedBehavior(undefined_behavior) => LValuePath {
                        outcome: LValueOutcome::UndefinedBehavior(undefined_behavior),
                        facts: pointer_path.facts,
                        obligations: pointer_path.obligations,
                    },
                    ExpressionOutcome::RuntimeError(error) => LValuePath {
                        outcome: LValueOutcome::RuntimeError(error),
                        facts: pointer_path.facts,
                        obligations: pointer_path.obligations,
                    },
                });
            }
            paths
        }
        _ => vec![LValuePath {
            outcome: LValueOutcome::RuntimeError(RuntimeError::TypeMismatch),
            facts: Vec::new().into(),
            obligations: Vec::new(),
        }],
    };
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

pub(in crate::kernel) fn read_program_lvalue_expression_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    Ok(
        read_retained_lvalue_expression_paths(state, expression, assumptions, budget)?
            .into_iter()
            .map(ExecutionValuePath::into_native)
            .collect(),
    )
}

fn retained_value_accepted(ty: ProgramType, value: &ExecutionValue) -> bool {
    if value.shared().is_some()
        && matches!(
            value.program_type(),
            ProgramType::Bool
                | ProgramType::Float32
                | ProgramType::Float64
                | ProgramType::Int8
                | ProgramType::Int16
                | ProgramType::Int32
                | ProgramType::Int64
                | ProgramType::UInt8
                | ProgramType::UInt16
                | ProgramType::UInt32
                | ProgramType::UInt64
        )
    {
        return value.program_type() == ty;
    }
    if (ty.is_pointer() || ty.is_slice_pointer())
        && let Some(pointer) = value.pointer()
    {
        return ty.accepts_pointer(pointer);
    }
    ty.accepts(&value.native())
}

pub(in crate::kernel) fn read_retained_lvalue_expression_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExecutionValuePath>> {
    // The interface supplies this const object's value at every program
    // point. Call frames may forget cells, but cannot change that value.
    if let ProgramExpression::Variable(name) = expression
        && let Some(LocalBinding::GlobalObject {
            library_value: Some(value),
            ..
        }) = state.locals.binding(name)
    {
        budget.consume_expression_step()?;
        budget.check_path_width(1)?;
        let value = value.clone().into_value();
        let mut facts = ExecutionFacts::new();
        add_retained_local_range_facts(&mut facts, assumptions, &value);
        return Ok(vec![ExecutionValuePath {
            outcome: ExpressionOutcome::Value(value),
            facts,
            obligations: Vec::new(),
        }]);
    }
    let source = match expression {
        ProgramExpression::TypedLoad { source, .. } => source.as_ref(),
        _ => None,
    };
    let bounds = retains_written_statement_domains(assumptions)
        .then(|| indexed_access_bounds(state, expression, IndexedAccess::Read))
        .flatten();
    let conditional_context = bounds.as_ref().map(|[lower, upper]| {
        assumptions
            .clone()
            .assume_proposition(lower.clone())
            .assume_proposition(upper.clone())
    });
    let assumptions = conditional_context.as_ref().unwrap_or(assumptions);
    let result_use = if bounds.is_none() && retains_written_statement_domains(assumptions) {
        retained_expression::PointerResultUse::IndexedRead
    } else {
        retained_expression::PointerResultUse::Access
    };
    let mut paths = Vec::new();
    for lvalue_path in evaluate_program_lvalue_paths_with_bounds(
        state,
        expression,
        assumptions,
        budget,
        result_use,
    )? {
        paths.extend(read_retained_lvalue_paths(
            state,
            lvalue_path.outcome,
            lvalue_path.facts,
            lvalue_path.obligations,
            source,
            assumptions,
            budget,
        )?);
    }
    if let Some(bounds) = bounds {
        let requirement = indexed_read_requirement(bounds);
        for path in &mut paths {
            path.obligations.push(requirement.clone());
        }
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

pub(super) fn indexed_read_requirement([lower, upper]: [Proposition; 2]) -> ProofObligation {
    ProofObligation::verification_condition(Proposition::And(Box::new(lower), Box::new(upper)))
        .with_context("indexed read requires an in-bounds index")
        .with_statement_entry_required(true)
}

#[derive(Clone, Copy)]
pub(super) enum IndexedAccess {
    Read,
    WrittenStore,
    ImplicitStore,
}

/// Bounds for a signed index into a directly held array. The written base
/// identifies its range before any facts are consulted. Execution separately
/// checks the chosen storage, provenance, and access permission.
pub(super) fn indexed_access_bounds(
    state: &ExecutionState,
    target: &ProgramExpression,
    access: IndexedAccess,
) -> Option<[Proposition; 2]> {
    indexed_access_plan(state, target, access)?.bounds
}

struct IndexedAccessPlan<'a> {
    bounds: Option<[Proposition; 2]>,
    storage: IndexedStorage<'a>,
    index: OldMachineTerm,
    element_type: ProgramType,
}

enum IndexedStorage<'a> {
    LocalArray(&'a Address),
    HeldRange {
        base: &'a Pointer,
        range: &'a MemoryRange,
        wide: bool,
    },
}

pub(super) fn has_written_indexed_read_plan(
    state: &ExecutionState,
    target: &ProgramExpression,
) -> bool {
    indexed_access_plan(state, target, IndexedAccess::Read).is_some()
}

/// Prepare a guarded arm's conditions without fetching the selected element.
pub(super) fn prepare_indexed_read_requirements(
    state: &ExecutionState,
    target: &ProgramExpression,
) -> Option<Vec<ProofObligation>> {
    let plan = indexed_access_plan(state, target, IndexedAccess::Read)?;
    let (base, wide) = match plan.storage {
        IndexedStorage::LocalArray(slot) => (slot, false),
        IndexedStorage::HeldRange { base, wide, .. } => (base.address(), wide),
    };
    let address =
        base.offset_by_typed_elements(plan.index, plan.element_type.byte_width(), wide, wide);
    let mut requirements = Vec::new();
    requirements.extend(super::memory_loads::written_initialization_requirement(
        state.memory(),
        state.path_link(),
        &address,
        plan.element_type,
    ));
    requirements.extend(plan.bounds.map(indexed_read_requirement));
    Some(requirements)
}

fn indexed_access_plan<'a>(
    state: &'a ExecutionState,
    target: &ProgramExpression,
    access: IndexedAccess,
) -> Option<IndexedAccessPlan<'a>> {
    let implicit = matches!(access, IndexedAccess::ImplicitStore);
    let (base, index) = match target {
        ProgramExpression::Index(base, index) if !implicit => (base.as_ref(), index.as_ref()),
        ProgramExpression::Load(pointer) | ProgramExpression::TypedLoad { pointer, .. } => {
            let ProgramExpression::Add(base, index) = pointer.as_ref() else {
                return None;
            };
            (base.as_ref(), index.as_ref())
        }
        _ => return None,
    };
    let ProgramExpression::Variable(name) = base else {
        return None;
    };
    let (format, index) = match index {
        ProgramExpression::Variable(name) => {
            let Some(LocalBinding::Object {
                value,
                program_type,
                volatile: false,
                ..
            }) = state.locals.binding(name)
            else {
                return None;
            };
            let native = value.native();
            let (format, index) = native.numeric_value().written_integer_operand()?;
            if MachineIntegerType::from_program_type(*program_type)? != format {
                return None;
            }
            (
                format,
                index.try_written_predicate_operand().ok()?.into_owned(),
            )
        }
        ProgramExpression::Value(value) if !implicit => {
            let format = MachineIntegerType::from_program_type(value.program_type())?;
            (
                format,
                value
                    .machine_word(format)?
                    .try_written_predicate_operand()
                    .ok()?
                    .into_owned(),
            )
        }
        _ => return None,
    };
    let wide = match format {
        MachineIntegerType::Int32 => false,
        MachineIntegerType::UInt64 if !implicit => true,
        _ => return None,
    };
    if !implicit
        && !wide
        && let Some(LocalBinding::ArrayObject {
            element_type,
            length,
            slot,
            ..
        }) = state.locals.binding(name)
        && program_expression_lvalue_type(state, target)? == *element_type
    {
        let end = i32::try_from(*length).ok()? as u32;
        let bounds = indexed_bound_propositions(
            StoredConditionTerm::signed_less_equal(OldMachineTerm::constant(0), index.clone()),
            StoredConditionTerm::signed_less_than(index.clone(), OldMachineTerm::constant(end)),
            implicit,
        );
        return Some(IndexedAccessPlan {
            bounds,
            storage: IndexedStorage::LocalArray(slot),
            index,
            element_type: *element_type,
        });
    }
    let Some(LocalBinding::Object {
        value,
        program_type,
        volatile: false,
        ..
    }) = state.locals.binding(name)
    else {
        return None;
    };
    let element_type = program_type.pointee_type()?;
    if (implicit && element_type != ProgramType::Int32)
        || program_expression_lvalue_type(state, target)? != element_type
    {
        return None;
    }
    let base = value.pointer()?;
    let address = base.address();
    if address.base != AddressBase::ExternalArgument
        || address != &address.object_base()
        || base.provenance() != &address.object_identity()
        || base.bounds().is_some()
        || implicit && index.as_const().is_some()
    {
        return None;
    }
    let resources = state.resources();
    let range = match access {
        IndexedAccess::Read => resources.unique_memory_member_with_base(address, true)?,
        IndexedAccess::WrittenStore => resources.indexed_store_range(address)?,
        IndexedAccess::ImplicitStore => {
            let mut owners = resources.owned_memory_facts_in_block(&address.base);
            let range = owners.next()?.memory_own_range()?;
            if owners.next().is_some()
                || range.base() != address
                || range.start().as_const() != Some(0)
            {
                return None;
            }
            range
        }
    };
    if range.has_wide_bounds() != wide || range.element_width() != element_type.byte_width() {
        return None;
    }
    let (lower, upper) = if wide {
        let (start, end) = range.wide_bounds()?;
        let compare = |relation, left, right| {
            StoredConditionTerm::unsigned_word64_order_views(
                relation,
                MachineOperandView::Old(left),
                MachineOperandView::Old(right),
            )
        };
        (
            compare(CompareRelation::LessEqual, start, &index),
            compare(CompareRelation::LessThan, &index, end),
        )
    } else {
        (
            StoredConditionTerm::signed_less_equal(range.start().clone(), index.clone()),
            StoredConditionTerm::signed_less_than(index.clone(), range.end().clone()),
        )
    };
    Some(IndexedAccessPlan {
        bounds: indexed_bound_propositions(lower, upper, implicit),
        storage: IndexedStorage::HeldRange { base, range, wide },
        index,
        element_type,
    })
}

fn indexed_bound_propositions(
    lower: StoredConditionTerm,
    upper: StoredConditionTerm,
    implicit: bool,
) -> Option<[Proposition; 2]> {
    if !implicit
        && [lower.producer_view(), upper.producer_view()]
            .into_iter()
            .all(|bound| PureFactContext::decide_intrinsic_operand(bound) == Some(true))
    {
        return None;
    }
    Some([
        Proposition::condition_is(lower, true),
        Proposition::condition_is(upper, true),
    ])
}

/// Build a conditional operand's read of an unchanged entry cell. The
/// written range and its strict bounds supply authority for the same carrier.
/// The program point supplies the value independently of facts about the cell.
pub(super) fn prepare_indexed_scalar_read(
    state: &ExecutionState,
    expression: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Option<ExecutionValuePath>> {
    if !matches!(expression, ProgramExpression::Index(..)) {
        return Ok(None);
    }
    let Some(plan) = indexed_access_plan(state, expression, IndexedAccess::Read) else {
        return Ok(None);
    };
    let IndexedStorage::HeldRange { base, range, wide } = plan.storage else {
        return Ok(None);
    };
    let value_type = plan.element_type;
    let address =
        base.address()
            .offset_by_typed_elements(plan.index, value_type.byte_width(), wide, wide);
    prepare_indexed_entry_value(
        state,
        base,
        range,
        address,
        value_type,
        plan.bounds
            .into_iter()
            .map(indexed_read_requirement)
            .collect(),
        assumptions,
        budget,
    )
}

/// Read one symbolically addressed cell at its recorded entry version.
#[allow(clippy::too_many_arguments)]
pub(super) fn prepare_indexed_entry_value(
    state: &ExecutionState,
    base: &Pointer,
    range: &MemoryRange,
    address: Address,
    value_type: ProgramType,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Option<ExecutionValuePath>> {
    if range.has_holes() || base.access_provenance() != range.access_provenance() {
        return Ok(None);
    }
    let width = value_type.byte_width();
    let lvalue = LValue::memory_with_volatile(address.clone(), value_type, false)
        .with_bounds_of(base)
        .with_access_class(CAccessClass::of_kernel_type(value_type));
    if state
        .memory()
        .may_read_uninitialized_object(&address, width)
        || effective_type_refusal(state.memory(), &address, &lvalue).is_some()
    {
        return Ok(None);
    }
    let origin = state.program_point();
    let Some(version) =
        LoadKind::of_type(value_type).and_then(|kind| origin.entry_integer_version(&address, kind))
    else {
        return Ok(None);
    };
    budget.consume_expression_step()?;
    let mut path = super::memory_loads::evaluate_program_indexed_read(
        version,
        &origin,
        address,
        value_type,
        ExecutionFacts::new(),
        obligations,
    );
    if let ExpressionOutcome::Value(value) = &path.outcome {
        add_retained_local_range_facts(&mut path.facts, assumptions, value);
    }
    Ok(Some(path))
}

/// Reads an lvalue, filing the type range of each narrow integer value the
/// read produces.
///
/// A narrow value is in its type's range wherever one exists (see
/// [`crate::kernel::c_narrow_integer_range_facts`]), and a parameter's range
/// is an entry fact. Every other narrow value an expression can hold -- a
/// loaded cell, a local a loop or a call gave a fresh value -- enters it
/// through this read or as a substituted `ProgramExpression::Value`, so the range
/// is filed at those two points, once where the value is produced, and no
/// operator that later widens the value restates it. A range the context
/// already holds exactly is not refiled.
pub(in crate::kernel) fn read_retained_lvalue_paths(
    state: &ExecutionState,
    outcome: LValueOutcome,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    source: Option<&LoadSourceId>,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExecutionValuePath>> {
    let mut paths = read_retained_lvalue_paths_without_ranges(
        state,
        outcome,
        facts,
        obligations,
        source,
        assumptions,
        budget,
    )?;
    for path in &mut paths {
        let ExpressionOutcome::Value(value) = &path.outcome else {
            continue;
        };
        add_retained_local_range_facts(&mut path.facts, assumptions, value);
    }
    Ok(paths)
}

pub(super) fn add_retained_local_range_facts(
    facts: &mut ExecutionFacts,
    assumptions: &PureFactContext,
    value: &ExecutionValue,
) {
    add_bool_cast_range_facts(facts, assumptions, || {
        crate::kernel::retained_bool_cast_range_facts(value)
    });
}

/// A successful C access supplies the value. The call output receipt
/// gives the same read a proof name, including reads through a local binding.
fn record_call_output_read(
    state: &ExecutionState,
    lvalue: &LValue,
    pointer: &Address,
    outcome: &ExpressionOutcome<ExecutionValue>,
    facts: &mut ExecutionFacts,
) {
    if lvalue.is_volatile()
        || SpecificationAccessScope::is_active()
        || !ProgramPoint::supports_local_call_output(pointer)
    {
        return;
    }
    let ExpressionOutcome::Value(value) = outcome else {
        return;
    };
    let Some(format) = MachineIntegerType::from_program_type(lvalue.value_type) else {
        return;
    };
    let kind = LoadKind::of_type(lvalue.value_type).expect("integer call output");
    let Some(version) = state
        .program_point()
        .call_output_integer_version(pointer, kind)
    else {
        return;
    };
    let exact_read = || scalar_read_for_exact_cell_at(&version, pointer, kind, kind.byte_width());
    let comparison = if let Some((carrier, operand @ MachineOperandView::Shared(_))) =
        value.written_machine()
        && format.format().bits() <= 64
    {
        if !LoadKind::of_type(carrier.program_type())
            .is_some_and(|value_kind| kind.reads_word_of(value_kind))
        {
            return;
        }
        let read = exact_read();
        if operand.read_kind().is_some() && value.matches_written_integer(&read) {
            return;
        }
        StoredConditionTerm::machine_compare_views(
            format,
            CompareRelation::Equal,
            [MachineOperandView::Old(&read), operand],
        )
    } else {
        let value = value.native();
        let value = value.numeric_value();
        if !LoadKind::of_value(value).is_some_and(|value_kind| kind.reads_word_of(value_kind)) {
            return;
        }
        let Some(bits) = crate::kernel::spec::program_value_bitvector_input(value) else {
            return;
        };
        let read = exact_read();
        if bits.same_predicate_operand(MachineOperandView::Old(&read)) {
            return;
        }
        if format.format().bits() == 128 {
            let Some(comparison) = wide_integer_comparison_condition(
                ComparisonOperator::Equal,
                &format.value_from_term(read).unwrap(),
                value,
            ) else {
                return;
            };
            comparison
        } else {
            StoredConditionTerm::machine_compare_views(
                format,
                CompareRelation::Equal,
                [MachineOperandView::Old(&read), bits],
            )
        }
    };
    facts.push(ExecutionPureFact {
        logical_read_equation: true,
        ..ExecutionPureFact::certified(Proposition::condition_is(comparison, true))
    });
}

fn read_retained_lvalue_paths_without_ranges(
    state: &ExecutionState,
    outcome: LValueOutcome,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    source: Option<&LoadSourceId>,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExecutionValuePath>> {
    // A scalar declared without a value whose storage a callee's checked
    // postcondition states `defined` is read from that storage: the call
    // wrote it through its address, which the name's binding never sees.
    if let LValueOutcome::LValue(lvalue) = &outcome
        && let LValueStorage::Local { name } = &lvalue.storage
        && let Some(LocalBinding::UninitializedObject {
            program_type,
            slot,
            volatile,
            pointee_volatile,
            ..
        }) = state.locals.binding(name)
        && assumptions.has_memory_read_defined_evidence(
            state.memory(),
            &state.memory_point(),
            slot,
            *program_type,
        )
    {
        let memory = LValue::memory_with_qualifiers(
            slot.clone(),
            *program_type,
            *volatile,
            *pointee_volatile,
        );
        return read_retained_lvalue_paths_without_ranges(
            state,
            LValueOutcome::LValue(memory),
            facts,
            obligations,
            source,
            assumptions,
            budget,
        );
    }
    Ok(match outcome {
        LValueOutcome::LValue(lvalue) => match &lvalue.storage {
            LValueStorage::Local { name } => {
                let local_assumptions =
                    assumptions_with_path_context(assumptions, &facts, &obligations);
                if let Some(pointer) = state.locals.slot(name)
                    && let Some(refusal) = subobject_access_refusal(
                        pointer,
                        &lvalue,
                        crate::kernel::AccessExtent::of_type(lvalue.value_type),
                        &facts,
                        &obligations,
                        &local_assumptions,
                    )
                {
                    return Ok(vec![ExecutionValuePath {
                        outcome: ExpressionOutcome::UndefinedBehavior(refusal),
                        facts,
                        obligations,
                    }]);
                }
                if let Some(pointer) = state.locals.slot(name)
                    && lvalue.provenance.as_ref().is_some_and(|origin| {
                        !local_assumptions.provenance_equal(origin, &pointer.object_identity())
                            || !lvalue.bounds_known() && lvalue.bounds_owner().is_some()
                    })
                    && !state.resources().permits_designated_memory_read(
                        pointer,
                        lvalue.access_provenance(),
                        lvalue.value_type.byte_width(),
                        &local_assumptions,
                    )
                {
                    return Ok(vec![ExecutionValuePath {
                        outcome: ExpressionOutcome::RuntimeError(RuntimeError::MissingResource {
                            resource: Box::new(ResourceFact::view_memory(
                                MemoryRange::new_with_element_width(
                                    pointer.clone(),
                                    0u32.into(),
                                    1u32.into(),
                                    lvalue.value_type.byte_width(),
                                ),
                            )),
                        }),
                        facts,
                        obligations,
                    }]);
                }
                if matches!(
                    state.locals.binding(name),
                    Some(
                        LocalBinding::Object {
                            storage_declared: true,
                            ..
                        } | LocalBinding::UninitializedObject { .. }
                    )
                ) && let Some(pointer) = state.locals.slot(name)
                    && state.memory().requires_explicit_scalar_ownership(pointer)
                    && !assumptions.should_allow_symbolic_contract_loads()
                    && !local_read_permitted(state, pointer, lvalue.value_type, assumptions)
                {
                    return Ok(vec![ExecutionValuePath {
                        outcome: ExpressionOutcome::RuntimeError(RuntimeError::MissingResource {
                            resource: Box::new(ResourceFact::view_memory(MemoryRange::access(
                                pointer.clone(),
                                lvalue.value_type,
                            ))),
                        }),
                        facts,
                        obligations,
                    }]);
                }
                let outcome = match state.locals.get(name) {
                    Some(value) if retained_value_accepted(lvalue.value_type, value) => {
                        let value =
                            if value.shared().is_some() && !value.program_type().is_pointer() {
                                value.clone().into_value()
                            } else if let Some(pointer) = value.pointer() {
                                value.retain_checked_pointer(ProgramValue::Pointer(pointer.clone()))
                            } else {
                                let native = value.native();
                                let native = native.into_owned();
                                if native.program_type().is_pointer() {
                                    value.retain_checked_pointer(native)
                                } else {
                                    native.into()
                                }
                            };
                        ExpressionOutcome::Value(value)
                    }
                    Some(_) => ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
                    None if matches!(
                        state.locals.binding(name),
                        Some(LocalBinding::UninitializedObject { .. })
                    ) =>
                    {
                        ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::UninitializedRead)
                    }
                    None => ExpressionOutcome::RuntimeError(RuntimeError::UnboundVariable(
                        name.to_string(),
                    )),
                };
                let mut facts = facts;
                if let Some(pointer) = state.locals.slot(name) {
                    record_call_output_read(state, &lvalue, pointer, &outcome, &mut facts);
                }
                if lvalue.is_volatile()
                    && !SpecificationAccessScope::is_active()
                    && let ExpressionOutcome::Value(value) = &outcome
                    && let Some(pointer) = lvalue.pointer(state)
                {
                    facts.push(volatile_access_fact(
                        budget,
                        VolatileAccessKind::Read,
                        pointer,
                        lvalue.value_type,
                        value.clone(),
                    )?);
                }
                vec![ExecutionValuePath {
                    outcome,
                    facts,
                    obligations,
                }]
            }
            LValueStorage::Memory { pointer } => {
                if state
                    .memory()
                    .heap
                    .pending_reallocations
                    .values()
                    .any(|pending| pending.old_pointer.base == pointer.base)
                {
                    return Ok(vec![ExecutionValuePath {
                        outcome: ExpressionOutcome::RuntimeError(
                            RuntimeError::UnresolvedAllocationOutcome,
                        ),
                        facts,
                        obligations,
                    }]);
                }
                if state.memory().is_ended_local_address(pointer) {
                    return Ok(vec![ExecutionValuePath {
                        outcome: ExpressionOutcome::UndefinedBehavior(
                            UndefinedBehavior::InvalidMemory,
                        ),
                        facts,
                        obligations,
                    }]);
                }
                if state
                    .memory()
                    .is_deallocated_heap_address(pointer, assumptions)
                {
                    return Ok(vec![ExecutionValuePath {
                        outcome: ExpressionOutcome::UndefinedBehavior(
                            UndefinedBehavior::InvalidMemory,
                        ),
                        facts,
                        obligations,
                    }]);
                }
                let effective_assumptions =
                    assumptions_with_path_context(assumptions, &facts, &obligations);
                if let Some(refusal) = subobject_access_refusal(
                    pointer,
                    &lvalue,
                    crate::kernel::AccessExtent::of_type(lvalue.value_type),
                    &facts,
                    &obligations,
                    &effective_assumptions,
                )
                .or_else(|| {
                    (!SpecificationAccessScope::is_active())
                        .then(|| effective_type_refusal(state.memory(), pointer, &lvalue))
                        .flatten()
                }) {
                    return Ok(vec![ExecutionValuePath {
                        outcome: ExpressionOutcome::UndefinedBehavior(refusal),
                        facts,
                        obligations,
                    }]);
                }
                let is_external = is_external_memory_pointer(pointer)
                    || state.memory().requires_explicit_scalar_ownership(pointer)
                    || lvalue.provenance.as_ref().is_some_and(|origin| {
                        !effective_assumptions.provenance_equal(origin, &pointer.object_identity())
                            || !lvalue.bounds_known() && lvalue.bounds_owner().is_some()
                    });
                let require_owned = assumptions.should_require_owned_expression_loads();
                // An aggregate a call returns by value is a fresh object the
                // abstract machine creates for its caller alone, which no
                // resource can name; a contract reads its fields, as
                // `nodes(result.head)` does, before the caller copies it out.
                let returned_aggregate = SpecificationAccessScope::is_active()
                    && matches!(pointer.base, AddressBase::Temporary(_));
                // A value of an abstract type is read whole: its object.
                let abstract_object = matches!(lvalue.value_type,
                    ProgramType::Parameter(parameter) if parameter.has_abstract_size());
                let has_read_resource = (is_external || require_owned)
                    && (returned_aggregate
                        || (!require_owned && assumptions.should_allow_symbolic_contract_loads())
                        || crate::kernel::api::with_extended_dag_bridging(|| {
                            if abstract_object {
                                state.resources().permits_object_access(
                                    &MemoryRange::access(pointer.clone(), lvalue.value_type),
                                    false,
                                    &effective_assumptions,
                                )
                            } else {
                                state.resources().permits_designated_memory_read(
                                    pointer,
                                    lvalue.access_provenance(),
                                    lvalue.value_type.byte_width(),
                                    &effective_assumptions,
                                )
                            }
                        }));
                if (is_external || require_owned) && !has_read_resource && abstract_object {
                    return Ok(vec![ExecutionValuePath {
                        outcome: ExpressionOutcome::RuntimeError(RuntimeError::MissingResource {
                            resource: Box::new(ResourceFact::view_memory(MemoryRange::access(
                                pointer.clone(),
                                lvalue.value_type,
                            ))),
                        }),
                        facts,
                        obligations,
                    }]);
                }
                if (is_external || require_owned) && !has_read_resource {
                    return Ok(vec![ExecutionValuePath {
                        outcome: ExpressionOutcome::RuntimeError(RuntimeError::MissingResource {
                            resource: Box::new(ResourceFact::view_memory(
                                MemoryRange::new_with_element_width(
                                    pointer.clone(),
                                    OldMachineTerm::constant(0),
                                    OldMachineTerm::constant(1),
                                    // The element the permission check
                                    // counts: a loaded pointer is one
                                    // four-byte logical field.
                                    crate::kernel::assumptions::read_candidate_byte_width(
                                        lvalue.value_type.byte_width(),
                                    ),
                                ),
                            )),
                        }),
                        facts,
                        obligations,
                    }]);
                }
                let bit_field_mask = match lvalue.access_class() {
                    Some(CAccessClass::BitFieldByte(mask)) => Some(mask.get()),
                    _ => None,
                };
                if let Some(mask) = bit_field_mask {
                    let resolved =
                        resolve_local_pointer_alias(state, pointer, &effective_assumptions);
                    if !resolved.base.is_local_block()
                        || !state.memory().access_in_bounds(&resolved, 1)
                    {
                        return Ok(vec![ExecutionValuePath {
                            outcome: ExpressionOutcome::UndefinedBehavior(
                                UndefinedBehavior::InvalidMemory,
                            ),
                            facts,
                            obligations,
                        }]);
                    }
                    if let Some(byte) = state.memory().heap.initialized.partial_byte(&resolved) {
                        let outcome = if byte.mask & mask != mask {
                            ExpressionOutcome::UndefinedBehavior(
                                UndefinedBehavior::UninitializedRead,
                            )
                        } else if let Some(ProgramValue::UInt8(value)) = &byte.value {
                            ExpressionOutcome::Value(
                                ProgramValue::UInt8(super::byte_view::mask_byte(
                                    value.clone(),
                                    mask,
                                ))
                                .into(),
                            )
                        } else {
                            ExpressionOutcome::RuntimeError(RuntimeError::FunctionContract(
                                "bit-field read requires a retained value for the selected bits"
                                    .into(),
                            ))
                        };
                        return Ok(vec![ExecutionValuePath {
                            outcome,
                            facts,
                            obligations,
                        }]);
                    }
                }
                let can_name_read = !lvalue.is_volatile() || SpecificationAccessScope::is_active();
                let uses_entry_version = has_read_resource
                    && (lvalue.value_type.is_pointer()
                        || matches!(
                            lvalue.value_type,
                            ProgramType::Int8
                                | ProgramType::UInt8
                                | ProgramType::Int16
                                | ProgramType::UInt16
                                | ProgramType::Int32
                                | ProgramType::UInt32
                                | ProgramType::Int64
                                | ProgramType::UInt64
                                | ProgramType::Int128
                                | ProgramType::UInt128
                                | ProgramType::Parameter(_)
                        ))
                    && pointer.base == AddressBase::ExternalArgument
                    && can_name_read;
                let is_integer =
                    crate::kernel::MachineIntegerType::from_program_type(lvalue.value_type)
                        .is_some();
                let may_use_loaded_entry_version = has_read_resource
                    && can_name_read
                    && matches!(pointer.base, AddressBase::Load(_))
                    && is_integer;
                let may_use_recorded_integer_version = can_name_read
                    && ((is_integer && ProgramPoint::supports_local_call_output(pointer))
                        || ProgramPoint::supports_static_entry_version(pointer, lvalue.value_type));
                let point = state.program_point();
                let uses_recorded_point = uses_entry_version
                    || may_use_loaded_entry_version
                    || may_use_recorded_integer_version
                    || (can_name_read
                        && (lvalue.value_type == ProgramType::Bool
                            || crate::kernel::KernelFloatType::from_program_type(
                                lvalue.value_type,
                            )
                            .is_some()));
                let entry_read = uses_recorded_point.then_some(&point).and_then(|point| {
                    let entry = match lvalue.value_type {
                        ProgramType::Int8
                        | ProgramType::UInt8
                        | ProgramType::Int16
                        | ProgramType::UInt16
                        | ProgramType::Int32
                        | ProgramType::Int64
                        | ProgramType::UInt64
                        | ProgramType::Int128
                        | ProgramType::UInt128 => point
                            .entry_integer_version(pointer, LoadKind::of_type(lvalue.value_type)?),
                        ProgramType::Parameter(parameter) => {
                            point.generic_entry_version(pointer, parameter)
                        }
                        _ => None,
                    }?;
                    Some((entry, point))
                });
                let mut paths = if let Some((entry, point)) = entry_read {
                    let evaluate = if SpecificationAccessScope::is_active() {
                        super::memory_loads::evaluate_retained_indexed_read
                    } else {
                        super::memory_loads::evaluate_program_indexed_read
                    };
                    vec![evaluate(
                        entry,
                        point,
                        pointer.clone(),
                        lvalue.value_type,
                        facts,
                        obligations,
                    )]
                } else {
                    evaluate_retained_memory_load_paths(
                        &point,
                        pointer.clone(),
                        lvalue.value_type,
                        facts,
                        obligations,
                        assumptions,
                        is_external && has_read_resource,
                        lvalue.is_volatile() && !SpecificationAccessScope::is_active(),
                        source,
                        budget.program_byte_order(),
                        uses_recorded_point,
                    )
                };
                for path in &mut paths {
                    record_call_output_read(
                        state,
                        &lvalue,
                        pointer,
                        &path.outcome,
                        &mut path.facts,
                    );
                }
                if let Some(mask) = bit_field_mask {
                    for path in &mut paths {
                        if let ExpressionOutcome::Value(value) = &mut path.outcome
                            && let ProgramValue::UInt8(bits) = value.native().as_ref()
                        {
                            *value = ProgramValue::UInt8(super::byte_view::mask_byte(
                                bits.clone(),
                                mask,
                            ))
                            .into();
                        }
                    }
                }
                // A pointer read from memory designates an object of the
                // class its lvalue's type points to, unless it carries the
                // class of the declaration that formed it.
                if let Some(pointee) = lvalue.access_class().and_then(|class| class.pointee()) {
                    for path in &mut paths {
                        if let ExpressionOutcome::Value(value) = &mut path.outcome
                            && value.pointer().is_some()
                        {
                            *value = value.retain_checked_pointer(
                                value
                                    .native()
                                    .into_owned()
                                    .with_pointer_declared_object_class(Some(pointee.clone())),
                            );
                        }
                    }
                }
                if let Some(source) = source.and_then(|source| source.reference_access.as_ref())
                    && source.kind == crate::kernel::ReferenceAccessKind::Read
                {
                    let at = state.observation_point_id();
                    for path in &mut paths {
                        if matches!(path.outcome, ExpressionOutcome::Value(_)) {
                            let mut fact =
                                ExecutionPureFact::certified(Proposition::MemoryReadDefined {
                                    point: state.memory_point(),
                                    at,
                                    memory: state.memory().clone(),
                                    pointer: pointer.clone(),
                                    value_type: lvalue.value_type,
                                });
                            fact.public = false;
                            // This is a consequence of completing the read,
                            // never a condition selecting an evaluation path.
                            fact.logical_read_equation = true;
                            fact.reference_observation =
                                crate::kernel::source_access::ReferenceObservationSource::new(
                                    source.clone(),
                                    pointer.clone(),
                                    state.memory(),
                                    at,
                                    lvalue.value_type,
                                );
                            path.facts.push(fact);
                        }
                    }
                }
                if !lvalue.is_volatile() || SpecificationAccessScope::is_active() {
                    return Ok(paths
                        .into_iter()
                        .map(|path| {
                            path.map_value(|value| match value {
                                ExecutionValue::Native(value) => {
                                    ExecutionValue::retain_formed_pointer(value)
                                }
                                value => value,
                            })
                        })
                        .collect());
                }
                for path in &mut paths {
                    if let ExpressionOutcome::Value(value) = &path.outcome {
                        path.facts.push(volatile_access_fact(
                            budget,
                            VolatileAccessKind::Read,
                            pointer.clone(),
                            lvalue.value_type,
                            value.clone(),
                        )?);
                    }
                }
                paths
                    .into_iter()
                    .map(|path| {
                        path.map_value(|value| match value {
                            ExecutionValue::Native(value) => {
                                ExecutionValue::retain_formed_pointer(value)
                            }
                            value => value,
                        })
                    })
                    .collect()
            }
        },
        LValueOutcome::UndefinedBehavior(undefined_behavior) => vec![ExecutionValuePath {
            outcome: ExpressionOutcome::UndefinedBehavior(undefined_behavior),
            facts,
            obligations,
        }],
        LValueOutcome::RuntimeError(error) => vec![ExecutionValuePath {
            outcome: ExpressionOutcome::RuntimeError(error),
            facts,
            obligations,
        }],
    })
}

/// The address `&name` evaluates to in `state`, for a local or parameter
/// object `state` binds: the place a recorded point holds, which a
/// specification read `at(point, &name)` names after the object has left
/// scope. `None` unless the evaluation is one path to a pointer with no
/// obligation.
pub(crate) fn recorded_local_address(
    state: &ExecutionState,
    name: &BindingName,
) -> Option<ProgramValue> {
    if !state.locals().binds(name.clone()) {
        return None;
    }
    let paths = address_of_lvalue_paths(
        state,
        &ProgramExpression::Variable(name.clone()),
        &PureFactContext::new(),
        &mut ExecutionBudget::for_new_execution(),
    )
    .ok()?;
    let [path] = paths.as_slice() else {
        return None;
    };
    match &path.outcome {
        ExpressionOutcome::Value(value @ ProgramValue::Pointer(_))
            if path.obligations.is_empty() =>
        {
            Some(value.clone())
        }
        _ => None,
    }
}

pub(in crate::kernel) fn address_of_lvalue_paths(
    state: &ExecutionState,
    target: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    let mut paths = Vec::new();
    for lvalue_path in evaluate_program_lvalue_paths(state, target, assumptions, budget)? {
        paths.push(match lvalue_path.outcome {
            LValueOutcome::LValue(lvalue) => match lvalue.pointer(state) {
                Some(pointer) => {
                    // A struct object is stored as its byte array; its
                    // address is a struct pointer, which the C front end
                    // spells with the int32-pointer placeholder. Alignment
                    // of any declared object is intrinsic to its block,
                    // recorded when the block was created.
                    let is_aggregate = match &lvalue.storage {
                        LValueStorage::Local { name } => matches!(
                            state.locals.binding(name),
                            Some(LocalBinding::AggregateObject { .. })
                        ),
                        LValueStorage::Memory { .. } => matches!(target,
                            ProgramExpression::Variable(name) if name.static_id().and_then(|id| id.metadata())
                                .is_some_and(|metadata| metadata.aggregate && metadata.array_shape.is_none())),
                    };
                    let pointer_type = if is_aggregate {
                        Some(ProgramType::Int32Pointer)
                    } else {
                        // A byte-array lvalue can name a complete record's
                        // footprint for non-reading checked address formation.
                        // Its address is carried as a byte pointer; no array
                        // element or record field is loaded here.
                        match lvalue.value_type() {
                            ProgramType::UInt8Array(_) => Some(ProgramType::UInt8Pointer),
                            value_type => value_type.pointer_to(),
                        }
                    };
                    match pointer_type {
                        Some(pointer_type) => {
                            let facts = lvalue_path.facts;
                            let mut address = Pointer::new(pointer, pointer_type)
                                .with_bounds(lvalue.bounds().cloned());
                            if lvalue.bounds_known() && lvalue.bounds().is_none() {
                                address = address.with_root_bounds();
                            }
                            if let Some(provenance) = &lvalue.provenance {
                                address = address
                                    .with_provenance(provenance.clone())
                                    .with_bounds_owner(lvalue.bounds_owner().cloned());
                            }
                            let value = ProgramValue::Pointer(address);
                            ExpressionPath {
                                outcome: ExpressionOutcome::Value(value),
                                facts,
                                obligations: lvalue_path.obligations,
                            }
                        }
                        None => ExpressionPath {
                            outcome: ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
                            facts: lvalue_path.facts,
                            obligations: lvalue_path.obligations,
                        },
                    }
                }
                None => ExpressionPath {
                    outcome: ExpressionOutcome::RuntimeError(RuntimeError::UnboundVariable(
                        format!("{target:?}"),
                    )),
                    facts: lvalue_path.facts,
                    obligations: lvalue_path.obligations,
                },
            },
            LValueOutcome::UndefinedBehavior(undefined_behavior) => ExpressionPath {
                outcome: ExpressionOutcome::UndefinedBehavior(undefined_behavior),
                facts: lvalue_path.facts,
                obligations: lvalue_path.obligations,
            },
            LValueOutcome::RuntimeError(error) => ExpressionPath {
                outcome: ExpressionOutcome::RuntimeError(error),
                facts: lvalue_path.facts,
                obligations: lvalue_path.obligations,
            },
        });
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

pub(in crate::kernel) fn is_external_memory_pointer(pointer: &Address) -> bool {
    !pointer.base.is_local_block()
        && !pointer.base.is_global_block()
        && !pointer.base.is_static_block()
        && !pointer.base.starts_with("string:")
        && !pointer.base.is_havoc_block()
}

pub(in crate::kernel) fn resolve_local_pointer_alias(
    state: &ExecutionState,
    pointer: &Address,
    assumptions: &PureFactContext,
) -> Address {
    state
        .locals
        .slots()
        .find(|slot| {
            **slot == *pointer
                || pointers_proven_equal_for_memory_resolution(pointer, slot, assumptions)
        })
        .cloned()
        .unwrap_or_else(|| pointer.clone())
}

pub(in crate::kernel) fn program_expression_pointee_type(
    state: &ExecutionState,
    expression: &ProgramExpression,
) -> Option<ProgramType> {
    match expression {
        ProgramExpression::Value(value) => value.program_type().pointee_type(),
        ProgramExpression::Variable(name) => match state.locals.binding(name) {
            Some(LocalBinding::Object { program_type, .. }) => program_type.pointee_type(),
            Some(LocalBinding::UninitializedObject { program_type, .. }) => {
                program_type.pointee_type()
            }
            Some(LocalBinding::GlobalObject { program_type, .. }) => program_type.pointee_type(),
            Some(LocalBinding::ArrayObject { element_type, .. }) => Some(*element_type),
            Some(LocalBinding::AggregateObject { .. }) => Some(ProgramType::UInt8),
            None => name
                .static_id()
                .and_then(|id| id.metadata())
                .and_then(|metadata| {
                    if metadata.aggregate {
                        Some(ProgramType::UInt8)
                    } else {
                        metadata
                            .program_type
                            .array_element_type()
                            .or_else(|| metadata.program_type.pointee_type())
                    }
                }),
        },
        // A call's result has the callee's declared type.
        ProgramExpression::StringLiteral(identity) => state
            .literal_values
            .get(identity)?
            .program_type()
            .pointee_type(),
        ProgramExpression::StepResult { step, .. } => {
            state.step_result(*step)?.program_type().pointee_type()
        }
        ProgramExpression::Cast { target_type, .. } => target_type.pointee_type(),
        ProgramExpression::AddressOf(target) | ProgramExpression::CheckedObjectAddress(target) => {
            program_expression_lvalue_type(state, target)
        }
        ProgramExpression::PointerOffsetBytes { pointer, .. }
        | ProgramExpression::Subobject { pointer, .. } => {
            program_expression_pointee_type(state, pointer)
        }
        ProgramExpression::TypedLoad { value_type, .. } => value_type
            .array_element_type()
            .or_else(|| value_type.pointee_type()),
        ProgramExpression::Add(left, right) => program_expression_pointee_type(state, left)
            .or_else(|| program_expression_pointee_type(state, right)),
        ProgramExpression::Subtract(left, _) => program_expression_pointee_type(state, left),
        // An indexed pointer expression is itself the value stored in the
        // selected cell. For `slots[0]` where `slots` is `int32**`, the
        // lvalue type is `int32*`, so its pointee type is `int32`.
        ProgramExpression::Index(base, _) => {
            program_expression_pointee_type(state, base).and_then(ProgramType::pointee_type)
        }
        // A slice's data pointer points at its elements, so `s.as_ptr() + k`
        // steps by an element.
        ProgramExpression::SliceData(slice) => match slice.as_ref() {
            ProgramExpression::SliceFromRawParts { data, .. } => {
                program_expression_pointee_type(state, data)
            }
            slice => program_expression_slice_element(state, slice)?
                .thin_pointer_type()
                .pointee_type(),
        },
        _ => None,
    }
}

/// The element type of the slice `expression` names, from its declared type:
/// a slice local or object read, a slice value, a call's slice result, or a
/// cast to a slice type. `None` for an expression with no declared slice type.
fn program_expression_slice_element(
    state: &ExecutionState,
    expression: &ProgramExpression,
) -> Option<crate::kernel::SliceElement> {
    let slice_type = match expression {
        ProgramExpression::Value(value) => value.program_type(),
        ProgramExpression::StepResult { step, .. } => state.step_result(*step)?.program_type(),
        ProgramExpression::Cast { target_type, .. } => *target_type,
        ProgramExpression::EnumField {
            value,
            variant,
            index,
        } => program_expression_field_type(state, value, variant, *index)?,
        expression => program_expression_lvalue_type(state, expression)?,
    };
    match slice_type {
        ProgramType::SlicePointer(element) => Some(element),
        _ => None,
    }
}

/// The declared program type of field `index` of `variant` of the value
/// `value` names, a local or a field of one: the type a tuple's `pair.0`
/// has. `None` for a value whose type is not declared or a field that is
/// not a program value.
fn program_expression_field_type(
    state: &ExecutionState,
    value: &ProgramExpression,
    variant: &str,
    index: usize,
) -> Option<ProgramType> {
    let value_type = match value {
        ProgramExpression::EnumField {
            value,
            variant,
            index,
        } => program_expression_field_type(state, value, variant, *index)?,
        value => program_expression_lvalue_type(state, value)?,
    };
    let ProgramType::Parameter(name) = value_type else {
        return None;
    };
    let algebraic_type = name.algebraic_type();
    let declared = algebraic_type
        .variants
        .iter()
        .find(|declared| declared.name == variant)?;
    match declared.fields.get(index)? {
        AlgebraicValueType::Program(field) => Some(*field),
        _ => None,
    }
}

pub(in crate::kernel) fn program_expression_lvalue_type(
    state: &ExecutionState,
    expression: &ProgramExpression,
) -> Option<ProgramType> {
    match expression {
        ProgramExpression::Variable(name) => state.locals.object_type(name).or_else(|| {
            let metadata = name.static_id()?.metadata()?;
            if metadata.aggregate && metadata.array_shape.is_none() {
                None
            } else {
                Some(
                    metadata
                        .program_type
                        .array_element_type()
                        .unwrap_or(metadata.program_type),
                )
            }
        }),
        ProgramExpression::Load(pointer) => program_expression_pointee_type(state, pointer),
        ProgramExpression::TypedLoad { value_type, .. } => Some(*value_type),
        ProgramExpression::Index(base, _) => program_expression_pointee_type(state, base),
        _ => None,
    }
}

pub(in crate::kernel) fn program_expression_pointer_step_width(
    state: &ExecutionState,
    expression: &ProgramExpression,
) -> Option<u32> {
    program_expression_pointee_type(state, expression).map(ProgramType::byte_width)
}

/// The C `int` a condition evaluates to: `1` when it holds, `0` when it does
/// not, one path per outcome the facts leave open.
pub(in crate::kernel) fn condition_as_program_int32_paths(
    condition: impl Into<StoredConditionTerm>,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    condition_as_program_int32_paths_valued(condition, facts, obligations, assumptions, false)
}

/// [`condition_as_program_int32_paths`] for the condition's negation: `0` when it
/// holds, `1` when it does not.
pub(in crate::kernel) fn condition_as_program_int32_not_paths(
    condition: impl Into<StoredConditionTerm>,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    condition_as_program_int32_paths_valued(condition, facts, obligations, assumptions, true)
}

pub(in crate::kernel) fn condition_as_program_int32_paths_valued(
    condition: impl Into<StoredConditionTerm>,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    negated: bool,
) -> Vec<ExpressionPath> {
    stored_condition_as_program_int32_paths(
        condition.into(),
        facts,
        obligations,
        assumptions,
        negated,
    )
}

fn decide_program_guard(
    assumptions: &PureFactContext,
    facts: &ExecutionFacts,
    condition: &StoredConditionTerm,
) -> Option<bool> {
    let view = condition.producer_view();
    if view.overflow().is_some() {
        crate::kernel::reasoning::decide_stored_with_facts(assumptions, facts, condition)
    } else if let Some(native) = condition.is_pointer_equality().then_some(condition) {
        decide_with_facts(assumptions, facts, native)
    } else {
        assumptions.decide_boolean_operand(view).or_else(|| {
            if facts.is_empty() {
                return None;
            }
            let context = facts.iter().fold(assumptions.clone(), |context, fact| {
                context.assume_proposition(fact.proposition().clone())
            });
            context.decide_boolean_operand(view)
        })
    }
}

pub(in crate::kernel) fn stored_condition_as_program_int32_paths(
    condition: StoredConditionTerm,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    negated: bool,
) -> Vec<ExpressionPath> {
    let value = |holds: bool| int32(u32::from(holds != negated));
    let reading = if ConditionValueScope::is_active() {
        None
    } else {
        checked_max_minus_comparison(assumptions, condition.producer_view())
    };
    let decision = decide_program_guard(assumptions, &facts, &condition).or_else(|| {
        let reading = reading.as_ref()?;
        [true, false].into_iter().find(|truth| {
            let goal = Proposition::condition_is(reading.clone(), *truth);
            crate::kernel::proof::fact_reasoning::order_claim_forms(&goal)
                .iter()
                .any(|form| assumptions.proves_exact(form))
        })
    });
    match decision {
        Some(holds) => vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(value(holds)),
            facts,
            obligations,
        }],
        // A Rust `Bool` value (decision D5) is the condition, as its cast.
        None if ConditionValueScope::is_active() => vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(crate::kernel::int32(
                OldMachineTerm::bool_cast_stored(
                    MachineIntegerType::Int32,
                    if negated {
                        condition.negated()
                    } else {
                        condition
                    },
                ),
            )),
            facts,
            obligations,
        }],
        None => {
            let condition = reading.unwrap_or(condition);
            let mut true_facts = facts.clone();
            add_path_fact(
                &mut true_facts,
                assumptions,
                Proposition::condition_is(condition.clone(), true),
            )
            .expect("unknown comparison fact should be consistent");

            let mut false_facts = facts;
            add_path_fact(
                &mut false_facts,
                assumptions,
                Proposition::condition_is(condition, false),
            )
            .expect("unknown comparison fact should be consistent");

            vec![
                ExpressionPath {
                    outcome: ExpressionOutcome::Value(value(true)),
                    facts: true_facts,
                    obligations: obligations.clone(),
                },
                ExpressionPath {
                    outcome: ExpressionOutcome::Value(value(false)),
                    facts: false_facts,
                    obligations,
                },
            ]
        }
    }
}

/// The signed comparison against MAX - n can use the exact Integer
/// difference once n is nonnegative. Check that one sign by its indexed
/// comparison and leave the executed operands and returned term intact.
fn checked_max_minus_comparison(
    assumptions: &PureFactContext,
    condition: crate::kernel::BooleanOperandView<'_>,
) -> Option<StoredConditionTerm> {
    use crate::kernel::machine_integer::comparison::{
        condition_for_operand_views, structural_boolean_comparison_view,
    };
    use crate::kernel::{CompareRelation as R, MachineOperandView as View};
    let view = structural_boolean_comparison_view(condition)?;
    let (maximum, zero) = match view.format {
        MachineIntegerType::Int32 => (i64::from(i32::MAX), OldMachineTerm::constant(0)),
        MachineIntegerType::Int64 => (i64::MAX, OldMachineTerm::int64_constant(0)),
        _ => return None,
    };
    if view.negated {
        return None;
    }
    let read = |operand: View<'_>| {
        let (format, MachineBinaryOp::Subtract, [base, subtracted]) = operand.binary()? else {
            return None;
        };
        if format != view.format
            || base.written_literal()?.constant_at(format)?.to_integer() != maximum.into()
            || subtracted.variable().is_none()
        {
            return None;
        }
        let nonnegative =
            condition_for_operand_views(format, R::GreaterEqual, [subtracted, View::Old(&zero)]);
        if assumptions.known_stored_condition_value(&nonnegative) != Some(true)
            && !assumptions.proves_exact(&Proposition::condition_is(nonnegative, true))
        {
            return None;
        }
        Some(IntegerTerm::subtract(
            IntegerTerm::constant_i64(maximum),
            subtracted.observe(format)?,
        ))
    };
    let [left, right] = view
        .operands
        .each_ref()
        .map(|operand| operand.operand_view());
    let (left_read, right_read) = (read(left), read(right));
    if left_read.is_none() && right_read.is_none() {
        return None;
    }
    let left = left_read.or_else(|| left.observe(view.format))?;
    let right = right_read.or_else(|| right.observe(view.format))?;
    match view.relation {
        R::LessThan => {
            Some(crate::kernel::IntegerComparisonOperator::LessThan.condition(left, right))
        }
        R::LessEqual => {
            Some(crate::kernel::IntegerComparisonOperator::LessEqual.condition(left, right))
        }
        R::GreaterThan => {
            Some(crate::kernel::IntegerComparisonOperator::GreaterThan.condition(left, right))
        }
        R::GreaterEqual => {
            Some(crate::kernel::IntegerComparisonOperator::GreaterEqual.condition(left, right))
        }
        _ => None,
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::kernel) struct TruthinessPath {
    pub(in crate::kernel) is_true: bool,
    pub(in crate::kernel) facts: ExecutionFacts,
    pub(in crate::kernel) obligations: Vec<ProofObligation>,
}

pub(in crate::kernel) fn retained_program_truthiness_paths(
    value: ExecutionValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<TruthinessPath> {
    if let Some(is_zero) = retained_word_match_zero_test(&value) {
        return truthiness_from_zero(is_zero, facts, obligations, assumptions);
    }
    if !value.is_pointer_integer()
        && let Some((MachineIntegerType::Int64, operand @ MachineOperandView::Shared(root))) =
            value.machine()
        && matches!(root.node(), KernelTermNode::MemoryLoad { .. })
    {
        let zero = KernelTerm::machine_word(MachineIntegerType::Int64, 0);
        let is_zero = StoredConditionTerm::machine_compare_views(
            MachineIntegerType::Int64,
            CompareRelation::Equal,
            [operand, MachineOperandView::Shared(&zero)],
        );
        return truthiness_from_zero(is_zero, facts, obligations, assumptions);
    }
    program_truthiness_paths(value.into_native(), facts, obligations, assumptions)
}

pub(super) fn retained_program_nonzero_test(value: &ExecutionValue) -> Option<StoredConditionTerm> {
    if let Some(is_zero) = retained_word_match_zero_test(value) {
        return Some(is_zero.negated());
    }
    StoredConditionTerm::nonzero_test(&value.clone().into_native())
}

fn retained_word_match_zero_test(value: &ExecutionValue) -> Option<StoredConditionTerm> {
    use MachineIntegerType as T;
    let (carrier, operand @ MachineOperandView::Shared(root)) = value.machine()? else {
        return None;
    };
    if !matches!(root.node(), KernelTermNode::Match(_)) {
        return None;
    }
    let (format, zero) = match carrier {
        // The 32-bit truth test uses the signed word equality with zero.
        T::Int32 | T::UInt32 => (T::Int32, OldMachineTerm::constant(0)),
        // The 64-bit equality constructor shares one predicate between
        // signednesses and retains the operands at their own format.
        T::Int64 => (carrier, OldMachineTerm::int64_constant(0)),
        T::UInt64 => (carrier, OldMachineTerm::uint64_constant(0)),
        _ => return None,
    };
    Some(StoredConditionTerm::machine_compare_views(
        format,
        CompareRelation::Equal,
        [operand, MachineOperandView::Old(&zero)],
    ))
}

pub(in crate::kernel) fn program_truthiness_paths(
    value: ProgramValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<TruthinessPath> {
    match value.numeric_value().clone() {
        ProgramValue::PointerInteger(_) => unreachable!("numeric projection"),
        ProgramValue::Parameter(_) => {
            unreachable!("abstract truthiness must be rejected by the caller")
        }
        ProgramValue::Void => unreachable!("void truthiness must be rejected by the caller"),
        // A `Bool` (Stage 5) is tested by its own condition, read through
        // its negations, so `if (b)` for `b = x` splits on `x == 0`.
        ProgramValue::Bool(bits) => {
            let Proposition::ConditionIs(condition, holds) =
                crate::kernel::StoredConditionTerm::bool_word_truth_claim(bits.old_form(), true)
            else {
                unreachable!("a truth claim is a condition claim");
            };
            truthiness_from_condition(condition, holds, facts, obligations, assumptions)
        }
        ProgramValue::Int8(bits) => {
            let is_zero = StoredConditionTerm::int32_equal(
                bits.export_written_word()
                    .expect("an evaluated byte has written output"),
                OldMachineTerm::constant(0),
            );
            match decide_stored_with_facts(assumptions, &facts, &is_zero) {
                Some(true) => vec![TruthinessPath {
                    is_true: false,
                    facts,
                    obligations,
                }],
                Some(false) => vec![TruthinessPath {
                    is_true: true,
                    facts,
                    obligations,
                }],
                None => {
                    let mut true_facts = facts.clone();
                    add_condition_path_fact(&mut true_facts, assumptions, is_zero.clone(), false)
                        .expect("unknown truthiness fact should be consistent");

                    let mut false_facts = facts;
                    add_condition_path_fact(&mut false_facts, assumptions, is_zero, true)
                        .expect("unknown truthiness fact should be consistent");

                    vec![
                        TruthinessPath {
                            is_true: true,
                            facts: true_facts,
                            obligations: obligations.clone(),
                        },
                        TruthinessPath {
                            is_true: false,
                            facts: false_facts,
                            obligations,
                        },
                    ]
                }
            }
        }
        value @ (ProgramValue::Int16(_)
        | ProgramValue::Int32(_)
        | ProgramValue::UInt8(_)
        | ProgramValue::UInt16(_)
        | ProgramValue::UInt32(_)) => {
            let (_, word) = value.written_integer_operand().expect("integer truthiness");
            let is_zero = StoredConditionTerm::int32_equal(
                word.written_predicate_operand().into_owned(),
                OldMachineTerm::constant(0),
            );
            match decide_stored_with_facts(assumptions, &facts, &is_zero) {
                Some(true) => vec![TruthinessPath {
                    is_true: false,
                    facts,
                    obligations,
                }],
                Some(false) => vec![TruthinessPath {
                    is_true: true,
                    facts,
                    obligations,
                }],
                None => {
                    let mut true_facts = facts.clone();
                    add_condition_path_fact(&mut true_facts, assumptions, is_zero.clone(), false)
                        .expect("unknown truthiness fact should be consistent");

                    let mut false_facts = facts;
                    add_condition_path_fact(&mut false_facts, assumptions, is_zero, true)
                        .expect("unknown truthiness fact should be consistent");

                    vec![
                        TruthinessPath {
                            is_true: true,
                            facts: true_facts,
                            obligations: obligations.clone(),
                        },
                        TruthinessPath {
                            is_true: false,
                            facts: false_facts,
                            obligations,
                        },
                    ]
                }
            }
        }
        ProgramValue::Int64(bits) => {
            let format = MachineIntegerType::Int64;
            let zero = KernelTerm::machine_word(format, 0);
            let is_zero = StoredConditionTerm::machine_compare_views(
                format,
                CompareRelation::Equal,
                [bits.operand_root(), &zero].map(MachineOperandView::Shared),
            );
            truthiness_from_zero(is_zero, facts, obligations, assumptions)
        }
        ProgramValue::UInt64(bits) => {
            let is_zero = StoredConditionTerm::pointer_word_is_zero(MachineOperandView::Shared(
                bits.operand_root(),
            ));
            match decide_stored_with_facts(assumptions, &facts, &is_zero) {
                Some(is_zero) => vec![TruthinessPath {
                    is_true: !is_zero,
                    facts,
                    obligations,
                }],
                None => {
                    let mut true_facts = facts.clone();
                    add_condition_path_fact(&mut true_facts, assumptions, is_zero.clone(), false)
                        .expect("unknown truthiness fact should be consistent");
                    let mut false_facts = facts;
                    add_condition_path_fact(&mut false_facts, assumptions, is_zero, true)
                        .expect("unknown truthiness fact should be consistent");
                    vec![
                        TruthinessPath {
                            is_true: true,
                            facts: true_facts,
                            obligations: obligations.clone(),
                        },
                        TruthinessPath {
                            is_true: false,
                            facts: false_facts,
                            obligations,
                        },
                    ]
                }
            }
        }
        value @ (ProgramValue::Int128(_) | ProgramValue::UInt128(_)) => {
            let (ty, operand) = value.written_integer_operand().expect("wide integer");
            let integer = operand.observe(ty).expect("typed wide integer");
            let is_zero = crate::kernel::IntegerComparisonOperator::Equal
                .condition(integer, IntegerTerm::constant(0.into()));
            match decide_stored_with_facts(assumptions, &facts, &is_zero) {
                Some(is_zero) => vec![TruthinessPath {
                    is_true: !is_zero,
                    facts,
                    obligations,
                }],
                None => {
                    let mut true_facts = facts.clone();
                    add_condition_path_fact(&mut true_facts, assumptions, is_zero.clone(), false)
                        .expect("unknown truthiness fact should be consistent");
                    let mut false_facts = facts;
                    add_condition_path_fact(&mut false_facts, assumptions, is_zero, true)
                        .expect("unknown truthiness fact should be consistent");
                    vec![
                        TruthinessPath {
                            is_true: true,
                            facts: true_facts,
                            obligations: obligations.clone(),
                        },
                        TruthinessPath {
                            is_true: false,
                            facts: false_facts,
                            obligations,
                        },
                    ]
                }
            }
        }
        ProgramValue::Float32(bits) => truthiness_from_zero(
            StoredConditionTerm::from_root(
                crate::kernel::FloatOperandView::Shared(bits.root()).program_zero_test(),
            )
            .expect("float zero test"),
            facts,
            obligations,
            assumptions,
        ),
        ProgramValue::Float64(bits) => truthiness_from_zero(
            StoredConditionTerm::from_root(
                crate::kernel::FloatOperandView::Shared(bits.root()).program_zero_test(),
            )
            .expect("float zero test"),
            facts,
            obligations,
            assumptions,
        ),
        ProgramValue::Pointer(pointer) => {
            // A condition path refuses a slice before it is tested
            // (`refuse_wide_pointer_conditions`).
            assert!(
                !pointer.is_wide(),
                "internal error: a truth test of a slice is refused before it is tested"
            );
            let is_null = pointer_is_null_condition(pointer.address().clone());
            match decide_stored_with_facts(assumptions, &facts, &is_null) {
                Some(true) => vec![TruthinessPath {
                    is_true: false,
                    facts,
                    obligations,
                }],
                Some(false) => vec![TruthinessPath {
                    is_true: true,
                    facts,
                    obligations,
                }],
                None => {
                    let mut nonnull_facts = facts.clone();
                    add_condition_path_fact(
                        &mut nonnull_facts,
                        assumptions,
                        is_null.clone(),
                        false,
                    )
                    .expect("unknown pointer truthiness fact should be consistent");

                    let mut null_facts = facts;
                    add_condition_path_fact(&mut null_facts, assumptions, is_null, true)
                        .expect("unknown pointer truthiness fact should be consistent");

                    vec![
                        TruthinessPath {
                            is_true: true,
                            facts: nonnull_facts,
                            obligations: obligations.clone(),
                        },
                        TruthinessPath {
                            is_true: false,
                            facts: null_facts,
                            obligations,
                        },
                    ]
                }
            }
        }
    }
}

pub(super) fn truthiness_from_condition(
    condition: StoredConditionTerm,
    holds: bool,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<TruthinessPath> {
    match decide_program_guard(assumptions, &facts, &condition) {
        Some(value) => vec![TruthinessPath {
            is_true: value == holds,
            facts,
            obligations,
        }],
        None => {
            let mut true_facts = facts.clone();
            add_path_fact(
                &mut true_facts,
                assumptions,
                Proposition::condition_is(condition.clone(), holds),
            )
            .expect("unknown bool truthiness fact should be consistent");
            let mut false_facts = facts;
            add_path_fact(
                &mut false_facts,
                assumptions,
                Proposition::condition_is(condition, !holds),
            )
            .expect("unknown bool truthiness fact should be consistent");
            vec![
                TruthinessPath {
                    is_true: true,
                    facts: true_facts,
                    obligations: obligations.clone(),
                },
                TruthinessPath {
                    is_true: false,
                    facts: false_facts,
                    obligations,
                },
            ]
        }
    }
}

fn truthiness_from_zero(
    is_zero: StoredConditionTerm,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<TruthinessPath> {
    match decide_stored_with_facts(assumptions, &facts, &is_zero) {
        Some(is_zero) => vec![TruthinessPath {
            is_true: !is_zero,
            facts,
            obligations,
        }],
        None => {
            let mut true_facts = facts.clone();
            add_condition_path_fact(&mut true_facts, assumptions, is_zero.clone(), false)
                .expect("unknown truthiness fact should be consistent");
            let mut false_facts = facts;
            add_condition_path_fact(&mut false_facts, assumptions, is_zero, true)
                .expect("unknown truthiness fact should be consistent");
            vec![
                TruthinessPath {
                    is_true: true,
                    facts: true_facts,
                    obligations: obligations.clone(),
                },
                TruthinessPath {
                    is_true: false,
                    facts: false_facts,
                    obligations,
                },
            ]
        }
    }
}

pub(super) fn retained_truthiness_as_program_int32_paths(
    value: ExecutionValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    retained_program_truthiness_paths(value, facts, obligations, assumptions)
        .into_iter()
        .map(|path| ExpressionPath {
            outcome: ExpressionOutcome::Value(int32(if path.is_true { 1 } else { 0 })),
            facts: path.facts,
            obligations: path.obligations,
        })
        .collect()
}

#[cfg(test)]
mod pointer_integer_tests {
    use super::*;

    fn cast(
        value: ProgramValue,
        ty: ProgramType,
        context: &PureFactContext,
    ) -> Result<ProgramValue, RuntimeError> {
        let mut obligations = Vec::new();
        let result = cast_program_value_to_type_with_integer_origin(
            value,
            ty,
            IntegerConversion::Modular,
            &mut obligations,
            context,
            Some(Address::symbolic(Variable(991_099))),
        );
        assert!(obligations.is_empty());
        result
    }

    #[test]
    fn numeric_pointer_observation_retains_object_class_without_subobject_authority() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        let class = CAccessClass::Scalar(CScalarClass::Int);
        let root = Address::symbolic(Variable(991_085));
        let source = Pointer::new(root.clone(), ProgramType::Int32Pointer)
            .with_object_class(Some(class.clone()))
            .with_bounds(Some(SubobjectBounds::new(root, 4u32.into())));
        let context = PureFactContext::new();
        let encoded = cast(
            ProgramValue::Pointer(source.clone()),
            ProgramType::UInt64,
            &context,
        )
        .unwrap();
        let ProgramValue::Pointer(decoded) = cast(
            encoded.numeric_value().clone(),
            ProgramType::Float64Pointer,
            &context,
        )
        .unwrap() else {
            panic!("pointer cast")
        };
        assert_eq!(decoded.address(), source.address());
        assert_eq!(decoded.object_class(), Some(class));
        assert!(!decoded.bounds_are_known());
        assert_ne!(decoded.provenance(), source.provenance());
    }

    #[test]
    fn pointer_integer_round_trip_retains_the_complete_pointer() {
        let root = Pointer::new(
            Address::symbolic(Variable(991_001)),
            ProgramType::Int32Pointer,
        );
        let member = root.clone().with_bounds(Some(SubobjectBounds::new(
            root.address().clone(),
            4u32.into(),
        )));
        let context = PureFactContext::new();
        for ty in [ProgramType::Int64, ProgramType::UInt64] {
            for pointer in [
                member.clone(),
                member
                    .clone()
                    .with_address(member.address().offset_by_bytes(4)),
            ] {
                let word = cast(ProgramValue::Pointer(pointer.clone()), ty, &context).unwrap();
                assert_eq!(
                    cast(word.clone(), ProgramType::Int32Pointer, &context).unwrap(),
                    ProgramValue::Pointer(pointer)
                );
                let ProgramValue::Pointer(opaque) = cast(
                    word.numeric_value().clone(),
                    ProgramType::Int32Pointer,
                    &context,
                )
                .unwrap() else {
                    panic!("pointer")
                };
                assert!(!opaque.bounds_are_known());
                assert_ne!(opaque.provenance(), member.provenance());
            }
        }
    }

    #[test]
    fn equal_integer_bits_do_not_exchange_pointer_bounds() {
        let root = Pointer::new(
            Address::symbolic(Variable(991_002)),
            ProgramType::Int32Pointer,
        );
        let member = root.clone().with_bounds(Some(SubobjectBounds::new(
            root.address().clone(),
            4u32.into(),
        )));
        let context = PureFactContext::new();
        let root_word = cast(
            ProgramValue::Pointer(root.clone()),
            ProgramType::UInt64,
            &context,
        )
        .unwrap();
        let member_word = cast(
            ProgramValue::Pointer(member.clone()),
            ProgramType::UInt64,
            &context,
        )
        .unwrap();
        assert_eq!(root_word.numeric_value(), member_word.numeric_value());
        assert_ne!(root_word, member_word);
        assert_eq!(
            cast(root_word, ProgramType::Int32Pointer, &context).unwrap(),
            ProgramValue::Pointer(root.clone())
        );
        assert_eq!(
            cast(member_word.clone(), ProgramType::VoidPointer, &context).unwrap(),
            ProgramValue::Pointer(member.with_type(ProgramType::VoidPointer))
        );
        let variable = OldMachineTerm::var(Variable(991_003));
        let context = context.assume_condition_field(
            StoredConditionTerm::uint64_equal(
                variable.clone(),
                program_value_bitvector_term(&member_word).unwrap(),
            ),
            true,
        );
        let ProgramValue::Pointer(opaque) = cast(
            ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(variable)),
            ProgramType::Int32Pointer,
            &context,
        )
        .unwrap() else {
            panic!("pointer")
        };
        assert!(!opaque.bounds_are_known());
        assert!(!context.pointer_provenance_match(&opaque, &root));
    }
}

#[cfg(test)]
mod pointer_integer_partial_write_tests {
    use super::*;

    #[test]
    fn a_partial_byte_write_discards_the_representation_even_when_bits_are_unchanged() {
        let context = PureFactContext::new();
        let word = cast_program_value_to_type(
            ProgramValue::Pointer(Pointer::new(
                Address::symbolic(Variable(995_001)),
                ProgramType::Int32Pointer,
            )),
            ProgramType::UInt64,
            IntegerConversion::Modular,
            &mut Vec::new(),
            &context,
        )
        .unwrap();
        let byte = crate::kernel::eval::byte_view::integer_cell_byte(&word, 0).unwrap();
        let cell = crate::kernel::eval::byte_view::ContainingIntegerCell {
            pointer: Address::null(),
            value: word,
            byte: 0,
        };
        let updated = crate::kernel::eval::byte_view::integer_cell_with_byte(
            &cell,
            &ProgramValue::UInt8(crate::kernel::RetainedUInt8::from_written_word(byte)),
        )
        .unwrap();
        assert!(matches!(updated, ProgramValue::UInt64(_)));
    }
}

#[cfg(test)]
mod pointer_integer_cast_identity_tests {
    use super::*;

    #[test]
    fn evaluated_complete_word_cast_checks_null_on_the_retained_read() {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new().begin_function_entry_memory();
        let point = state.program_point().for_exact_read();
        let cell = Address::symbolic(Variable(997_010));
        let read = KernelMemoryRead::at(point, &cell).written_read(LoadKind::Bits64);
        let bits = RetainedUInt64::from_read(read.clone()).unwrap();
        let source = Pointer::new(
            Address::symbolic(Variable(997_011)),
            ProgramType::UInt64Pointer,
        );
        let null_check = StoredConditionTerm::pointer_word_is_zero(MachineOperandView::Shared(
            bits.operand_root(),
        ));
        let expression =
            ProgramExpression::value(ProgramValue::PointerInteger(PointerIntegerValue {
                numeric: Box::new(ProgramValue::UInt64(bits)),
                pointer: Box::new(source.clone()),
                kind: PointerIntegerKind::unchanged_word(),
            }));
        let exports = KernelTermExport::machine_export_count();
        for zero in [false, true] {
            let context = PureFactContext::new().assume_condition_field(null_check.clone(), zero);
            let paths = evaluate_cast_value_paths(
                &state,
                &expression,
                ProgramType::UInt64Pointer,
                IntegerCastMode::CConversion,
                None,
                false,
                &context,
                &mut ExecutionBudget::new(),
            )
            .unwrap();
            let [path] = &paths[..] else {
                panic!("one evaluated cast");
            };
            let ExpressionOutcome::Value(value) = &path.outcome else {
                panic!("expected pointer value");
            };
            let value = value.native();
            let ProgramValue::Pointer(pointer) = value.as_ref() else {
                panic!("expected a pointer");
            };
            if zero {
                assert_eq!(pointer.address(), &Address::null());
            } else {
                assert_eq!(pointer.provenance(), source.provenance());
                let operand = pointer.integer_cast_operand().expect("numeric address");
                let (_, selected) = operand.written_machine_read().expect("selected read");
                assert_eq!(selected.identity(), read.identity());
                assert!(!operand.has_written_machine_output());
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn identical_numeric_bits_cannot_copy_a_casts_established_bounds() {
        let source = Pointer::new(
            Address::symbolic(Variable(997_001)),
            ProgramType::Int32Pointer,
        );
        let bits = OldMachineTerm::integer_address(source.address().clone());
        let context = PureFactContext::new();
        let cast = |origin| {
            cast_program_value_to_type_with_integer_origin(
                ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(bits.clone())),
                ProgramType::Int32Pointer,
                IntegerConversion::Modular,
                &mut Vec::new(),
                &context,
                Some(Address::symbolic(Variable(origin))),
            )
            .unwrap()
        };
        let ProgramValue::Pointer(first) = cast(997_002) else {
            panic!("pointer")
        };
        let ProgramValue::Pointer(second) = cast(997_003) else {
            panic!("pointer")
        };
        assert_eq!(first.address(), second.address());
        let context = context.assume_condition_field(
            StoredConditionTerm::reduced_pointer_equal(&first, &source.clone()),
            true,
        );
        let resources = ResourceContext::new().unchecked_with_fact(ResourceFact::view_memory(
            MemoryRange::from_pointer_value(&source, 0u32.into(), 1u32.into(), 4),
        ));
        assert!(!resources.permits_designated_memory_read(
            second.address(),
            Some(second.access_provenance()),
            4,
            &context
        ));
    }
}

#[cfg(test)]
mod packed_word_contract_tests {
    use super::*;

    fn cast(value: ProgramValue, assumptions: &PureFactContext) -> Pointer {
        let result = cast_program_value_to_type(
            value,
            ProgramType::Int32Pointer,
            IntegerConversion::Modular,
            &mut Vec::new(),
            assumptions,
        )
        .unwrap();
        let ProgramValue::Pointer(pointer) = result else {
            panic!("pointer cast")
        };
        pointer
    }

    #[test]
    fn modulo_conversion_observes_bits_and_discards_the_word_carrier() {
        let word = ProgramValue::uint64_literal(4_294_967_297)
            .complete_word(Address::symbolic(Variable(997_030)));
        assert_eq!(
            crate::kernel::machine_integer::conversion::convert_value(
                word.clone(),
                MachineIntegerType::UInt32
            ),
            Some(ProgramValue::UInt32(
                crate::kernel::RetainedUInt32::from_written_word(OldMachineTerm::uint32_constant(
                    1
                ))
            ))
        );
        assert_eq!(
            crate::kernel::machine_integer::conversion::convert_value(
                word,
                MachineIntegerType::UInt64
            ),
            Some(ProgramValue::uint64_literal(4_294_967_297))
        );
    }

    #[test]
    fn complete_word_narrowing_uses_its_numeric_equality() {
        let bits = OldMachineTerm::var(Variable(997_020));
        let context = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::uint64_equal(bits.clone(), OldMachineTerm::uint64_constant(41)),
            true,
        );
        let word = ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(bits))
            .complete_word(Address::symbolic(Variable(997_021)));
        let narrowed =
            coerce_program_value_to_type(word, ProgramType::Int32, &mut Vec::new(), &context)
                .unwrap();
        let term = crate::kernel::spec::program_value_bitvector_term(&narrowed).unwrap();
        assert_eq!(
            context.decide_boolean_operand(
                StoredConditionTerm::int32_equal(term, OldMachineTerm::constant(41))
                    .producer_view()
            ),
            Some(true)
        );
    }

    #[test]
    fn incoming_word_carriers_need_full_equality() {
        let _session = crate::kernel::VerificationSession::enter();
        let bits = OldMachineTerm::var(Variable(997_001));
        let word =
            ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(bits.clone()))
                .complete_word(Address::symbolic(Variable(997_002)));
        let other = ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(bits))
            .complete_word(Address::symbolic(Variable(997_003)));
        let empty = PureFactContext::new();
        let reconstructed = cast(word, &empty);
        let unrelated = cast(other, &empty);
        assert_eq!(reconstructed.address(), unrelated.address());
        assert!(!empty.pointer_provenance_match(&reconstructed, &unrelated));
        let target = Pointer::new(
            Address::symbolic(Variable(997_004)),
            ProgramType::Int32Pointer,
        )
        .with_bounds(Some(SubobjectBounds::new(
            Address::symbolic(Variable(997_004)),
            4u32.into(),
        )));
        let numeric = empty.assume_condition_field(
            StoredConditionTerm::address_equal(
                &reconstructed.address().clone(),
                &target.address().clone(),
            ),
            true,
        );
        assert!(!numeric.pointer_provenance_match(&reconstructed, &target));
        let relation = Proposition::condition_is(
            StoredConditionTerm::written_pointer_equal(&reconstructed.clone(), &target.clone()),
            true,
        );
        let full = numeric.assume_proposition(relation.clone());
        assert!(full.pointer_provenance_match(&reconstructed, &target));
        assert!(!full.pointer_provenance_match(&unrelated, &target));
    }

    #[test]
    fn modified_incoming_word_tag_bits_must_be_cleared_before_casting() {
        let _session = crate::kernel::VerificationSession::enter();
        let context = PureFactContext::new();
        let word = ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(
            OldMachineTerm::var(Variable(997_010)),
        ))
        .complete_word(Address::symbolic(Variable(997_011)));
        let original = cast(word.clone(), &context);
        let value_of = |paths: Vec<ExpressionPath>| {
            let [path] = paths.as_slice() else {
                panic!("one scalar result")
            };
            let ExpressionOutcome::Value(value) = &path.outcome else {
                panic!("value")
            };
            value.clone()
        };
        let tagged = value_of(super::super::operators::apply_program_bitwise_binary(
            word,
            crate::kernel::test_terms::int32_literal_value(1),
            ExecutionFacts::new(),
            Vec::new(),
            &context,
            super::super::operators::BitwiseOperation::Or,
        ));
        assert!(
            cast_program_value_to_type(
                tagged.clone(),
                ProgramType::Int32Pointer,
                IntegerConversion::Modular,
                &mut Vec::new(),
                &context
            )
            .is_err()
        );
        let cleared = value_of(super::super::operators::apply_program_bitwise_binary(
            tagged,
            crate::kernel::test_terms::int32_literal_value(!1),
            ExecutionFacts::new(),
            Vec::new(),
            &context,
            super::super::operators::BitwiseOperation::And,
        ));
        let restored = cast(cleared, &context);
        assert!(context.pointer_provenance_match(&restored, &original));
        assert!(!restored.bounds_are_known());
    }
}

/// Whether the held resources permit reading the local at `pointer` whole:
/// one element of its type's width, or, for a type of unknown size, its
/// whole object.
fn local_read_permitted(
    state: &ExecutionState,
    pointer: &Address,
    value_type: ProgramType,
    assumptions: &PureFactContext,
) -> bool {
    match value_type {
        ProgramType::Parameter(parameter) if parameter.has_abstract_size() => {
            state.resources().permits_object_access(
                &MemoryRange::access(pointer.clone(), value_type),
                false,
                assumptions,
            )
        }
        _ => resource_context_has_read(
            state.resources(),
            pointer,
            value_type.byte_width(),
            assumptions,
        ),
    }
}

#[cfg(test)]
mod checked_uint64_owning_tests {
    use super::*;

    #[test]
    fn symbolic_float_to_uint64_keeps_the_written_operation_and_bounds() {
        use crate::kernel::FloatBinaryOperator;
        use std::hash::{DefaultHasher, Hash, Hasher};

        let _session = crate::kernel::VerificationSession::enter();
        let variable = OldMachineTerm::var(Variable(994_601));
        let one = OldMachineTerm::uint64_constant(1f64.to_bits());
        let operand =
            KernelFloatType::Float64.written_binary(FloatBinaryOperator::Add, [&variable, &one]);
        let expected = OldMachineTerm::opaque_conversion("c_float64_to_uint64", operand.clone());
        let mut obligations = Vec::new();
        let value = float_to_integer_conversion_value(
            operand,
            ProgramType::Float64,
            ProgramType::UInt64,
            &mut obligations,
            &PureFactContext::new(),
        )
        .unwrap();
        let ProgramValue::UInt64(value) = value else {
            panic!("symbolic UInt64 conversion");
        };
        assert_eq!(obligations.len(), 2);
        let mut native_hash = DefaultHasher::new();
        let mut retained_hash = DefaultHasher::new();
        expected.hash(&mut native_hash);
        value.hash(&mut retained_hash);
        assert_eq!(retained_hash.finish(), native_hash.finish());
        assert_eq!(value.export_written_word(), Some(expected));
    }

    #[test]
    fn checked_uint64_owning_pointer_cast_keeps_exact_provenance() {
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let addr = Address::symbolic(Variable(1_033_964));
        let pointer = Pointer::new(addr.clone(), ProgramType::Int32Pointer);
        let exports = KernelTermExport::machine_export_count();
        let mut obligations = Vec::new();
        let integer = cast_program_value_to_type(
            ProgramValue::Pointer(pointer.clone()),
            ProgramType::UInt64,
            IntegerConversion::Modular,
            &mut obligations,
            &assumptions,
        )
        .unwrap();
        let ProgramValue::PointerInteger(record) = &integer else {
            panic!("complete pointer representation");
        };
        assert!(matches!(record.kind, PointerIntegerKind::Exact));
        assert_eq!(record.pointer.as_ref(), &pointer);
        assert!(integer.written_integer_operand().is_none());
        let (carrier, view) = integer.numeric_value().written_integer_operand().unwrap();
        assert_eq!(carrier, MachineIntegerType::UInt64);
        assert!(
            view.integer_address()
                .unwrap()
                .same_written_producer(addr.shared())
        );
        let back = cast_program_value_to_type(
            integer,
            ProgramType::Int32Pointer,
            IntegerConversion::Modular,
            &mut obligations,
            &assumptions,
        )
        .unwrap();
        assert_eq!(back, ProgramValue::Pointer(pointer));
        assert!(obligations.is_empty());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn checked_uint64_owning_symbolic_boolean_cast_keeps_truth() {
        let _session = crate::kernel::VerificationSession::enter();
        let guard = StoredConditionTerm::variable(Variable(1_033_965));
        let boolean = ProgramValue::of_stored_bool(guard.clone());
        let exports = KernelTermExport::machine_export_count();
        let mut obligations = Vec::new();
        let cast = coerce_program_value_to_type(
            boolean,
            ProgramType::UInt64,
            &mut obligations,
            &PureFactContext::new(),
        )
        .unwrap();
        let Some((MachineIntegerType::UInt64, MachineOperandView::Shared(root))) =
            cast.written_integer_operand()
        else {
            panic!("retained UInt64 result");
        };
        let KernelTermNode::BoolCast {
            destination,
            operand,
        } = root.node()
        else {
            panic!("selected Boolean cast");
        };
        assert_eq!(*destination, MachineIntegerType::UInt64);
        assert_eq!(operand, &guard.kernel_operand());
        assert!(obligations.is_empty());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn checked_uint64_owning_chained_uint8_read_cast_keeps_word32_root() {
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let point = crate::kernel::ExecutionState::new()
            .begin_function_entry_memory()
            .program_point()
            .for_exact_read();
        let address = Address::symbolic(Variable(1_033_966));
        let read =
            crate::kernel::KernelMemoryRead::at(point, &address).written_read(LoadKind::UInt8);
        let byte = ProgramValue::UInt8(
            crate::kernel::RetainedUInt8::from_read(read).expect("selected UInt8 read"),
        );
        let exports = KernelTermExport::machine_export_count();
        let mut obligations = Vec::new();
        let as_u32 = cast_program_value_to_type(
            byte,
            ProgramType::UInt32,
            IntegerConversion::Modular,
            &mut obligations,
            &assumptions,
        )
        .expect("uint8 read widens to uint32");
        assert!(matches!(as_u32, ProgramValue::UInt32(_)));
        let as_u64 = cast_program_value_to_type(
            as_u32,
            ProgramType::UInt64,
            IntegerConversion::Modular,
            &mut obligations,
            &assumptions,
        )
        .expect("widened uint8 read widens to uint64");
        assert!(matches!(as_u64, ProgramValue::UInt64(_)));
        assert!(obligations.is_empty());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[cfg(test)]
mod integer_to_float_tests {
    use super::*;

    /// The written `c_<source>_to_<float>` conversion this producer replaced.
    fn written_conversion(value: &ProgramValue, target: ProgramType) -> ProgramValue {
        let name = format!(
            "c_{}_to_{}",
            crate::kernel::program_type_spelling(value.program_type()),
            crate::kernel::program_type_spelling(target)
        );
        let term = OldMachineTerm::opaque_conversion(
            name,
            crate::kernel::spec::program_value_bitvector_term(value).unwrap(),
        );
        match target {
            ProgramType::Float32 => crate::kernel::float32(term),
            _ => crate::kernel::float64(term),
        }
    }

    fn root(value: &ProgramValue) -> KernelTerm {
        match value {
            ProgramValue::Float32(value) => value.root().clone(),
            ProgramValue::Float64(value) => value.root().clone(),
            _ => unreachable!("float value"),
        }
    }

    #[test]
    fn an_integer_converts_to_the_written_conversion_root() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = |ty, index| KernelTerm::variable(KernelType::Program(ty), Variable(index));
        let values = [
            crate::kernel::test_terms::int32_literal_value(0),
            crate::kernel::test_terms::int32_literal_value(7),
            crate::kernel::test_terms::int32_literal_value(-3i32 as u32),
            crate::kernel::test_terms::int32_literal_value(i32::MIN as u32),
            crate::kernel::test_terms::int32_literal_value(16_777_217),
            uint32(OldMachineTerm::constant(u32::MAX)),
            int64(OldMachineTerm::int64_constant(-(1 << 60) + 1)).unwrap(),
            uint64(OldMachineTerm::uint64_constant(u64::MAX)).unwrap(),
            crate::kernel::test_terms::int32_variable_value(996_101),
            ProgramValue::from_word32_root(&variable(ProgramType::UInt32, 996_102)).unwrap(),
            ProgramValue::from_narrow_root(&variable(ProgramType::Int16, 996_103)).unwrap(),
            ProgramValue::from_narrow_root(&variable(ProgramType::UInt8, 996_104)).unwrap(),
            ProgramValue::Int64(
                crate::kernel::RetainedInt64::from_exact_root(&variable(
                    ProgramType::Int64,
                    996_105,
                ))
                .unwrap(),
            ),
            ProgramValue::UInt64(
                RetainedUInt64::from_exact_root(&variable(ProgramType::UInt64, 996_106)).unwrap(),
            ),
        ];
        for value in values {
            for target in [ProgramType::Float32, ProgramType::Float64] {
                let converted = integer_to_float_value(value.clone(), target).unwrap();
                let written = written_conversion(&value, target);
                assert_eq!(converted, written, "{value:?} to {target:?}");
                assert_eq!(root(&converted), root(&written), "{value:?} to {target:?}");
            }
        }
    }
}

#[cfg(test)]
mod promotion_root_tests {
    use super::*;

    /// The root promotion is the written word's C conversion, built without
    /// exporting the operand, and it refuses exactly the promotions the
    /// written route refuses.
    #[test]
    fn promoted_roots_export_to_the_written_promotion() {
        use MachineIntegerType as T;
        let _session = crate::kernel::VerificationSession::enter();
        let sources = [T::Int8, T::UInt8, T::Int16, T::UInt16, T::Int32, T::UInt32];
        for (index, source) in sources.into_iter().enumerate() {
            let value = source.symbolic_value(Variable(997_100 + index as u64));
            for destination in [T::Int32, T::UInt32, T::Int64, T::UInt64] {
                let written = promote_program_path_value(value.clone(), destination);
                let root = promote_program_path_root(&value, destination);
                assert_eq!(
                    written.is_some(),
                    root.is_some(),
                    "{source:?} -> {destination:?}"
                );
                if let (Some(written), Some(root)) = (written, root) {
                    assert_eq!(
                        KernelTermExport::condition_machine_operand(&root).ok(),
                        Some(written),
                        "{source:?} -> {destination:?}"
                    );
                }
            }
        }
    }
}
