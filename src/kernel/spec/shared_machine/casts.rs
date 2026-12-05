//! Producer casts preserve the language conversion table's written term.
use super::*;
use crate::kernel::MachineCastSpelling as E;

pub(in crate::kernel::spec) fn cast(value: &SpecValue, target: ProgramType) -> Option<KernelTerm> {
    cast_in_evaluation(value, target, true)
}

pub(in crate::kernel::spec) fn cast_in_evaluation(
    value: &SpecValue,
    target: ProgramType,
    retain_other_results: bool,
) -> Option<KernelTerm> {
    if value.program_type() == ProgramType::Bool
        && let Some(destination) = MachineIntegerType::from_program_type(target)
    {
        let guard = if let SpecValue::Shared(root) = value
            && (retain_other_results || root.ty() == &KernelType::Bool)
            && let Some(truth) = value.boolean()
        {
            truth
        } else {
            let native = value.native();
            let ProgramValue::Bool(word) = native.as_ref() else {
                return None;
            };
            if retain_other_results && matches!(value, SpecValue::Native(_)) {
                KernelTermImport::default().truth_of_bool_word(word)
            } else {
                StoredConditionTerm::truth_of_bool_word(word).kernel_operand()
            }
        };
        return Some(KernelTerm::boolean_cast(destination, guard));
    }
    // A comparison of written words is filed as a machine predicate.
    // Its native input keeps that spelling across the whole cast chain.
    if !retain_other_results || matches!(value, SpecValue::Native(_)) {
        return None;
    }
    if let Some(result) = float_producing_cast(value, target) {
        return Some(result);
    }
    cast_signedness(value, target)
        .or_else(|| cast_widening(value, target))
        .or_else(|| cast_narrowing(value, target))
        .or_else(|| cast_wide(value, target))
}

/// Execution's modulo conversion folds its source at the written width before
/// building the destination. Checked Boolean conversions have no range debt.
pub(in crate::kernel) fn execution_machine_cast(
    value: &SpecValue,
    destination: MachineIntegerType,
    mode: IntegerCastMode,
) -> Option<KernelTerm> {
    if destination.format().bits() > 64 {
        return None;
    }
    if mode == IntegerCastMode::UInt64BitsToInt64 {
        use MachineIntegerType as T;
        let (T::UInt64, MachineOperandView::Shared(root)) = value.machine()? else {
            return None;
        };
        if destination != T::Int64 || !root.is_shared_machine_operand() {
            return None;
        }
        return match root.node() {
            KernelTermNode::MachineCast {
                encoding: E::UInt64FromInt64 | E::UInt64From32 | E::UInt64FromInt32,
                ..
            } => Some(cast_root(root, T::UInt64, T::Int64)),
            KernelTermNode::MachineLiteral(_)
            | KernelTermNode::Variable(_)
            | KernelTermNode::MemoryLoad { .. } => {
                Some(root.checking_machine_cast_preserving_sign_pairs(T::UInt64, T::Int64))
            }
            node if owns_written_read(node) => {
                Some(root.checking_machine_cast_preserving_sign_pairs(T::UInt64, T::Int64))
            }
            KernelTermNode::MachineIf { arguments }
                if crate::kernel::BooleanOperandView::Shared(&arguments[0])
                    .constant()
                    .is_none() =>
            {
                Some(root.checking_machine_cast_preserving_sign_pairs(T::UInt64, T::Int64))
            }
            _ => None,
        };
    }
    let target = destination.program_type();
    if value.program_type() == ProgramType::Bool
        && matches!(
            mode,
            IntegerCastMode::Standard
                | IntegerCastMode::CConversion
                | IntegerCastMode::ResultConversion
                | IntegerCastMode::Modulo
        )
    {
        return cast_in_evaluation(value, target, false);
    }
    if !matches!(
        mode,
        IntegerCastMode::Modulo | IntegerCastMode::CConversion | IntegerCastMode::ResultConversion
    ) {
        return None;
    }
    let (source, operand) = value.machine()?;
    if source.format().bits() > 64 {
        return None;
    }
    // Rust and C++20 fold a literal before applying the word conversion.
    // C applies the conversion table directly, including its literal spelling.
    if mode == IntegerCastMode::Modulo
        && let Some(constant) = operand
            .written_literal()
            .and_then(|literal| literal.constant_at(source))
    {
        let bits = constant.convert_modulo(destination.format()).bits();
        return Some(KernelTerm::machine_word(destination, bits));
    }
    if source == destination {
        let MachineOperandView::Shared(root) = operand else {
            return None;
        };
        return root.is_shared_machine_operand().then(|| root.clone());
    }
    cast_operand(operand, source, destination)
}

/// Float-producing conversions preserve shared operands. Float-to-integer
/// conversion keeps the existing finite/range-obligation producer boundary.
fn float_producing_cast(value: &SpecValue, target: ProgramType) -> Option<KernelTerm> {
    let target_format = KernelFloatType::from_program_type(target)?;
    let root = value.shared()?;
    let source = value.program_type();
    if let Some(float) = value.float() {
        if source == target {
            return Some(root.clone());
        }
        if let Some(bits) = float.constant_bits() {
            let literal = match float.format() {
                KernelFloatType::Float32 => OldMachineTerm::constant(bits as u32),
                KernelFloatType::Float64 => OldMachineTerm::uint64_constant(bits),
            };
            let native = OldMachineTerm::opaque_conversion(
                format!(
                    "c_{}_to_{}",
                    crate::kernel::program_type_spelling(source),
                    crate::kernel::program_type_spelling(target)
                ),
                literal,
            );
            return Some(KernelTermImport::default().float(target_format, &native));
        }
    } else {
        let format = MachineIntegerType::from_program_type(source)?;
        if format.format().bits() > 64
            || !root.is_shared_machine_operand()
            || root.machine_constant_reading().is_some()
        {
            // The existing literal producer owns integer rounding. Its native
            // input is a scalar result, not a symbolic prefix to reconstruct.
            return None;
        }
    }
    KernelTerm::numeric_float_convert(target, source, root.clone()).ok()
}

/// Narrowing retains the existing modular truncation and low-word rules.
pub(in crate::kernel::spec) fn cast_narrowing(
    value: &SpecValue,
    target: ProgramType,
) -> Option<KernelTerm> {
    let (source, operand) = value.machine()?;
    let destination = MachineIntegerType::from_program_type(target)?;
    if source.format().bits() <= destination.format().bits() || source.format().bits() > 64 {
        return None;
    }
    cast_operand(operand, source, destination)
}

/// Widen at the source operand's written signedness.
pub(in crate::kernel::spec) fn cast_widening(
    value: &SpecValue,
    target: ProgramType,
) -> Option<KernelTerm> {
    let (source, operand) = value.machine()?;
    let destination = MachineIntegerType::from_program_type(target)?;
    if source.format().bits() >= destination.format().bits() || destination.format().bits() > 64 {
        return None;
    }
    cast_operand(operand, source, destination)
}

/// Same-width signedness conversions preserve the written sign-cast pair.
pub(in crate::kernel::spec) fn cast_signedness(
    value: &SpecValue,
    target: ProgramType,
) -> Option<KernelTerm> {
    let (source, operand) = value.machine()?;
    let destination = MachineIntegerType::from_program_type(target)?;
    if source == destination
        || source.format().bits() != destination.format().bits()
        || source.format().bits() > 64
    {
        return None;
    }
    cast_operand(operand, source, destination)
}

/// Import ordinary machine operands once, preserving any registered read's
/// written variable. Opaque inputs continue through the language conversion.
fn cast_operand(
    operand: MachineOperandView<'_>,
    source: MachineIntegerType,
    destination: MachineIntegerType,
) -> Option<KernelTerm> {
    let imported;
    let root = match operand {
        MachineOperandView::Shared(root) => root,
        MachineOperandView::Old(word @ OldMachineTerm::MemoryLoad(point, cell, kind))
            if source.format().bits() == 64
                && Some(*kind) == crate::kernel::LoadKind::of_type(source.program_type())
                && point.point().read_version_id().is_some()
                && KernelTerm::scalar_read_address(cell.address()).is_some() =>
        {
            // At the owned cast boundary the written input already has its
            // Load; importing only the descriptor would discard that handle.
            imported = KernelTerm::owned_written_machine_operand(source, word.clone());
            &imported
        }
        MachineOperandView::Old(word) => {
            imported =
                KernelTermImport::for_exact_field_inputs().machine_arithmetic(source, word)?;
            &imported
        }
    };
    root.is_shared_machine_operand()
        .then(|| cast_root(root, source, destination))
}

fn owns_written_read(node: &KernelTermNode) -> bool {
    matches!(
        node.written_word_slot(),
        Some(crate::kernel::WrittenWordSlot::Read(..))
    )
}

fn cast_root(
    root: &KernelTerm,
    source: MachineIntegerType,
    destination: MachineIntegerType,
) -> KernelTerm {
    // Only explicit native leaves use the native constructor. Shared prefixes
    // never cross this boundary, including when their leaf is opaque.
    let native = match root.node() {
        node if owns_written_read(node)
            || matches!(
                node.written_word_slot(),
                Some(crate::kernel::WrittenWordSlot::Leaf(..))
            ) =>
        {
            None
        }
        KernelTermNode::MachineObservationInput { .. } | KernelTermNode::WrittenMachine(_) => {
            root.machine_conversion_leaf().cloned()
        }
        KernelTermNode::MachineLiteral(_) => root.retained_machine_leaf(),
        _ => None,
    };
    if let Some(native) = native {
        let converted =
            crate::kernel::machine_integer::conversion::convert_term(source, destination, native);
        return KernelTerm::retained_machine_operand(
            destination,
            crate::kernel::MachineOperandView::Old(&converted),
        );
    }
    let result = if source.format().bits() < 64 {
        // Producer syntax keeps the native constructor's inverse sign pair;
        // checking is allowed a different numeric reading of that pair.
        root.checking_machine_cast_preserving_sign_pairs(source, destination)
    } else if destination == MachineIntegerType::Int64 {
        // Match int64_from_uint64_bits, including its selected extension roots.
        match root.node() {
            KernelTermNode::MachineCast {
                encoding: E::UInt64FromInt64,
                operand,
                ..
            } => operand.clone(),
            KernelTermNode::MachineCast {
                encoding: E::UInt64From32,
                operand,
                ..
            } => {
                operand.checking_legacy_machine_conversion(MachineIntegerType::UInt32, destination)
            }
            KernelTermNode::MachineCast {
                encoding: E::UInt64FromInt32,
                operand,
                ..
            } => operand.checking_legacy_machine_conversion(MachineIntegerType::Int32, destination),
            _ => root.clone(),
        }
    } else {
        root.checking_legacy_machine_conversion(source, destination)
    };
    result.with_machine_observation_type(destination)
}

/// The bounded 128-bit profile uses the same modular generic cast as the
/// language conversion table, admitting only its existing typed operands.
fn cast_wide(value: &SpecValue, target: ProgramType) -> Option<KernelTerm> {
    let SpecValue::Shared(root) = value else {
        return None;
    };
    let source = MachineIntegerType::from_program_type(value.program_type())?;
    let destination = MachineIntegerType::from_program_type(target)?;
    if source == destination
        || (source.format().bits() != 128 && destination.format().bits() != 128)
        || !root.is_shared_machine_operand()
        || !MachineOperandView::Shared(root).accepts_cast_operand(source)
    {
        return None;
    }
    if matches!(
        root.node(),
        KernelTermNode::MachineObservationInput { .. } | KernelTermNode::WrittenMachine(_)
    ) {
        let converted = crate::kernel::machine_integer::conversion::convert_term(
            source,
            destination,
            root.machine_conversion_leaf()?.clone(),
        );
        return Some(KernelTerm::retained_machine_operand(
            destination,
            MachineOperandView::Old(&converted),
        ));
    }
    Some(root.checking_machine_cast_preserving_sign_pairs(source, destination))
}

#[test]
fn execution_cast_keeps_the_registered_word_slot_cold() {
    use crate::kernel::{Address, ExecutionValue, KernelMemoryRead, KernelTermExport, LoadKind};
    use MachineIntegerType as T;

    let _session = crate::kernel::VerificationSession::enter();
    let point = crate::kernel::ExecutionState::new()
        .begin_function_entry_memory()
        .program_point()
        .for_exact_read();
    let address = Address::symbolic(Variable(997_660));
    let kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
    let read = KernelMemoryRead::at(point.clone(), &address).written_read(kind);
    let root = KernelTerm::owned_written_machine_operand(T::UInt64, read.clone().into_word());
    let input = ExecutionValue::Shared(root.clone());
    let exports = KernelTermExport::machine_export_count();
    for (destination, mode, spelling) in [
        (T::UInt32, IntegerCastMode::Modulo, E::UInt32From64),
        (T::Int32, IntegerCastMode::CConversion, E::UInt32From64),
        (T::Int16, IntegerCastMode::ResultConversion, E::Generic),
        (T::Int64, IntegerCastMode::UInt64BitsToInt64, E::Generic),
    ] {
        let result = execution_machine_cast(&input, destination, mode).unwrap();
        assert_eq!(
            result.ty(),
            &KernelType::Program(destination.program_type())
        );
        let KernelTermNode::MachineCast {
            operand, encoding, ..
        } = result.node()
        else {
            panic!("a symbolic cast keeps its written operand");
        };
        assert_eq!(*encoding, spelling);
        assert_eq!(operand, &root);
    }
    let signed = ExecutionValue::Native(ProgramValue::Int64(read.clone().into_word()));
    let widened = execution_machine_cast(&signed, T::UInt64, IntegerCastMode::Modulo).unwrap();
    let KernelTermNode::MachineCast {
        operand,
        encoding: E::UInt64FromInt64,
        ..
    } = widened.node()
    else {
        panic!("a signed read keeps its own producer in the unsigned conversion");
    };
    assert_eq!(operand.ty(), &KernelType::Program(ProgramType::Int64));
    assert!(matches!(
        operand.node().written_word_slot(),
        Some(crate::kernel::WrittenWordSlot::Read(held, output))
            if held.identity() == read.identity() && output.get().is_none()
    ));
    assert!(matches!(
        root.node().written_word_slot(),
        Some(crate::kernel::WrittenWordSlot::Read(held, output))
            if held.identity() == read.identity() && output.get().is_none()
    ));
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}
