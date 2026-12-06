//! Construct a specification pointer displacement from the written index.
use super::*;

pub(super) fn pointer_index_displacement(
    value: &SpecValue,
    byte_width: u32,
) -> Option<AddressOffset> {
    use crate::kernel::SharedAddressOffset;
    use MachineIntegerType as T;

    let bool_guard = || {
        if let Some(guard) = value.boolean() {
            return Some(guard);
        }
        let root = value.shared()?;
        if root.ty() != &crate::kernel::KernelType::Program(ProgramType::Bool) {
            return None;
        }
        let truth =
            |word: &OldMachineTerm| StoredConditionTerm::truth_of_bool_word(word).kernel_operand();
        match root.node() {
            KernelTermNode::Variable(variable) => Some(truth(&OldMachineTerm::var(*variable))),
            KernelTermNode::ImportedScalar(input) => Some(truth(input.value())),
            _ => match root.written_argument()? {
                PureFunctionArgument::Value(ProgramValue::Bool(word)) => Some(truth(word)),
                _ => None,
            },
        }
    };
    let (format, operand) = if let Some(guard) = bool_guard() {
        (T::Int32, KernelTerm::boolean_cast(T::Int32, guard))
    } else {
        let (source, word) = match value {
            SpecValue::Native(ProgramValue::PointerInteger(record)) => {
                record.numeric.numeric_value().written_integer_operand()?
            }
            _ => value.written_machine()?,
        };
        let root = KernelTerm::retained_machine_operand(source, word);
        match source {
            T::Int8 | T::Int16 | T::UInt8 | T::UInt16 => {
                (T::Int32, root.promote_narrow_to_int32(source))
            }
            T::UInt32 => (
                T::UInt64,
                root.checking_legacy_machine_conversion(source, T::UInt64),
            ),
            T::Int32 | T::Int64 | T::UInt64 => (source, root),
            T::UInt128 | T::Int128 => return None,
        }
    };
    let width = i64::from(byte_width);
    let word = MachineOperandView::Shared(&operand);
    // Widening before a signed multiply admits an exact int32 scale, provided
    // the combined stride still fits the same byte-width domain.
    if format == T::Int64 {
        let widened = |word: MachineOperandView<'_>| match word.cast() {
            Some((crate::kernel::MachineCastSpelling::Int64From32, _, _, index)) => {
                Some(KernelTerm::retained_machine_operand(T::Int32, index))
            }
            _ => None,
        };
        if let Some(index) = widened(word) {
            return Some(narrow_displacement(&index, width));
        }
        if let Some((T::Int64, MachineBinaryOp::Multiply, [left, right])) = word.binary() {
            for (index, stride) in [(left, right), (right, left)] {
                if let Some(index) = widened(index)
                    && let Some(crate::kernel::WrittenMachineLeaf::Literal(T::Int64, bits)) =
                        stride.written_leaf()
                    && let Ok(stride) = u32::try_from(bits)
                    && let Some(combined) = stride.checked_mul(byte_width)
                {
                    return Some(narrow_displacement(&index, i64::from(combined)));
                }
            }
        }
    }
    if format == T::Int32 {
        return Some(narrow_displacement(&operand, width));
    }
    let unsigned = format == T::UInt64;
    let constant = if unsigned {
        word.uint64_constant().and_then(|n| i64::try_from(n).ok())
    } else {
        word.int64_constant()
    };
    if let Some(bytes) = constant.and_then(|n| n.checked_mul(width)) {
        return Some(AddressOffset::constant(bytes));
    }
    let index = SharedAddressOffset::exact_index(&operand.with_machine_observation_type(T::Int64));
    Some(AddressOffset::int64_scaled(index, width, unsigned))
}

fn narrow_displacement(index: &KernelTerm, width: i64) -> AddressOffset {
    if let Some(n) = MachineOperandView::Shared(index).word32_constant() {
        AddressOffset::constant(i64::from(n as i32) * width)
    } else {
        AddressOffset::int32_scaled(
            crate::kernel::SharedAddressOffset::exact_index(index),
            width,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{
        KernelMemoryRead, KernelTermExport, MachineCastSpelling as Cast, MachineIntegerType as T,
    };

    #[test]
    fn specification_pointer_indices_keep_promoted_reads_at_each_selected_point() {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::symbolic(Variable(10993684));
        let before = ExecutionState::new();
        let after = before.clone().with_memory(before.memory().clone().store(
            Address::symbolic(Variable(10993685)),
            ProgramValue::Int32(17u32.into()),
        ));
        for (format, kind, cast) in [
            (T::Int8, LoadKind::Int8, Cast::Generic),
            (T::UInt32, LoadKind::UInt32, Cast::UInt64From32),
        ] {
            let mut selected = Vec::new();
            for state in [&before, &after] {
                let read = KernelMemoryRead::at(state.program_point().for_exact_read(), &cell)
                    .scalar_operand(format, kind);
                let state = state
                    .clone()
                    .with_retained_local("index", read.clone().into());
                let base = Address::symbolic(Variable(10993687));
                let exports = KernelTermExport::machine_export_count();
                let mut execution = ExecutionBudget::default();
                let paths = evaluate_spec_pointer_offset_paths_in(
                    SpecScope::new(&state, None, &NO_ALGEBRAIC_BINDINGS),
                    &SpecExpression::value(ProgramValue::pointer(base)),
                    &SpecExpression::ProgramExpression(ProgramExpression::Variable("index".into())),
                    8,
                    &PureFactContext::new(),
                    &mut SpecEvaluation::logical(&mut execution),
                )
                .unwrap();
                let offset = &paths[0].value.pointer().unwrap().address().offset;
                let index = match (format, offset.view()) {
                    (
                        T::Int8,
                        OffsetView::Int32Scaled {
                            index,
                            byte_width: 8,
                        },
                    )
                    | (
                        T::UInt32,
                        OffsetView::Int64Scaled {
                            index,
                            byte_width: 8,
                            unsigned: true,
                        },
                    ) => index,
                    _ => panic!("index format and scale"),
                };
                let (actual, source, _, child) = index.operand_view().cast().unwrap();
                assert_eq!((actual, source), (cast, format));
                assert!(matches!(child, MachineOperandView::Shared(root) if root == &read));
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert!(!read.has_cached_native_argument());
                selected.push(read);
            }
            assert_ne!(selected[0], selected[1]);
        }
    }

    #[test]
    fn specification_pointer_indices_promote_a_declared_c_boolean_without_export() {
        let _session = crate::kernel::VerificationSession::enter();
        let name = Variable(10993689);
        let declared =
            KernelTerm::variable(crate::kernel::KernelType::Program(ProgramType::Bool), name);
        let input = ProgramValue::Bool(OldMachineTerm::var(name));
        let expected = pointer_index_displacement(&input.into(), 4).unwrap();
        let exports = KernelTermExport::machine_export_count();
        let selected = pointer_index_displacement(&declared.clone().into(), 4).unwrap();
        assert_eq!(selected, expected);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!declared.has_cached_native_argument());
        for (truth, bytes) in [(false, 0), (true, 4)] {
            assert_eq!(
                pointer_index_displacement(&KernelTerm::boolean_literal(truth).into(), 4)
                    .unwrap()
                    .as_const(),
                Some(bytes)
            );
        }
    }

    #[test]
    fn specification_pointer_indices_fold_signed_values_and_refuse_nonindices() {
        let negative = KernelTerm::written_machine_literal(T::Int16, u128::from((-5_i16) as u16));
        assert_eq!(
            pointer_index_displacement(&negative.into(), 4)
                .unwrap()
                .as_const(),
            Some(-20)
        );
        let wide = KernelTerm::written_machine_literal(T::UInt64, u128::from(u64::MAX));
        assert!(matches!(
            pointer_index_displacement(&wide.into(), 4).unwrap().view(),
            OffsetView::Int64Scaled { unsigned: true, .. }
        ));
        assert!(
            pointer_index_displacement(
                &KernelTerm::written_machine_literal(T::Int128, 1).into(),
                1
            )
            .is_none()
        );
        assert!(pointer_index_displacement(&ProgramValue::Void.into(), 1).is_none());
    }
}
