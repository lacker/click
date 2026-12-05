//! Preserve an explicit pointer cast's selected read and recover the complete
//! word when checking the resulting pointer.

use super::*;

thread_local! {
    static KEEP_WRITTEN_READ: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub(in crate::kernel) struct PointerWordCastScope(bool);

impl PointerWordCastScope {
    pub(super) fn enter(expression: &SpecExpression, target: ProgramType) -> Self {
        // This boundary covers one complete read optionally cleared with a
        // written mask. Other cast operands keep their existing producers.
        let read = |expression: &SpecExpression| {
            matches!(
                expression,
                SpecExpression::MemoryLoad {
                    value_type: ProgramType::UInt64 | ProgramType::Int64,
                    ..
                }
            )
        };
        let literal = |expression: &SpecExpression| {
            let expression = match expression {
                SpecExpression::BitwiseNot(operand) => operand,
                expression => expression,
            };
            matches!(expression, SpecExpression::Value(value)
                if value.value().written_machine().is_some_and(|(_, word)| word.written_leaf().is_some_and(|leaf|
                    matches!(leaf, crate::kernel::WrittenMachineLeaf::Literal(..)))))
        };
        let keep = target.is_object_pointer()
            && (read(expression)
                || matches!(expression, SpecExpression::BitwiseAnd(left, right)
                    if (read(left) && literal(right)) || (read(right) && literal(left))));
        Self(KEEP_WRITTEN_READ.replace(keep))
    }

    pub(in crate::kernel) fn keeps_written_read() -> bool {
        KEEP_WRITTEN_READ.get()
    }
}

impl Drop for PointerWordCastScope {
    fn drop(&mut self) {
        KEEP_WRITTEN_READ.set(self.0);
    }
}

pub(in crate::kernel) fn checked_value(
    cast: &Pointer,
    assumptions: &PureFactContext,
) -> Option<Pointer> {
    // The opaque bounds owner identifies the complete written read. A member
    // selection or other pointer conversion may have supplied different bounds.
    let origin = cast.complete_word_read_origin()?;
    let operand = cast.integer_cast_operand()?;
    let root = operand.producer_root();
    let bits = match &root {
        Some(root) => MachineOperandView::Shared(root),
        None => operand.value().written_machine()?.1,
    };
    let ((point, cell, kind), mask) = match bits.binary() {
        Some((
            format @ (MachineIntegerType::Int64 | MachineIntegerType::UInt64),
            MachineBinaryOp::BitwiseAnd,
            [left, right],
        )) => {
            if let Some(read) = left.written_read_point() {
                (read, Some((format, right.literal()?, false)))
            } else {
                (
                    right.written_read_point()?,
                    Some((format, left.literal()?, true)),
                )
            }
        }
        None => (bits.written_read_point()?, None),
        _ => return None,
    };
    if cell != origin.defining_address || Some(kind) != LoadKind::of_type(ProgramType::UInt64) {
        return None;
    }
    let stored = crate::kernel::memory_history::complete_pointer_carrier_read_at(point, &cell)
        .or_else(|| {
            // The immediately recorded store supplies the complete word when
            // the checked premises identify its destination with this read.
            let edge = point.seen_memory().derivation()?;
            let MemoryDerivation::Store { pointer, value, .. } = edge.as_ref() else {
                return None;
            };
            if value.byte_width() != C_POINTER_BYTE_WIDTH {
                return None;
            }
            let alias =
                Proposition::condition_is(StoredConditionTerm::address_equal(pointer, &cell), true);
            assumptions.consult_pointer_equality_premise(&alias)?;
            crate::kernel::fact_stability::chosen_by_facts(
                "pointer word from the store a pointer equality places at the read",
            );
            Some(value.value().clone())
        })?;
    let ExecutionValue::Native(value @ ProgramValue::PointerInteger(_)) = stored else {
        return None;
    };
    let mut obligations = Vec::new();
    let value = if let Some((format, mask, reversed)) = mask {
        let mask = format.value_from_term(mask)?;
        let (left, right) = if reversed {
            (mask, value)
        } else {
            (value, mask)
        };
        let mut paths = crate::kernel::eval::apply_program_bitwise_binary(
            left,
            right,
            ExecutionFacts::new(),
            Vec::new(),
            assumptions,
            BitwiseOperation::And,
        );
        if paths.len() != 1 {
            return None;
        }
        let path = paths.pop()?;
        obligations = path.obligations;
        let ExpressionOutcome::Value(value @ ProgramValue::PointerInteger(_)) = path.outcome else {
            return None;
        };
        value
    } else {
        value
    };
    let value = apply_spec_cast(
        value,
        cast.program_type(),
        ExecutionFacts::new(),
        obligations,
        assumptions,
    )
    .pop()?;
    if !value.obligations.is_empty() {
        return None;
    }
    let ExpressionOutcome::Value(ProgramValue::Pointer(pointer)) = value.outcome else {
        return None;
    };
    Some(pointer)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pointer_cast_operands_keep_both_mask_orders_and_the_exact_read_version() {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let cell = Address::symbolic(Variable(1_099_747));
        let format = MachineIntegerType::UInt64;
        let kind = LoadKind::of_type(format.program_type()).unwrap();
        let points =
            std::array::from_fn::<_, 2, _>(|_| ProgramPoint::starting_at(&memory).for_exact_read());
        assert_ne!(points[0].read_version_id(), points[1].read_version_id());
        for point in points {
            let read = OldMachineTerm::read_named(point.clone(), cell.clone(), kind);
            let mask = OldMachineTerm::uint64_constant(!7);
            for mask_index in [0, 1] {
                let [left, right] = if mask_index == 0 {
                    [mask.clone(), read.clone()]
                } else {
                    [read.clone(), mask.clone()]
                };
                let bits = OldMachineTerm::written_binary(
                    format,
                    MachineBinaryOp::BitwiseAnd,
                    left,
                    right,
                );
                let cast = Pointer::from_read_at(
                    Address::from_integer_address(bits),
                    ProgramType::UInt64Pointer,
                    &point,
                    &cell,
                );
                let operand = cast.integer_cast_operand().unwrap();
                let root = operand.producer_root().unwrap();
                let (actual_format, op, children) =
                    MachineOperandView::Shared(&root).binary().unwrap();
                assert_eq!((actual_format, op), (format, MachineBinaryOp::BitwiseAnd));
                assert_eq!(
                    children[mask_index].written_literal_bits(),
                    Some((format, u128::from(!7u64)))
                );
                let (selected, address, load_kind) =
                    children[1 - mask_index].written_read_point().unwrap();
                assert_eq!(selected.read_version_id(), point.read_version_id());
                assert_eq!((address, load_kind), (cell.clone(), kind));
                assert!(checked_value(&cast, &PureFactContext::new()).is_none());
                assert!(!operand.has_written_machine_output());
            }
            let declared =
                crate::kernel::eval::load_variable_for_exact_cell(&point, &cell, kind, 8);
            let address = Address::from_integer_address(OldMachineTerm::var(declared));
            let cast =
                Pointer::from_read_at(address.clone(), ProgramType::UInt64Pointer, &point, &cell);
            let root = cast
                .integer_cast_operand()
                .unwrap()
                .producer_root()
                .unwrap();
            assert_eq!(
                MachineOperandView::Shared(&root).variable(),
                Some(&declared)
            );
            assert!(
                MachineOperandView::Shared(&root)
                    .written_read_point()
                    .is_none()
            );
            assert!(
                address
                    .offset_by_bytes(1)
                    .shared()
                    .integer_address_operand()
                    .is_none()
            );
        }
    }
    #[test]
    fn checked_pointer_word_cast_keeps_the_selected_cell_and_recovers_its_complete_pointer() {
        let _session = crate::kernel::VerificationSession::enter();
        let written = Address::symbolic(Variable(1_099_733));
        let selected = Address::symbolic(Variable(1_099_734));
        let target = Address::symbolic(Variable(1_099_735));
        let pointee = ProgramType::UInt64Pointer;
        let pointer = Pointer::new(target.offset_by_bytes(8), pointee)
            .with_provenance(target.clone())
            .with_bounds(Some(SubobjectBounds::constant(target, 24)));
        assert_ne!(pointer.address(), pointer.provenance());
        let bits = OldMachineTerm::integer_address(pointer.address().clone());
        let word = ProgramValue::UInt64(bits.clone());
        let complete = ProgramValue::PointerInteger(PointerIntegerValue {
            numeric: Box::new(word.clone()),
            pointer: Box::new(pointer.clone()),
            kind: PointerIntegerKind::Exact,
        });
        let observe = |memory: &SymbolicMemory| {
            let point = ProgramPoint::of_memory(memory);
            let word_kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
            let bits = OldMachineTerm::read_named(point.clone(), selected.clone(), word_kind);
            let cast = Pointer::from_read_at(
                Address::from_integer_address(bits),
                pointee,
                &point,
                &selected,
            );
            let operand = cast.integer_cast_operand().unwrap();
            assert!(!operand.has_written_machine_output());
            let root = operand.producer_root().unwrap();
            let (read_point, cell, kind) = MachineOperandView::Shared(&root)
                .written_read_point()
                .unwrap();
            assert_eq!(read_point.read_version_id(), point.read_version_id());
            assert_eq!(read_point.seen_memory(), point.seen_memory());
            assert_eq!(cell, selected);
            assert_eq!(kind, word_kind);
            cast
        };
        let before = SymbolicMemory::new();
        let stored = before.clone().store(written.clone(), complete);
        let cast = observe(&stored);
        let empty = PureFactContext::new();
        assert!(checked_value(&cast, &empty).is_none());
        let known = empty.assume_proposition(Proposition::condition_is(
            StoredConditionTerm::address_equal(&written, &selected),
            true,
        ));
        let recovered = checked_value(&cast, &known).expect("the complete selected word");
        assert_eq!(recovered.address(), pointer.address());
        assert_eq!(recovered.provenance(), pointer.provenance());
        assert_eq!(recovered.bounds(), pointer.bounds());
        let only_bits = before.store(written.clone(), word);
        assert!(checked_value(&observe(&only_bits), &known).is_none());
        let partial = stored.store(
            written.offset_by_bytes(4),
            ProgramValue::UInt32(0u32.into()),
        );
        assert!(checked_value(&observe(&partial), &known).is_none());
        assert_eq!(checked_value(&cast, &known), Some(pointer));
        assert!(
            !cast
                .integer_cast_operand()
                .unwrap()
                .has_written_machine_output()
        );
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/spec/pointer_word_cast.rs");
}
