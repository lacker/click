//! Checked written identity for the plain UInt64 operator payload.
use super::*;
use crate::kernel::execution_value::storage_keys::ScalarStorageKey;
use crate::kernel::primitives::kernel_term::StoredBinaryOperand;
use std::cmp::Ordering;
use std::collections::HashSet;
use std::hash::{Hash, Hasher};

#[derive(Clone)]
pub(super) struct RetainedArithmeticWord {
    root: KernelTerm,
    key: Key,
}

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
enum Key {
    // Match the corresponding OldMachineTerm field order. Binary children
    // compare and hash as stored operands, not as standalone machine words.
    Binary(
        MachineBinaryOp,
        MachineIntegerType,
        [StoredBinaryOperand; 2],
    ),
    Unary(ScalarStorageKey),
}

impl RetainedArithmeticWord {
    pub(super) fn from_root(root: KernelTerm) -> Result<Self, KernelTerm> {
        if root.ty() != &KernelType::Program(ProgramType::UInt64)
            || !matches!(
                root.node(),
                KernelTermNode::MachineBinary { .. } | KernelTermNode::MachineUnary { .. }
            )
            || !has_written_arithmetic_children(&root)
        {
            return Err(root);
        }
        let key = match root.node() {
            KernelTermNode::MachineBinary {
                format,
                operator,
                arguments,
            } if format.format().bits() == 64 => Key::Binary(
                *operator,
                *format,
                arguments.clone().map(StoredBinaryOperand::new),
            ),
            KernelTermNode::MachineUnary { format, .. } if format.format().bits() == 64 => {
                Key::Unary(root.scalar_storage_key())
            }
            _ => return Err(root),
        };
        Ok(Self { root, key })
    }

    pub(super) fn root(&self) -> &KernelTerm {
        &self.root
    }

    pub(super) fn into_root(self) -> KernelTerm {
        self.root
    }

    pub(super) fn rank(&self) -> isize {
        match self.key {
            Key::Binary(..) => 2,
            Key::Unary(_) => 3,
        }
    }
}

/// Inspect typed children before using the existing written storage readers.
/// Those readers have compatibility behavior for other shapes. In particular,
/// a read without an existing Load must not enter their interning fallback.
pub(super) fn has_written_arithmetic_children(root: &KernelTerm) -> bool {
    let mut pending = vec![root];
    let mut seen = HashSet::new();
    while let Some(root) = pending.pop() {
        if !seen.insert(root.id()) {
            continue;
        }
        crate::instrumentation::record_deterministic_work(1);
        match root.node() {
            KernelTermNode::MachineBinary { arguments, .. } => pending.extend(arguments),
            KernelTermNode::MachineUnary { operand, .. }
            | KernelTermNode::MachineCast { operand, .. } => pending.push(operand),
            KernelTermNode::MachineLiteral(_)
            | KernelTermNode::ThreadHandle(_)
            | KernelTermNode::ApplicationCount(_) => {}
            KernelTermNode::IntegerAddress { address, .. } if address.written().is_ok() => {}
            KernelTermNode::Variable(variable)
                if root.is_machine_variable() && !crate::kernel::is_load_variable(variable) => {}
            node if node.exact_written_call_key().is_some() => {}
            node => match node.written_word_slot() {
                Some(
                    WrittenWordSlot::Leaf(..)
                    | WrittenWordSlot::Read(..)
                    | WrittenWordSlot::Binary(..)
                    | WrittenWordSlot::Address(..)
                    | WrittenWordSlot::Count(..),
                ) => {}
                Some(slot @ WrittenWordSlot::Compound(..))
                    if ExactWrittenKey::from_slot(slot).is_some() => {}
                Some(WrittenWordSlot::Produced(producer)) => {
                    if let Some(child) = producer.root() {
                        pending.push(child);
                    } else if producer.owned_written_read_key().is_none() {
                        return false;
                    }
                }
                _ => return false,
            },
        }
    }
    true
}

impl std::fmt::Debug for RetainedArithmeticWord {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("RetainedArithmeticWord")
            .field("root", &self.root.id())
            .finish()
    }
}

impl PartialEq for RetainedArithmeticWord {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key
    }
}

impl Eq for RetainedArithmeticWord {}

impl PartialOrd for RetainedArithmeticWord {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for RetainedArithmeticWord {
    fn cmp(&self, other: &Self) -> Ordering {
        self.key.cmp(&other.key)
    }
}

impl Hash for RetainedArithmeticWord {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.rank().hash(state);
        match &self.key {
            Key::Binary(op, format, [left, right]) => {
                op.hash(state);
                format.hash(state);
                left.hash(state);
                right.hash(state);
            }
            Key::Unary(key) => key.hash(state),
        }
    }
}

pub(super) fn constant(root: &KernelTerm) -> Option<u64> {
    super::super::term_operations::written_uint64_constant(MachineOperandView::Shared(root))
}

fn literal(root: &KernelTerm) -> Option<u64> {
    match MachineOperandView::Shared(root).written_literal_bits() {
        Some((MachineIntegerType::UInt64, bits)) => Some(bits as u64),
        _ => None,
    }
}

fn children(op: MachineBinaryOp, root: &KernelTerm) -> Option<&[KernelTerm; 2]> {
    match root.node() {
        KernelTermNode::MachineBinary {
            operator,
            format: MachineIntegerType::UInt64,
            arguments,
        } if *operator == op => Some(arguments),
        _ => None,
    }
}

fn symbolic_and_constant([left, right]: &[KernelTerm; 2]) -> Option<(&KernelTerm, u64)> {
    match (constant(left), constant(right)) {
        (None, Some(bits)) => Some((left, bits)),
        (Some(bits), None) => Some((right, bits)),
        _ => None,
    }
}

/// Specification arithmetic only computes a pair of written literals.
pub(super) fn logical_binary(
    op: MachineBinaryOp,
    left: KernelTerm,
    right: KernelTerm,
) -> KernelTerm {
    let literal = |root: &KernelTerm| {
        matches!(
            MachineOperandView::Shared(root).written_literal_bits(),
            Some((
                MachineIntegerType::Int32
                    | MachineIntegerType::UInt32
                    | MachineIntegerType::Int64
                    | MachineIntegerType::UInt64,
                _
            ))
        )
    };
    if literal(&left) && literal(&right) {
        binary(op, left, right)
    } else {
        KernelTerm::machine_binary_shared(MachineIntegerType::UInt64, op, [left, right])
    }
}

/// The written UInt64 reductions operate on typed producers. The caller
/// supplies the existing execution guards for division and shifting.
pub(super) fn binary(op: MachineBinaryOp, left: KernelTerm, right: KernelTerm) -> KernelTerm {
    use MachineBinaryOp as Op;
    let format = MachineIntegerType::UInt64;
    let word = |bits: u64| KernelTerm::machine_word(format, bits.into());
    let a = constant(&left);
    let b = if op.is_shift() {
        MachineOperandView::Shared(&right)
            .written_literal()
            .and_then(|count| count.shift_count())
            .map(u64::from)
    } else {
        constant(&right)
    };

    match op {
        Op::Add | Op::Subtract => {
            if op == Op::Add && literal(&left) == Some(0) {
                return right;
            }
            if literal(&right) == Some(0) {
                return left;
            }
            let inverse = if op == Op::Add { Op::Subtract } else { Op::Add };
            if let Some([inner, amount]) = children(inverse, &left)
                && let Some(taken) = literal(&right)
                && literal(amount) == Some(taken)
            {
                return inner.clone();
            }
            if op == Op::Subtract
                && left.is_machine_variable()
                && right.is_machine_variable()
                && MachineOperandView::Shared(&left).variable()
                    == MachineOperandView::Shared(&right).variable()
            {
                return word(0);
            }
        }
        Op::Multiply => match (a, b) {
            (_, Some(1)) => return left,
            (Some(1), _) => return right,
            (_, Some(0)) | (Some(0), _) => return word(0),
            _ => {}
        },
        Op::BitwiseAnd => {
            if let Some(mask) = b
                && let Some((value, bits)) = children(op, &left).and_then(symbolic_and_constant)
            {
                return binary(op, value.clone(), word(bits & mask));
            }
            if a == Some(0) || b == Some(0) {
                return word(0);
            }
            if let Some(mask) = b
                && let Some((value, bits)) =
                    children(Op::BitwiseOr, &left).and_then(symbolic_and_constant)
            {
                return binary(
                    Op::BitwiseOr,
                    binary(op, value.clone(), word(mask)),
                    word(bits & mask),
                );
            }
        }
        Op::BitwiseOr => {
            if let Some(bits) = b
                && let Some([left, right]) = children(Op::BitwiseAnd, &left)
                && let Some(mask) = constant(left).or_else(|| constant(right))
                && mask & !bits == 0
            {
                return word(bits);
            }
            if a == Some(0) {
                return right;
            }
            if b == Some(0) {
                return left;
            }
        }
        _ => {}
    }
    if let (Some(a), Some(b)) = (a, b) {
        if let Some(bits) = op.evaluate_uint64(a, b) {
            return word(bits);
        }
        if !op.is_shift() {
            return KernelTerm::machine_binary_shared(format, op, [word(a), word(b)]);
        }
    }
    KernelTerm::machine_binary_shared(format, op, [left, right])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::VerificationSession;

    #[derive(Default)]
    struct HashWrites(Vec<Vec<u8>>);

    impl Hasher for HashWrites {
        fn write(&mut self, bytes: &[u8]) {
            self.0.push(bytes.to_vec());
        }

        fn finish(&self) -> u64 {
            0
        }
    }

    fn hash_writes(value: &impl Hash) -> Vec<Vec<u8>> {
        let mut writes = HashWrites::default();
        value.hash(&mut writes);
        writes.0
    }

    const FORMAT: MachineIntegerType = MachineIntegerType::UInt64;
    const OPS: [MachineBinaryOp; 10] = [
        MachineBinaryOp::Add,
        MachineBinaryOp::Subtract,
        MachineBinaryOp::Multiply,
        MachineBinaryOp::Divide,
        MachineBinaryOp::Remainder,
        MachineBinaryOp::ShiftLeft,
        MachineBinaryOp::ShiftRight,
        MachineBinaryOp::BitwiseAnd,
        MachineBinaryOp::BitwiseOr,
        MachineBinaryOp::BitwiseXor,
    ];

    fn variable(id: u64) -> KernelTerm {
        KernelTerm::variable(KernelType::Program(ProgramType::UInt64), Variable(id))
    }

    #[test]
    fn retained_operator_keys_match_native_with_ordered_children_and_carriers() {
        let _session = VerificationSession::enter();
        let state = ExecutionState::new().begin_function_entry_memory();
        let point = state.program_point();
        let address = Address::symbolic(Variable(998_451));
        let kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
        let read = |point| {
            KernelTerm::from_owned_machine_read(
                FORMAT,
                WrittenMachineRead::named(point, address.clone().into(), kind),
            )
        };
        let exact = read(point.clone().for_exact_read());
        let indexed = read(point.for_indexed_cell_read());
        let rhs = KernelTerm::machine_word(MachineIntegerType::Int32, 17);
        let mut cases = Vec::new();
        for operator in OPS {
            for first in [exact.clone(), indexed.clone()] {
                cases.push(KernelTerm::machine_binary_shared(
                    FORMAT,
                    operator,
                    [first.clone(), rhs.clone()],
                ));
                cases.push(KernelTerm::machine_binary_shared(
                    FORMAT,
                    operator,
                    [rhs.clone(), first],
                ));
            }
        }
        for first in [exact.clone(), indexed.clone()] {
            let divide = KernelTerm::machine_binary_shared_as(
                FORMAT,
                MachineIntegerType::Int64,
                MachineBinaryOp::Divide,
                [
                    first,
                    KernelTerm::machine_word(MachineIntegerType::Int64, 7),
                ],
            );
            cases.push(divide.clone());
            cases.push(KernelTerm::machine_unary_shared(
                FORMAT,
                MachineUnaryOp::BitwiseNot,
                divide,
            ));
        }
        let native = cases
            .iter()
            .map(|root| root.written_operator().unwrap())
            .collect::<Vec<_>>();
        let exports = KernelTermExport::machine_export_count();
        let retained = cases
            .iter()
            .map(|root| RetainedUInt64::from_written_operator(root.clone()).unwrap())
            .collect::<Vec<_>>();
        for (i, left) in retained.iter().enumerate() {
            assert_eq!(hash_writes(left), hash_writes(&native[i]));
            for (j, right) in retained.iter().enumerate() {
                assert_eq!(left == right, native[i] == native[j]);
                assert_eq!(left.cmp(right), native[i].cmp(&native[j]));
            }
            assert!(left.clone().into_operator_root().id() == cases[i].id());
        }
        assert_eq!(retained[0], retained[2]);
        let [written_exact, written_indexed] =
            [&retained[0], &retained[2]].map(|word| word.clone().into_operator_root());
        let [select_exact, select_indexed] = [&written_exact, &written_indexed].map(|root| {
            let (_, _, [left, _]) = MachineOperandView::Shared(root).binary().unwrap();
            left.written_read_parts().unwrap().0.is_exact_read()
        });
        assert!(select_exact);
        assert!(!select_indexed);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_operator_admission_refuses_unowned_reads_and_pointer_addresses() {
        let _session = VerificationSession::enter();
        let state = ExecutionState::new().begin_function_entry_memory();
        let point = state.program_point().for_indexed_cell_read();
        let cell = Address::symbolic(Variable(998_452));
        let kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
        let unowned = KernelMemoryRead::at(point, &cell).scalar_operand(FORMAT, kind);
        let address = KernelTerm::integer_pointer_word(&cell);
        let operation =
            |root| KernelTerm::machine_unary_shared(FORMAT, MachineUnaryOp::BitwiseNot, root);
        let exports = KernelTermExport::machine_export_count();
        assert!(RetainedUInt64::from_written_operator(operation(unowned.clone())).is_err());
        assert!(RetainedUInt64::from_written_operator(operation(address)).is_err());
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        let _ = KernelTermExport::machine(&unowned).unwrap();
        let exports = KernelTermExport::machine_export_count();
        assert!(RetainedUInt64::from_written_operator(operation(unowned)).is_err());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_operator_logical_results_keep_symbolic_spelling() {
        let _session = VerificationSession::enter();
        for op in OPS {
            for left in [variable(998_454), KernelTerm::machine_word(FORMAT, 13)] {
                for bits in [0, 1, 64] {
                    let right = KernelTerm::machine_word(FORMAT, bits);
                    let [old_left, old_right] =
                        [&left, &right].map(|root| KernelTermExport::machine(root).unwrap());
                    let native =
                        OldMachineTerm::logical_machine_binary(FORMAT, op, old_left, old_right);
                    let exports = KernelTermExport::machine_export_count();
                    let result = RetainedUInt64::from_operator_result(left.clone())
                        .unwrap()
                        .operator_logical_binary(op, right)
                        .unwrap()
                        .into_operator_root();
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                    assert_eq!(KernelTermExport::machine(&result).unwrap(), native);
                }
            }
        }
    }

    #[test]
    fn retained_operator_results_keep_native_reductions_and_invalid_literals() {
        let _session = VerificationSession::enter();
        let x = variable(998_453);
        let word = |bits| KernelTerm::machine_word(FORMAT, bits);
        for op in OPS {
            for (left, right) in [
                (x.clone(), word(0)),
                (word(54), word(0)),
                (word(54), word(64)),
                (word(54), word(7)),
                (
                    x.clone(),
                    KernelTerm::machine_word(MachineIntegerType::Int32, 3),
                ),
            ] {
                let [old_left, old_right] =
                    [&left, &right].map(|root| KernelTermExport::machine(root).unwrap());
                let native = OldMachineTerm::machine_binary(FORMAT, op, old_left, old_right);
                let exports = KernelTermExport::machine_export_count();
                let retained = RetainedUInt64::from_operator_result(left)
                    .unwrap()
                    .operator_binary(op, right)
                    .unwrap()
                    .into_operator_root();
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert_eq!(KernelTermExport::machine(&retained).unwrap(), native);
            }
        }
        let native = OldMachineTerm::uint64_bitwise_not(KernelTermExport::machine(&x).unwrap());
        let exports = KernelTermExport::machine_export_count();
        let complement = RetainedUInt64::from_operator_result(x)
            .unwrap()
            .operator_complement()
            .unwrap()
            .into_operator_root();
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelTermExport::machine(&complement).unwrap(), native);
    }
}
