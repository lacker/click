//! Borrowed nodes for the bounded tagged-address certificate evaluator.
use super::*;
use crate::kernel::MachineOperandView as View;

#[derive(Clone, Copy)]
pub(super) struct Word<'a>(pub(super) View<'a>);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Key {
    Native(usize),
    Shared(u64),
}
pub(super) enum Node<'a> {
    IntegerAddress(&'a Address),
    Binary {
        format: MachineIntegerType,
        op: MachineBinaryOp,
        left: Word<'a>,
        right: Word<'a>,
    },
    Other,
}
impl<'a> Word<'a> {
    pub(super) fn key(self) -> Key {
        match self.0 {
            View::Old(value) => Key::Native(value as *const _ as usize),
            View::Shared(root) => Key::Shared(root.id()),
        }
    }
    pub(super) fn node(self) -> Node<'a> {
        if let Some((format, op, [left, right])) = self.0.binary() {
            return Node::Binary {
                format,
                op,
                left: Word(left),
                right: Word(right),
            };
        }
        if let Some(pointer) = self.0.written_integer_address() {
            return Node::IntegerAddress(pointer);
        }
        Node::Other
    }
    pub(super) fn uint64_as_const(self) -> Option<u64> {
        self.0.uint64_constant()
    }
}
impl<'a> From<&'a OldMachineTerm> for Word<'a> {
    fn from(value: &'a OldMachineTerm) -> Self {
        Self(View::Old(value))
    }
}

pub(super) fn equal(left: Word<'_>, right: Word<'_>) -> bool {
    operand_identity::equal(left.0, right.0)
}
pub(super) fn charge(word: Word<'_>) -> bool {
    pointer_index_payload(word.0).is_some_and(charge_payload)
}

#[derive(Hash)]
enum HashKind {
    Literal,
    SharedLiteral,
    Variable,
    Read,
    Address,
    Binary,
}

fn hash_leaf(view: View<'_>) -> Option<u64> {
    use crate::kernel::KernelTermNode;
    let mut hash = DefaultHasher::new();
    match view {
        View::Shared(root) => match root.node() {
            KernelTermNode::MemoryLoad { .. } => {
                let Some((point, address, kind)) = view.borrowed_written_read_parts() else {
                    // Inline observation blocks need their written identity.
                    return hash_leaf(View::Old(root.machine_read_leaf()?));
                };
                HashKind::Read.hash(&mut hash);
                // The arena id without its token, a process-wide
                // allocation counter, so the hash is the same whichever
                // sessions ran before.
                point.seen_memory().arena_id().1.hash(&mut hash);
                kind.hash(&mut hash);
                pointer_identity_hash(address)?.hash(&mut hash);
            }
            KernelTermNode::IntegerAddress { .. } => {
                HashKind::Address.hash(&mut hash);
                pointer_identity_hash(view.written_integer_address()?)?.hash(&mut hash);
            }
            KernelTermNode::Variable(variable) => {
                HashKind::Variable.hash(&mut hash);
                variable.hash(&mut hash);
            }
            KernelTermNode::MachineLiteral(_) => hash_literal(view, HashKind::Literal, &mut hash)?,
            _ => return hash_leaf(View::Old(root.retained_machine_input()?)),
        },
        View::Old(word) => match word {
            OldMachineTerm::MemoryLoad(point, address, kind) => {
                HashKind::Read.hash(&mut hash);
                // The arena id without its token, a process-wide
                // allocation counter, so the hash is the same whichever
                // sessions ran before.
                point.seen_memory().arena_id().1.hash(&mut hash);
                kind.hash(&mut hash);
                pointer_identity_hash(address)?.hash(&mut hash);
            }
            OldMachineTerm::IntegerAddress(address, _) => {
                HashKind::Address.hash(&mut hash);
                pointer_identity_hash(address)?.hash(&mut hash);
            }
            OldMachineTerm::RetainedVariable(variable) => {
                HashKind::Variable.hash(&mut hash);
                variable.variable().hash(&mut hash);
            }
            OldMachineTerm::RetainedLiteral(_) => hash_literal(view, HashKind::Literal, &mut hash)?,
            OldMachineTerm::SharedLeaf(_) => {
                hash_literal(view, HashKind::SharedLiteral, &mut hash)?
            }
            _ => return None,
        },
    }
    Some(hash.finish())
}

fn hash_literal(view: View<'_>, kind: HashKind, hash: &mut DefaultHasher) -> Option<()> {
    let (format, bits) = view.written_literal_bits()?;
    kind.hash(hash);
    format.hash(hash);
    match format {
        MachineIntegerType::Int32 | MachineIntegerType::UInt32 => constant_u32(bits).hash(hash),
        MachineIntegerType::Int64 => constant_i64(bits).hash(hash),
        MachineIntegerType::UInt64 => constant_u64(bits).hash(hash),
        _ => return None,
    }
    Some(())
}

// Hashes only filter candidates; the bounded equality check establishes
// identity. Immediate node IDs memoize shared prefixes without charging the
// pointer-index walk twice when its occurrence budget was paid on entry.
pub(super) fn hashes(roots: &[Word<'_>]) -> Option<HashMap<Key, u64>> {
    hash_words(roots, true)
}

pub(super) fn hash_index(root: Word<'_>) -> Option<u64> {
    hash_words(&[root], false)?.get(&root.key()).copied()
}

fn hash_words(roots: &[Word<'_>], charge: bool) -> Option<HashMap<Key, u64>> {
    let mut pending = roots.iter().map(|root| (*root, false)).collect::<Vec<_>>();
    let mut values: HashMap<Key, u64> = HashMap::new();
    while let Some((word, finish)) = pending.pop() {
        if values.contains_key(&word.key()) {
            continue;
        }
        if charge && crate::instrumentation::deadline_exceeded_with_work(1) {
            return None;
        }
        if let Some((format, op, [left, right])) = word.0.binary() {
            if !matches!(
                (format, op),
                (
                    MachineIntegerType::Int32 | MachineIntegerType::UInt64,
                    MachineBinaryOp::Add
                        | MachineBinaryOp::Subtract
                        | MachineBinaryOp::BitwiseAnd
                        | MachineBinaryOp::BitwiseOr
                )
            ) {
                return None;
            }
            let (left, right) = (Word(left), Word(right));
            if !finish {
                pending.extend([(word, true), (right, false), (left, false)]);
                continue;
            }
            let mut hash = DefaultHasher::new();
            HashKind::Binary.hash(&mut hash);
            (format, op).hash(&mut hash);
            values.get(&left.key())?.hash(&mut hash);
            values.get(&right.key())?.hash(&mut hash);
            values.insert(word.key(), hash.finish());
        } else {
            values.insert(word.key(), hash_leaf(word.0)?);
        }
    }
    Some(values)
}

pub(super) fn constants(roots: &[Word<'_>]) -> HashMap<Key, Option<u64>> {
    let mut pending = roots.iter().map(|root| (*root, false)).collect::<Vec<_>>();
    let mut values = HashMap::new();
    while let Some((word, finish)) = pending.pop() {
        if values.contains_key(&word.key()) {
            continue;
        }
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return HashMap::new();
        }
        let value = if let Some(value) = word.uint64_as_const() {
            Some(value)
        } else if let Some((MachineIntegerType::UInt64, op, [left, right])) = word.0.binary() {
            let (left, right) = (Word(left), Word(right));
            if !finish {
                pending.extend([(word, true), (right, false), (left, false)]);
                continue;
            }
            values
                .get(&left.key())
                .copied()
                .flatten()
                .zip(values.get(&right.key()).copied().flatten())
                .and_then(|(left, right): (u64, u64)| {
                    use MachineBinaryOp::*;
                    match op {
                        Add => Some(left.wrapping_add(right)),
                        Subtract => Some(left.wrapping_sub(right)),
                        Multiply => Some(left.wrapping_mul(right)),
                        Divide if right != 0 => Some(left / right),
                        Remainder if right != 0 => Some(left % right),
                        ShiftLeft if right < 64 => Some(left.wrapping_shl(right as u32)),
                        ShiftRight if right < 64 => Some(left >> right),
                        BitwiseAnd => Some(left & right),
                        BitwiseOr => Some(left | right),
                        BitwiseXor => Some(left ^ right),
                        _ => None,
                    }
                })
        } else if let Some((MachineIntegerType::UInt64, MachineUnaryOp::BitwiseNot, operand)) =
            word.0.unary()
        {
            let operand = Word(operand);
            if !finish {
                pending.extend([(word, true), (operand, false)]);
                continue;
            }
            values
                .get(&operand.key())
                .copied()
                .flatten()
                .map(|value: u64| !value)
        } else if let Some((encoding, _, _, operand)) = word.0.cast() {
            use MachineCastSpelling::*;
            if matches!(encoding, UInt64From32 | UInt64FromInt32 | UInt64FromInt64) {
                let direct = match encoding {
                    UInt64From32 => operand.word32_constant().map(u64::from),
                    UInt64FromInt32 => operand.word32_constant().map(|v| v as i32 as i64 as u64),
                    UInt64FromInt64 => operand.int64_constant().map(|v| v as u64),
                    _ => None,
                };
                if direct.is_some() {
                    direct
                } else {
                    let operand = Word(operand);
                    if !finish {
                        pending.extend([(word, true), (operand, false)]);
                        continue;
                    }
                    values.get(&operand.key()).copied().flatten()
                }
            } else {
                None
            }
        } else {
            None
        };
        values.insert(word.key(), value);
    }
    values
}

impl std::fmt::Debug for Word<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.key().fmt(f)
    }
}
