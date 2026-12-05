//! Exact written serialization identity for reads and cast chains.
//! This key never decides which read or operand producer an operation uses.
use super::*;
use std::borrow::Cow;
use std::cmp::Ordering;

const READ_RANK: isize = 9;
const CAST_RANK: isize = 12;

#[derive(Clone, Debug)]
pub(in crate::kernel::primitives) enum ExactWrittenKey<'a> {
    Word(WrittenOperandLeaf),
    Read(Load, LoadKind),
    Cast(Cow<'a, ExactCastKey>),
}

#[derive(Clone, Debug)]
pub(in crate::kernel::primitives) struct ExactCastKey {
    casts: Box<[(MachineCastSpelling, MachineIntegerType, MachineIntegerType)]>,
    leaf: ExactLeaf,
}

#[derive(Clone, Debug)]
enum ExactLeaf {
    Word(WrittenOperandLeaf),
    Read(Load, LoadKind),
}

impl ExactLeaf {
    fn rank(&self) -> isize {
        match self {
            Self::Word(leaf) => written_leaf_rank(leaf),
            Self::Read(..) => READ_RANK,
        }
    }

    fn compare(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Word(left), Self::Word(right)) => left.cmp(right),
            (Self::Read(left, a), Self::Read(right, b)) => (left, a).cmp(&(right, b)),
            _ => self.rank().cmp(&other.rank()),
        }
    }

    fn hash(&self, state: &mut impl Hasher) {
        match self {
            Self::Word(leaf) => leaf.hash(state),
            Self::Read(load, kind) => hash_read(load, kind, state),
        }
    }

    fn from_native(word: &OldMachineTerm) -> Option<Self> {
        match word {
            OldMachineTerm::MemoryLoad(_, cell, kind) => {
                Some(Self::Read(cell.load().clone(), *kind))
            }
            word => WrittenOperandLeaf::from_word(word).map(Self::Word),
        }
    }
}

fn written_leaf_rank(leaf: &WrittenOperandLeaf) -> isize {
    match leaf {
        WrittenOperandLeaf::Literal(_) => 0,
        WrittenOperandLeaf::Variable(_) => 1,
        WrittenOperandLeaf::Shared(_) => 18,
    }
}

fn hash_read(load: &Load, kind: &LoadKind, state: &mut impl Hasher) {
    READ_RANK.hash(state);
    // ReadPoint has no hash writes. LoadCell delegates its traits to Load.
    load.hash(state);
    kind.hash(state);
}

impl ExactCastKey {
    pub(super) fn from_parts(parts: &[WrittenCompoundPart]) -> Option<Self> {
        let (terminal, chain) = parts.split_last()?;
        let leaf = match terminal {
            WrittenCompoundPart::Atom(leaf) => ExactLeaf::Word(leaf.clone()),
            WrittenCompoundPart::Leaf(WrittenWordSlot::Read(read, _)) => {
                let (load, kind) = read.identity();
                ExactLeaf::Read(load, kind)
            }
            _ => return None,
        };
        let casts = chain
            .iter()
            .map(|part| match part {
                WrittenCompoundPart::Cast(spelling, from, to) => Some((*spelling, *from, *to)),
                _ => None,
            })
            .collect::<Option<_>>()?;
        Some(Self { casts, leaf })
    }

    fn compare(&self, other: &Self) -> Ordering {
        for (left, right) in self.casts.iter().zip(&other.casts) {
            let order = left.0.cmp(&right.0);
            if !order.is_eq() {
                return order;
            }
        }
        match self.casts.len().cmp(&other.casts.len()) {
            Ordering::Less => self.leaf.rank().cmp(&CAST_RANK),
            Ordering::Greater => CAST_RANK.cmp(&other.leaf.rank()),
            Ordering::Equal => self.leaf.compare(&other.leaf).then_with(|| {
                // The written cast orders its child before its formats.
                let formats = |&(_, from, to)| (from, to);
                self.casts
                    .iter()
                    .rev()
                    .map(formats)
                    .cmp(other.casts.iter().rev().map(formats))
            }),
        }
    }

    fn hash(&self, state: &mut impl Hasher) {
        for (spelling, _, _) in &self.casts {
            CAST_RANK.hash(state);
            spelling.hash(state);
        }
        self.leaf.hash(state);
        for (_, from, to) in self.casts.iter().rev() {
            from.hash(state);
            to.hash(state);
        }
    }
}

impl<'a> ExactWrittenKey<'a> {
    pub(super) fn from_slot(slot: &'a WrittenWordSlot) -> Option<Self> {
        match slot {
            WrittenWordSlot::Read(read, _) => {
                let (load, kind) = read.identity();
                Some(Self::Read(load, kind))
            }
            WrittenWordSlot::Compound(compound) => compound
                .exact_cast_key()
                .map(|key| ExactWrittenKey::Cast(Cow::Borrowed(key))),
            _ => None,
        }
    }

    pub(super) fn from_native(mut word: &OldMachineTerm) -> Option<Self> {
        if let OldMachineTerm::MemoryLoad(_, cell, kind) = word {
            return Some(Self::Read(cell.load().clone(), *kind));
        }
        if !matches!(word, OldMachineTerm::Cast { .. }) {
            return WrittenOperandLeaf::from_word(word).map(Self::Word);
        }
        let mut casts = Vec::new();
        while let OldMachineTerm::Cast {
            spelling,
            value,
            from,
            to,
        } = word
        {
            casts.push((*spelling, *from, *to));
            word = value;
        }
        Some(Self::Cast(Cow::Owned(ExactCastKey {
            casts: casts.into_boxed_slice(),
            leaf: ExactLeaf::from_native(word)?,
        })))
    }
}

impl ExactWrittenKey<'_> {
    fn rank(&self) -> isize {
        match self {
            Self::Word(leaf) => written_leaf_rank(leaf),
            Self::Read(..) => READ_RANK,
            Self::Cast(_) => CAST_RANK,
        }
    }
}

impl Ord for ExactWrittenKey<'_> {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Read(left, a), Self::Read(right, b)) => (left, a).cmp(&(right, b)),
            (Self::Cast(left), Self::Cast(right)) => left.compare(right),
            (Self::Word(left), Self::Word(right)) => left.cmp(right),
            _ => self.rank().cmp(&other.rank()),
        }
    }
}

impl PartialOrd for ExactWrittenKey<'_> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Eq for ExactWrittenKey<'_> {}
impl PartialEq for ExactWrittenKey<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Hash for ExactWrittenKey<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self {
            Self::Word(leaf) => leaf.hash(state),
            Self::Read(load, kind) => hash_read(load, kind, state),
            Self::Cast(key) => key.hash(state),
        }
    }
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

    #[test]
    fn written_predicate_cast_and_read_keys_match_legacy_and_keep_producers_cold() {
        let _session = VerificationSession::enter();
        let literal = OldMachineTerm::constant(17);
        let OldMachineTerm::RetainedLiteral(leaf) = &literal else {
            panic!("retained literal");
        };
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let cell = Address::symbolic(Variable(997_552));
        let read = |point, cell, kind| OldMachineTerm::read_named(point, cell, kind);
        let cast = |spelling, value| OldMachineTerm::Cast {
            spelling,
            value: Box::new(value),
            from: MachineIntegerType::Int32,
            to: MachineIntegerType::Int64,
        };
        let generic = MachineCastSpelling::Generic;
        let words = [
            cast(generic, literal.clone()),
            cast(generic, OldMachineTerm::SharedLeaf(leaf.clone())),
            cast(
                generic,
                read(
                    point.clone().for_exact_read(),
                    cell.clone(),
                    LoadKind::Int32,
                ),
            ),
            cast(
                generic,
                read(
                    point.clone().for_indexed_cell_read(),
                    cell.clone(),
                    LoadKind::Int32,
                ),
            ),
            cast(
                generic,
                read(point.clone().for_exact_read(), cell, LoadKind::UInt32),
            ),
            cast(
                generic,
                read(
                    point.clone().for_exact_read(),
                    Address::symbolic(Variable(997_553)),
                    LoadKind::Int32,
                ),
            ),
            cast(MachineCastSpelling::Int64From32, literal),
            cast(
                generic,
                cast(generic, OldMachineTerm::var(Variable(997_554))),
            ),
            OldMachineTerm::Cast {
                spelling: generic,
                value: Box::new(OldMachineTerm::constant(17)),
                from: MachineIntegerType::UInt32,
                to: MachineIntegerType::Int64,
            },
            read(
                point.clone().for_exact_read(),
                Address::symbolic(Variable(997_552)),
                LoadKind::Int32,
            ),
            read(
                point.for_indexed_cell_read(),
                Address::symbolic(Variable(997_552)),
                LoadKind::Int32,
            ),
        ];
        let operands = words.clone().map(|word| {
            let format = MachineIntegerType::Int64;
            KernelTerm::owned_written_machine_operand(format, word)
        });
        let predicates = operands.each_ref().map(PredicateWord::Root);
        let native_leaves = [
            OldMachineTerm::constant(1),
            OldMachineTerm::var(Variable(997_556)),
            KernelTerm::thread_handle(ThreadHandleId(71))
                .retained_machine_leaf()
                .unwrap(),
        ];
        let keys = operands.each_ref().map(|root| {
            ExactWrittenKey::from_slot(root.node().written_word_slot().unwrap()).unwrap()
        });
        let exports = KernelTermExport::machine_export_count();
        assert_ne!(keys[0], keys[1]);
        let storage = |i: usize| {
            crate::kernel::execution_value::storage_keys::ScalarStorageKey::for_written_slot(
                operands[i].node().written_word_slot().unwrap(),
            )
        };
        assert_eq!(storage(0), storage(1));
        assert_eq!(storage(2), storage(3));
        assert_eq!(keys[2], keys[3]);
        assert_ne!(keys[2], keys[4]);
        assert_ne!(keys[2], keys[5]);
        for ((left, left_key), predicate) in words.iter().zip(&keys).zip(predicates) {
            assert_eq!(hash_writes(left), hash_writes(&predicate));
            assert_eq!(hash_writes(left), hash_writes(left_key));
            for leaf in &native_leaves {
                assert_eq!(predicate.cmp(&PredicateWord::Native(leaf)), left.cmp(leaf));
                assert_eq!(PredicateWord::Native(leaf).cmp(&predicate), leaf.cmp(left));
            }
            for ((right, right_key), other_predicate) in words.iter().zip(&keys).zip(predicates) {
                let expected = left.cmp(right);
                assert_eq!(predicate.cmp(&other_predicate), expected);
                assert_eq!(predicate.cmp(&PredicateWord::Native(right)), expected);
                assert_eq!(PredicateWord::Native(left).cmp(&other_predicate), expected);
                assert_eq!(left == right, left_key == right_key);
                assert_eq!(left.cmp(right), left_key.cmp(right_key));
            }
        }
        for (root, exact) in [(&operands[2], true), (&operands[3], false)] {
            let Some(WrittenWordSlot::Compound(compound)) = root.node().written_word_slot() else {
                panic!("cast slot");
            };
            let [
                _,
                WrittenCompoundPart::Leaf(WrittenWordSlot::Read(read, output)),
            ] = compound.parts()
            else {
                panic!("read cast");
            };
            assert_eq!(read.written_read_parts().0.is_exact_read(), exact);
            assert!(output.get().is_none());
            assert!(!compound.has_native_output());
        }
        for (root, exact) in [(&operands[9], true), (&operands[10], false)] {
            let Some(WrittenWordSlot::Read(read, output)) = root.node().written_word_slot() else {
                panic!("read slot");
            };
            assert_eq!(read.written_read_parts().0.is_exact_read(), exact);
            assert!(output.get().is_none());
        }
        assert_ne!(operands[2], operands[3]);
        assert_ne!(operands[9], operands[10]);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
    #[test]
    fn cast_key_stream_and_cache_scale_with_the_written_chain() {
        let _session = VerificationSession::enter();
        let leaf = OldMachineTerm::var(Variable(997_558));
        let leaf_writes = hash_writes(&leaf).len();
        for depth in [8, 64, 512] {
            let format = MachineIntegerType::Int64;
            let word = (0..depth).fold(leaf.clone(), |value, _| OldMachineTerm::Cast {
                spelling: MachineCastSpelling::Generic,
                value: Box::new(value),
                from: format,
                to: format,
            });
            let root = KernelTerm::owned_written_machine_operand(format, word);
            let Some(WrittenWordSlot::Compound(compound)) = root.node().written_word_slot() else {
                panic!("cast chain");
            };
            let key = compound.exact_cast_key().unwrap();
            assert!(std::ptr::eq(key, compound.exact_cast_key().unwrap()));
            assert_eq!(key.casts.len(), depth);
            assert_eq!(
                hash_writes(&PredicateWord::Root(&root)).len(),
                leaf_writes + 4 * depth
            );
            assert!(!compound.has_native_output());
        }
    }
}
