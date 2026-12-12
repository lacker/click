//! Borrow the structural identity of a written predicate operand.
use super::exact_key::{ExactWrittenKey, owned_atom_from_root};
use super::*;
use crate::kernel::execution_value::storage_keys::{ScalarAtom, ScalarStorageKey};
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};

#[derive(Clone, Copy)]
pub(in crate::kernel) enum PredicateWord<'a> {
    Native(&'a OldMachineTerm),
    Arithmetic(&'a KernelTerm),
    Match(&'a KernelTerm),
    Fold(&'a KernelTerm),
    Count(&'a SharedPureApplication),
    Root(&'a KernelTerm),
}

impl<'a> PredicateWord<'a> {
    /// The word a predicate operand orders and hashes as: a written word as
    /// itself, a typed root through its retained producer shape.
    pub(in crate::kernel) fn from_operand(operand: MachineOperandView<'a>) -> Self {
        match operand {
            MachineOperandView::Old(word) => Self::Native(word),
            MachineOperandView::Shared(root) => {
                Self::from_predicate_view(operand).unwrap_or(Self::Root(root))
            }
        }
    }

    pub(in crate::kernel) fn from_view(view: MachineOperandView<'a>) -> Option<Self> {
        let MachineOperandView::Shared(root) = view else {
            return None;
        };
        matches!(
            root.node(),
            KernelTermNode::MachineBinary { .. } | KernelTermNode::MachineUnary { .. }
        )
        .then_some(Self::Arithmetic(root))
    }

    pub(in crate::kernel) fn from_predicate_view(view: MachineOperandView<'a>) -> Option<Self> {
        if let MachineOperandView::Shared(root) = view {
            match root.node() {
                KernelTermNode::ApplicationCount(count) => {
                    return Some(Self::Count(&count.application));
                }
                KernelTermNode::Fold(_) => return Some(Self::Fold(root)),
                KernelTermNode::Match(_) => return Some(Self::Match(root)),
                KernelTermNode::MachineBinary { .. } | KernelTermNode::MachineUnary { .. }
                    if root.has_machine_folds() =>
                {
                    return Some(Self::Arithmetic(root));
                }
                node => {
                    if node.exact_written_call_key().is_some()
                        || crate::kernel::machine_integer::comparison::is_promotion_atom(root)
                    {
                        return Some(Self::Root(root));
                    }
                    match node.written_word_slot() {
                        Some(WrittenWordSlot::Count(application, _)) => {
                            return Some(Self::Count(application));
                        }
                        Some(WrittenWordSlot::Compound(compound))
                            if matches!(
                                compound.parts().first(),
                                Some(WrittenCompoundPart::Match(..))
                            ) =>
                        {
                            return Some(Self::Match(root));
                        }
                        _ => {}
                    }
                }
            }
        }
        Self::from_view(view)
    }

    pub(in crate::kernel) fn from_slot(slot: &'a WrittenWordSlot) -> Option<Self> {
        let WrittenWordSlot::Produced(producer) = slot else {
            return None;
        };
        Self::from_view(MachineOperandView::Shared(producer.root()?))
    }

    fn exact_written_key(self) -> Option<ExactWrittenKey<'a>> {
        match self {
            Self::Native(word) => ExactWrittenKey::from_native(word),
            Self::Root(root) if matches!(root.node(), KernelTermNode::WrittenMachine(_)) => root
                .node()
                .exact_written_call_key()
                .or_else(|| ExactWrittenKey::from_slot(root.node().written_word_slot()?)),
            // An owned read in either form keys by its selected read.
            Self::Root(root) if matches!(root.node(), KernelTermNode::MemoryLoad { .. }) => {
                owned_atom_from_root(root).or_else(|| Self::exported_read_key(root))
            }
            // The single identity of a promotion in both forms: a typed cast
            // root and its written cast word project to one exact cast key,
            // each from its own fields, so they order and hash alike by
            // construction. Once the Native promotion path is removed, the
            // Native-side projection goes with it.
            Self::Root(root) if Self::is_cast_of_variable(root) => owned_atom_from_root(root),
            // A literal, a variable, and a cast chain over a read export as
            // themselves: their written word is the leaf or cast of the read.
            Self::Root(root) if Self::is_exact_leaf_chain(root) => owned_atom_from_root(root),
            _ => None,
        }
    }

    /// The read a typed read root's written word names: the registered read
    /// of its descriptor at its load kind, whatever integer type the root
    /// reads it at. A `uint32` read of an `int32` cell writes the `int32`
    /// read, so it keys as that read without exporting. A descriptor whose
    /// load was never registered as a read site has no key here.
    fn exported_read_key(root: &KernelTerm) -> Option<ExactWrittenKey<'a>> {
        let KernelTermNode::MemoryLoad {
            point,
            address,
            kind,
            ..
        } = root.node()
        else {
            return None;
        };
        let read = crate::kernel::WrittenMachineRead::from_descriptor(point, address, *kind)?;
        if !read.is_read_site() {
            return None;
        }
        let (load, kind) = read.borrowed_identity();
        Some(ExactWrittenKey::Read(load.clone(), kind))
    }

    /// A root whose written word is its exact key's word, so it orders and
    /// hashes without export: a literal, a machine variable, a read, or a
    /// cast chain over a variable or a read. A cast of a literal is not one:
    /// its written word may fold to the converted literal.
    pub(in crate::kernel) fn is_exact_leaf_chain(root: &KernelTerm) -> bool {
        let (mut leaf, mut cast) = (root, false);
        while let KernelTermNode::MachineCast { operand, .. } = leaf.node() {
            (leaf, cast) = (operand, true);
        }
        match leaf.node() {
            KernelTermNode::MachineLiteral(_) => !cast,
            KernelTermNode::Variable(_) => leaf.is_machine_variable(),
            KernelTermNode::MemoryLoad { .. } => true,
            _ => false,
        }
    }

    /// A cast chain over a variable: a promotion, or a promotion's operand
    /// once a 32-bit equality reads it through its sign cast.
    fn is_cast_of_variable(mut root: &KernelTerm) -> bool {
        let mut casts = 0;
        while let KernelTermNode::MachineCast { operand, .. } = root.node() {
            casts += 1;
            root = operand;
        }
        casts > 0 && matches!(root.node(), KernelTermNode::Variable(_))
    }

    /// The rank the derived order of this word's written form reads first.
    fn variant_rank(self) -> Option<isize> {
        Some(match self {
            Self::Native(word) => word.variant_rank(),
            Self::Arithmetic(root) => match root.node() {
                KernelTermNode::MachineBinary { .. } => 2,
                _ => 3,
            },
            Self::Fold(_) => 5,
            Self::Match(_) => 8,
            Self::Count(_) => 19,
            Self::Root(_) => self.exact_written_key()?.rank(),
        })
    }

    /// A root with an exact written key orders before or after a word of
    /// another variant by rank alone, as the derived order of its written
    /// word does: an exact key's rank is its written word's variant rank.
    fn promotion_rank_order(root: &'a KernelTerm, other: Self) -> Option<Ordering> {
        let rank = Self::Root(root).variant_rank()?;
        let other = other.variant_rank()?;
        (rank != other).then(|| rank.cmp(&other))
    }

    /// Order two operator roots as their written words order: a binary by
    /// operator, format and its operands as stored binary operands, before
    /// any unary, and two unaries by storage key.
    fn compare_arithmetic(left: &KernelTerm, right: &KernelTerm) -> Ordering {
        match (left.node(), right.node()) {
            (
                KernelTermNode::MachineBinary {
                    operator,
                    format,
                    arguments: [a, b],
                },
                KernelTermNode::MachineBinary {
                    operator: op,
                    format: ty,
                    arguments: [c, d],
                },
            ) => (operator, format)
                .cmp(&(op, ty))
                .then_with(|| StoredBinaryOperand::compare_roots(a, c))
                .then_with(|| StoredBinaryOperand::compare_roots(b, d)),
            (KernelTermNode::MachineBinary { .. }, _) => Ordering::Less,
            (_, KernelTermNode::MachineBinary { .. }) => Ordering::Greater,
            _ => left.scalar_storage_key().cmp(&right.scalar_storage_key()),
        }
    }

    fn compare_native(root: &KernelTerm, other: &OldMachineTerm) -> Ordering {
        match other {
            OldMachineTerm::RetainedLiteral(_) | OldMachineTerm::RetainedVariable(_) => {
                Ordering::Greater
            }
            OldMachineTerm::RetainedBinary {
                op,
                format,
                left,
                right,
            } => {
                let KernelTermNode::MachineBinary {
                    operator,
                    format: ty,
                    arguments: [a, b],
                } = root.node()
                else {
                    return Ordering::Greater;
                };
                (operator, ty)
                    .cmp(&(op, format))
                    .then_with(|| StoredBinaryOperand::compare_roots(a, left.root()))
                    .then_with(|| StoredBinaryOperand::compare_roots(b, right.root()))
            }
            OldMachineTerm::RetainedUnary(unary) => {
                root.scalar_storage_key().cmp(unary.storage_key())
            }
            _ => Ordering::Less,
        }
    }

    fn compare_fold_native(root: &KernelTerm, other: &OldMachineTerm) -> Ordering {
        match other {
            OldMachineTerm::RangeFold { .. } => root
                .scalar_storage_key()
                .cmp(&ScalarStorageKey::native(other)),
            OldMachineTerm::RetainedLiteral(_)
            | OldMachineTerm::RetainedVariable(_)
            | OldMachineTerm::RetainedBinary { .. }
            | OldMachineTerm::RetainedUnary(_)
            | OldMachineTerm::If { .. } => Ordering::Greater,
            _ => Ordering::Less,
        }
    }

    fn compare_match_native(root: &KernelTerm, other: &OldMachineTerm) -> Ordering {
        match other {
            OldMachineTerm::AlgebraicMatch { .. } => root
                .scalar_storage_key()
                .cmp(&ScalarStorageKey::native(other)),
            OldMachineTerm::RetainedLiteral(_)
            | OldMachineTerm::RetainedVariable(_)
            | OldMachineTerm::RetainedBinary { .. }
            | OldMachineTerm::RetainedUnary(_)
            | OldMachineTerm::If { .. }
            | OldMachineTerm::RangeFold { .. }
            | OldMachineTerm::PureFunctionApplication { .. }
            | OldMachineTerm::ClickFunctionApplication { .. } => Ordering::Greater,
            _ => Ordering::Less,
        }
    }
}

impl PredicateWord<'_> {
    /// Equality decided without export: words whose comparison would reach
    /// the `Root` fallback, where neither exact keys nor promotion ranks
    /// decide, are not identical here.
    pub(in crate::kernel) fn same_without_export(self, other: Self) -> bool {
        !self.compares_by_export(other) && self == other
    }

    /// Whether comparing these two words reaches the `Root` fallback that
    /// exports a typed root.
    fn compares_by_export(self, other: Self) -> bool {
        match (self, other) {
            (Self::Root(left), Self::Root(right)) if left == right => false,
            (Self::Root(root), word) | (word, Self::Root(root)) => {
                !(Self::Root(root).exact_written_key().is_some()
                    && word.exact_written_key().is_some())
                    && Self::promotion_rank_order(root, word).is_none()
            }
            _ => false,
        }
    }
}

impl Ord for PredicateWord<'_> {
    fn cmp(&self, other: &Self) -> Ordering {
        match (*self, *other) {
            (Self::Native(a), Self::Native(b)) => a.cmp(b),
            (Self::Root(left), Self::Root(right)) if left == right => Ordering::Equal,
            (Self::Root(root), right) => {
                if let Some(left) = self.exact_written_key()
                    && let Some(right) = right.exact_written_key()
                {
                    return left.cmp(&right);
                }
                if let Some(order) = Self::promotion_rank_order(root, right) {
                    return order;
                }
                let word = MachineOperandView::Shared(root).written_predicate_operand();
                PredicateWord::Native(&word).cmp(&right)
            }
            (left, Self::Root(root)) => {
                if let Some(right) = other.exact_written_key()
                    && let Some(left) = left.exact_written_key()
                {
                    return left.cmp(&right);
                }
                if let Some(order) = Self::promotion_rank_order(root, left) {
                    return order.reverse();
                }
                let word = MachineOperandView::Shared(root).written_predicate_operand();
                left.cmp(&PredicateWord::Native(&word))
            }
            (Self::Count(a), Self::Count(b))
            | (Self::Count(a), Self::Native(OldMachineTerm::PureApplicationCount(b))) => a.cmp(b),
            (Self::Native(OldMachineTerm::PureApplicationCount(a)), Self::Count(b)) => a.cmp(b),
            (Self::Count(_), _) => Ordering::Greater,
            (_, Self::Count(_)) => Ordering::Less,
            (Self::Fold(a), Self::Fold(b)) if a == b => Ordering::Equal,
            (Self::Fold(a), Self::Fold(b)) => a.scalar_storage_key().cmp(&b.scalar_storage_key()),
            (Self::Fold(a), Self::Native(b)) => Self::compare_fold_native(a, b),
            (Self::Native(a), Self::Fold(b)) => Self::compare_fold_native(b, a).reverse(),
            (Self::Fold(_), Self::Match(_)) | (Self::Arithmetic(_), Self::Fold(_)) => {
                Ordering::Less
            }
            (Self::Match(_), Self::Fold(_)) | (Self::Fold(_), Self::Arithmetic(_)) => {
                Ordering::Greater
            }
            (Self::Match(a), Self::Match(b)) if a == b => Ordering::Equal,
            (Self::Match(a), Self::Match(b)) => a.scalar_storage_key().cmp(&b.scalar_storage_key()),
            (Self::Match(a), Self::Native(b)) => Self::compare_match_native(a, b),
            (Self::Native(a), Self::Match(b)) => Self::compare_match_native(b, a).reverse(),
            (Self::Match(_), Self::Arithmetic(_)) => Ordering::Greater,
            (Self::Arithmetic(_), Self::Match(_)) => Ordering::Less,
            (Self::Arithmetic(a), Self::Arithmetic(b)) if a == b => Ordering::Equal,
            (Self::Arithmetic(a), Self::Arithmetic(b)) => Self::compare_arithmetic(a, b),
            (Self::Arithmetic(a), Self::Native(b)) => Self::compare_native(a, b),
            (Self::Native(a), Self::Arithmetic(b)) => Self::compare_native(b, a).reverse(),
        }
    }
}
impl PartialOrd for PredicateWord<'_> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Eq for PredicateWord<'_> {}
impl PartialEq for PredicateWord<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Hash for PredicateWord<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match *self {
            Self::Count(application) => {
                19isize.hash(state);
                application.hash(state);
            }
            Self::Fold(root) => {
                5isize.hash(state);
                root.scalar_storage_key().hash(state);
            }
            Self::Native(word @ OldMachineTerm::RangeFold { .. }) => {
                5isize.hash(state);
                ScalarStorageKey::native(word).hash(state);
            }
            Self::Match(root) => {
                8isize.hash(state);
                root.scalar_storage_key().hash(state);
            }
            Self::Native(word @ OldMachineTerm::AlgebraicMatch { .. }) => {
                8isize.hash(state);
                ScalarStorageKey::native(word).hash(state);
            }
            Self::Native(word) => word.hash(state),
            Self::Root(root) => {
                let operand = MachineOperandView::Shared(root);
                if let Some(key) = self.exact_written_key() {
                    key.hash(state);
                } else if let Some(leaf) = operand.written_leaf() {
                    ScalarAtom::written(leaf).hash(state);
                } else if !root.hash_leaf_binary_as_word(state) {
                    let written = operand.written_predicate_operand();
                    PredicateWord::Native(&written).hash(state);
                }
            }

            Self::Arithmetic(root) => match root.node() {
                KernelTermNode::MachineBinary {
                    format,
                    operator,
                    arguments,
                } => {
                    2isize.hash(state);
                    operator.hash(state);
                    format.hash(state);
                    for child in arguments {
                        if let Some(leaf) = MachineOperandView::Shared(child).written_leaf() {
                            ScalarAtom::written(leaf).hash(state);
                        } else {
                            ScalarStorageKey::written_arithmetic_child(child)
                                .hash_word_operand(state);
                        }
                    }
                }
                KernelTermNode::MachineUnary { .. } => {
                    3isize.hash(state);
                    root.scalar_storage_key().hash(state);
                }
                _ => unreachable!("written arithmetic"),
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retained_predicate_arithmetic_matches_written_order_and_hash() {
        use MachineBinaryOp::{Add, Multiply, Subtract};
        use MachineIntegerType::{Int32, UInt32};
        use OldMachineTerm as Word;
        use std::hash::DefaultHasher;

        let binary = |op, format, left, right| Word::written_binary(format, op, left, right);
        let nested = || {
            binary(
                Multiply,
                Int32,
                Word::var(Variable(99171)),
                Word::constant(3),
            )
        };
        let samples = [
            binary(Add, Int32, nested(), Word::constant(1)),
            binary(Add, UInt32, nested(), Word::constant(1)),
            binary(Add, Int32, nested(), Word::constant(2)),
            binary(Subtract, Int32, nested(), Word::constant(1)),
            binary(
                Add,
                Int32,
                Word::written_unary(Int32, MachineUnaryOp::BitwiseNot, nested()),
                Word::constant(1),
            ),
        ];
        let roots = samples
            .each_ref()
            .map(|word| KernelTerm::written_machine_operand(Int32, word));
        let hash = |operand: PredicateWord<'_>| {
            let mut state = DefaultHasher::new();
            operand.hash(&mut state);
            state.finish()
        };
        for (i, sample) in samples.iter().enumerate() {
            let retained = PredicateWord::from_view(MachineOperandView::Shared(&roots[i]))
                .expect("retained arithmetic");
            assert_eq!(hash(retained), hash(PredicateWord::Native(sample)));
            for other in &samples {
                assert_eq!(
                    retained.cmp(&PredicateWord::Native(other)),
                    sample.cmp(other)
                );
            }
            let PredicateWord::Arithmetic(compound) = retained else {
                unreachable!()
            };
            assert!(!compound.has_cached_native_argument());
        }
    }

    /// An operator root over casts, nested operators and unaries orders and
    /// hashes as the written word it exports to, against written words and
    /// against the other typed roots.
    #[test]
    fn retained_arithmetic_over_compound_children_matches_written_order_and_hash() {
        use MachineBinaryOp::{Add, Multiply};
        use MachineIntegerType::{Int32, Int64};
        use MachineUnaryOp::BitwiseNot;
        use OldMachineTerm as Word;
        use std::hash::DefaultHasher;

        let _session = crate::kernel::VerificationSession::enter();
        let binary = |op, left, right| Word::written_binary(Int32, op, left, right);
        let x = || Word::var(Variable(99_272));
        let y = || Word::var(Variable(99_273));
        let narrow = |value: Word| Word::Cast {
            spelling: crate::kernel::MachineCastSpelling::Generic,
            from: Int64,
            to: Int32,
            value: Box::new(value),
        };
        let wide = || Word::var(Variable(99_274));
        let samples = [
            binary(Add, x(), Word::constant(1)),
            binary(Add, narrow(wide()), Word::constant(1)),
            binary(Add, narrow(wide()), x()),
            binary(Add, Word::constant(1), narrow(wide())),
            binary(Multiply, narrow(wide()), narrow(wide())),
            binary(Add, binary(Multiply, x(), y()), narrow(wide())),
            binary(Add, binary(Multiply, y(), x()), narrow(wide())),
            binary(Add, binary(Multiply, x(), y()), binary(Add, x(), y())),
            Word::written_unary(Int32, BitwiseNot, binary(Add, x(), y())),
            Word::written_unary(Int32, BitwiseNot, narrow(wide())),
            binary(
                Add,
                Word::written_unary(Int32, BitwiseNot, binary(Add, x(), y())),
                Word::constant(2),
            ),
        ];
        let roots = samples
            .each_ref()
            .map(|word| KernelTerm::written_machine_operand(Int32, word));
        let hash = |operand: PredicateWord<'_>| {
            let mut state = DefaultHasher::new();
            operand.hash(&mut state);
            state.finish()
        };
        let words = roots.each_ref().map(|root| {
            PredicateWord::from_view(MachineOperandView::Shared(root)).expect("arithmetic")
        });
        for (i, sample) in samples.iter().enumerate() {
            assert!(matches!(words[i], PredicateWord::Arithmetic(_)));
            assert_eq!(hash(words[i]), hash(PredicateWord::Native(sample)), "{i}");
            for (j, other) in samples.iter().enumerate() {
                assert_eq!(
                    words[i].cmp(&PredicateWord::Native(other)),
                    sample.cmp(other),
                    "{i} against written {j}"
                );
                assert_eq!(
                    words[i].cmp(&words[j]),
                    sample.cmp(other),
                    "{i} against {j}"
                );
            }
        }
        for (root, sample) in roots.iter().zip(&samples) {
            assert_eq!(
                &crate::kernel::KernelTermExport::machine(root).unwrap(),
                sample
            );
        }
    }
}

#[cfg(test)]
mod keyed_rank_tests {
    use super::*;
    use std::hash::DefaultHasher;

    /// A call root, keyed exactly, orders against an operator word of
    /// another variant by rank without exporting either, and every pair
    /// orders and hashes as the written words do.
    #[test]
    fn a_keyed_call_orders_against_operator_words_by_rank_without_export() {
        use MachineBinaryOp::Add;
        use MachineIntegerType::{Int32, Int64};
        use OldMachineTerm as Word;

        let _session = crate::kernel::VerificationSession::enter();
        let x = || Word::var(Variable(99_381));
        let wide = || Word::var(Variable(99_382));
        let narrow = || Word::Cast {
            spelling: crate::kernel::MachineCastSpelling::Generic,
            from: Int64,
            to: Int32,
            value: Box::new(wide()),
        };
        let call = |name: &str, arguments| Word::PureFunctionApplication {
            name: name.into(),
            arguments,
        };
        let binary = |left, right| Word::written_binary(Int32, Add, left, right);
        let samples = [
            call("keyed_rank_f", vec![x()]),
            call("keyed_rank_g", vec![x(), Word::constant(1)]),
            binary(narrow(), x()),
            binary(binary(x(), x()), narrow()),
            Word::written_unary(Int32, MachineUnaryOp::BitwiseNot, binary(narrow(), x())),
        ];
        let roots = samples
            .each_ref()
            .map(|word| KernelTerm::written_machine_operand(Int32, word));
        let words = roots.each_ref().map(|root| {
            PredicateWord::from_predicate_view(MachineOperandView::Shared(root)).expect("word")
        });
        assert!(matches!(words[0], PredicateWord::Root(_)));
        assert!(matches!(words[1], PredicateWord::Root(_)));
        let before = crate::omt_census::conversion_count();
        for call in &words[..2] {
            for operator in &words[2..] {
                let _ = call.cmp(operator);
                let _ = operator.cmp(call);
            }
        }
        assert_eq!(crate::omt_census::conversion_count(), before);
        let hash = |word: PredicateWord<'_>| {
            let mut state = DefaultHasher::new();
            word.hash(&mut state);
            state.finish()
        };
        for (i, sample) in samples.iter().enumerate() {
            assert_eq!(hash(words[i]), hash(PredicateWord::Native(sample)), "{i}");
            for (j, other) in samples.iter().enumerate() {
                assert_eq!(
                    words[i].cmp(&words[j]),
                    sample.cmp(other),
                    "{i} against {j}"
                );
                assert_eq!(
                    words[i].cmp(&PredicateWord::Native(other)),
                    sample.cmp(other),
                    "{i} against written {j}"
                );
            }
        }
    }
}

#[cfg(test)]
mod reinterpreted_read_tests {
    use super::*;
    use crate::kernel::{Address, LoadKind, VerificationSession};
    use std::hash::DefaultHasher;

    /// A `uint32` read of an `int32` cell keys as the `int32` read its
    /// written word names: it orders and hashes as that word against reads,
    /// variables and literals, with no conversion.
    #[test]
    fn a_reinterpreted_read_keys_as_the_read_it_writes() {
        use MachineIntegerType::UInt32;
        let _session = VerificationSession::enter();
        let state = crate::kernel::ExecutionState::new().begin_function_entry_memory();
        let point = state.program_point();
        let cells = [99_481, 99_482].map(|cell| Address::symbolic(Variable(cell)));
        let written = cells.each_ref().map(|cell| {
            OldMachineTerm::read_named(
                point.clone().for_exact_read(),
                cell.clone(),
                LoadKind::Int32,
            )
        });
        let views = cells.each_ref().map(|cell| {
            KernelTerm::scalar_read_descriptor(
                UInt32,
                &point.clone().for_exact_read(),
                cell,
                LoadKind::Int32,
            )
            .expect("uint32 read of an int32 cell")
        });
        assert!(
            views
                .iter()
                .all(|view| matches!(view.node(), KernelTermNode::MemoryLoad { .. }))
        );
        assert!(views.iter().all(|view| view.owned_integer_read().is_none()));
        let others = [
            written[0].clone(),
            written[1].clone(),
            OldMachineTerm::var(Variable(99_483)),
            OldMachineTerm::constant(5),
        ];
        let words = views
            .each_ref()
            .map(|view| PredicateWord::from_operand(MachineOperandView::Shared(view)));
        assert!(
            words
                .iter()
                .all(|word| matches!(word, PredicateWord::Root(_)))
        );
        let hash = |word: PredicateWord<'_>| {
            let mut state = DefaultHasher::new();
            word.hash(&mut state);
            state.finish()
        };
        let before = crate::omt_census::conversion_count();
        let orders = words.map(|word| {
            (
                hash(word),
                words.map(|other| word.cmp(&other)),
                others
                    .each_ref()
                    .map(|other| word.cmp(&PredicateWord::Native(other))),
            )
        });
        assert_eq!(crate::omt_census::conversion_count(), before);
        for (i, (hashed, against_views, against_words)) in orders.iter().enumerate() {
            let export = MachineOperandView::Shared(&views[i]).written_predicate_operand();
            assert_eq!(export.as_ref(), &written[i]);
            assert_eq!(*hashed, hash(PredicateWord::Native(&written[i])));
            for (j, order) in against_views.iter().enumerate() {
                assert_eq!(*order, written[i].cmp(&written[j]), "{i} against view {j}");
            }
            for (j, order) in against_words.iter().enumerate() {
                assert_eq!(*order, written[i].cmp(&others[j]), "{i} against word {j}");
            }
        }
    }
}

#[cfg(test)]
mod promotion_identity_tests {
    use super::*;
    use crate::kernel::{KernelTermExport, MachineCastSpelling, VerificationSession};
    use std::hash::DefaultHasher;

    /// A typed promotion root orders and hashes as the written cast word it
    /// exports to, against every other word, without exporting.
    #[test]
    fn a_typed_promotion_orders_and_hashes_as_its_written_cast() {
        use MachineIntegerType as Ty;
        let _session = VerificationSession::enter();
        let variable =
            |ty: Ty, id| KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(id));
        let cast = |encoding, source, destination, operand| {
            KernelTerm::machine_cast_shared(encoding, source, destination, operand)
        };
        let generic = MachineCastSpelling::Generic;
        let roots = [
            cast(
                generic,
                Ty::Int32,
                Ty::UInt32,
                variable(Ty::Int32, 1_041_000),
            ),
            cast(
                generic,
                Ty::UInt32,
                Ty::Int32,
                variable(Ty::UInt32, 1_041_000),
            ),
            cast(
                generic,
                Ty::UInt32,
                Ty::Int32,
                variable(Ty::UInt32, 1_041_001),
            ),
            cast(generic, Ty::Int8, Ty::Int32, variable(Ty::Int8, 1_041_002)),
            cast(
                generic,
                Ty::UInt16,
                Ty::UInt32,
                variable(Ty::UInt16, 1_041_002),
            ),
            cast(
                generic,
                Ty::UInt16,
                Ty::Int32,
                variable(Ty::UInt16, 1_041_003),
            ),
            cast(
                generic,
                Ty::UInt32,
                Ty::Int32,
                cast(
                    MachineCastSpelling::UInt32From64,
                    Ty::UInt64,
                    Ty::UInt32,
                    variable(Ty::UInt64, 1_041_004),
                ),
            ),
        ];
        assert!(
            roots
                .iter()
                .all(crate::kernel::machine_integer::comparison::is_promotion_atom)
        );
        let words = roots.each_ref().map(|root| {
            MachineOperandView::Shared(root)
                .written_predicate_operand()
                .into_owned()
        });
        let mut others = words.to_vec();
        others.extend([
            OldMachineTerm::var(Variable(1_041_000)),
            OldMachineTerm::var(Variable(1_041_005)),
            OldMachineTerm::constant(7),
            OldMachineTerm::written_binary(
                Ty::Int32,
                MachineBinaryOp::Add,
                OldMachineTerm::var(Variable(1_041_000)),
                OldMachineTerm::constant(1),
            ),
        ]);
        let hash = |word: PredicateWord<'_>| {
            let mut state = DefaultHasher::new();
            word.hash(&mut state);
            state.finish()
        };
        let exports = KernelTermExport::machine_export_count();
        for (root, word) in roots.iter().zip(&words) {
            let view = MachineOperandView::Shared(root);
            let typed = PredicateWord::from_predicate_view(view).expect("a promotion identity");
            assert!(matches!(typed, PredicateWord::Root(_)));
            assert_eq!(hash(typed), hash(PredicateWord::Native(word)));
            for other in &others {
                assert_eq!(typed.cmp(&PredicateWord::Native(other)), word.cmp(other));
                assert_eq!(PredicateWord::Native(other).cmp(&typed), other.cmp(word));
            }
            for (other_root, other_word) in roots.iter().zip(&words) {
                let other = PredicateWord::from_operand(MachineOperandView::Shared(other_root));
                assert_eq!(typed.cmp(&other), word.cmp(other_word));
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    /// The written variant rank is the discriminant the derived hash writes
    /// first, and words of different ranks order by rank.
    #[test]
    fn variant_rank_is_the_derived_discriminant() {
        use MachineIntegerType as Ty;
        let _session = VerificationSession::enter();
        let variable = OldMachineTerm::var(Variable(1_041_010));
        let OldMachineTerm::RetainedLiteral(leaf) = OldMachineTerm::constant(3) else {
            panic!("retained literal");
        };
        let samples = [
            OldMachineTerm::constant(3),
            variable.clone(),
            OldMachineTerm::written_binary(
                Ty::Int32,
                MachineBinaryOp::Add,
                variable.clone(),
                OldMachineTerm::constant(1),
            ),
            OldMachineTerm::written_unary(Ty::Int32, MachineUnaryOp::BitwiseNot, variable.clone()),
            OldMachineTerm::If {
                condition: StoredConditionTerm::variable(Variable(1_041_011)),
                then_term: Box::new(variable.clone()),
                else_term: Box::new(OldMachineTerm::constant(1)),
            },
            OldMachineTerm::machine_integer_cast(Ty::Int32, Ty::UInt32, variable.clone()),
            OldMachineTerm::SharedLeaf(leaf),
        ];
        #[derive(Default)]
        struct FirstWrite(Option<Vec<u8>>);
        impl Hasher for FirstWrite {
            fn write(&mut self, bytes: &[u8]) {
                self.0.get_or_insert_with(|| bytes.to_vec());
            }
            fn finish(&self) -> u64 {
                0
            }
        }
        for word in &samples {
            let mut first = FirstWrite::default();
            word.hash(&mut first);
            assert_eq!(first.0, Some(word.variant_rank().to_ne_bytes().to_vec()));
            for other in &samples {
                if word.variant_rank() != other.variant_rank() {
                    assert_eq!(
                        word.cmp(other),
                        word.variant_rank().cmp(&other.variant_rank())
                    );
                }
            }
        }
        assert_eq!(
            samples.each_ref().map(OldMachineTerm::variant_rank),
            [0, 1, 2, 3, 4, 12, 18]
        );
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../../scaling_tests/kernel/primitives/kernel_term/written_word/predicate.rs");
}
