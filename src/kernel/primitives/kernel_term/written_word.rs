//! Written machine inputs whose argument formats need not be known.
use super::*;
use crate::kernel::execution_value::{WrittenLeafBinary, WrittenOperandLeaf};
use std::sync::OnceLock;

mod compound;
mod exact_call;
mod exact_key;
mod predicate;
use compound::WrittenCompound;
pub(crate) use compound::WrittenCompoundPart;
pub(in crate::kernel::primitives) use exact_key::ExactWrittenKey;
pub(super) use exact_key::owned_atom_from_root as exact_atom_from_root;
pub(in crate::kernel) use predicate::PredicateWord;

#[derive(Debug)]
pub(super) enum WrittenWordInput {
    Word(WrittenWordSlot),
    Call(WrittenWordCall),
}

/// A word-only call owns its name and ordered producers independently of its result format.
#[derive(Debug)]
pub(crate) struct WrittenWordCall {
    name: String,
    slots: Box<[WrittenWordSlot]>,
    native: OnceLock<OldMachineTerm>,
    exact_key: OnceLock<Option<exact_call::ExactCallKey>>,
}

impl WrittenWordCall {
    fn new(name: String, slots: impl IntoIterator<Item = WrittenWordSlot>) -> Self {
        Self {
            name,
            slots: slots.into_iter().collect(),
            native: OnceLock::new(),
            exact_key: OnceLock::new(),
        }
    }

    pub(in crate::kernel) fn parts(&self) -> (&str, &[WrittenWordSlot]) {
        (&self.name, &self.slots)
    }

    fn exact_key(&self) -> Option<&exact_call::ExactCallKey> {
        self.exact_key
            .get_or_init(|| exact_call::ExactCallKey::from_call(self))
            .as_ref()
    }

    #[cfg(test)]
    pub(crate) fn has_native_output(&self) -> bool {
        self.native.get().is_some()
    }

    fn word(&self) -> &OldMachineTerm {
        self.native
            .get_or_init(|| OldMachineTerm::PureFunctionApplication {
                name: self.name.clone(),
                arguments: self.slots.iter().map(|slot| slot.word().clone()).collect(),
            })
    }
}

/// A mixed call in an unsized word slot owns its selected arguments.
#[derive(Debug)]
pub(crate) struct WrittenMixedCall {
    name: String,
    slots: Box<[ApplicationSlot]>,
    native: OnceLock<OldMachineTerm>,
}

impl WrittenMixedCall {
    pub(in crate::kernel) fn parts(&self) -> (&str, &[ApplicationSlot]) {
        (&self.name, &self.slots)
    }

    pub(crate) fn name(&self) -> &str {
        &self.name
    }

    pub(crate) fn arity(&self) -> usize {
        self.slots.len()
    }

    pub(crate) fn argument(&self, index: usize, import: &mut KernelTermImport) -> KernelTerm {
        crate::instrumentation::record_deterministic_work(1);
        let slot = &self.slots[index];
        slot.retained_compound_machine_argument()
            .cloned()
            .unwrap_or_else(|| import.argument(slot.written()))
    }

    #[cfg(test)]
    pub(crate) fn has_native_output(&self) -> bool {
        self.native.get().is_some()
    }

    fn word(&self) -> &OldMachineTerm {
        self.native.get_or_init(|| {
            crate::instrumentation::record_deterministic_work(self.slots.len() + 1);
            OldMachineTerm::ClickFunctionApplication {
                name: self.name.clone(),
                arguments: self
                    .slots
                    .iter()
                    .map(|slot| slot.written().clone())
                    .collect(),
            }
        })
    }
}

impl WrittenWordInput {
    pub(super) fn new(word: OldMachineTerm) -> Self {
        match word {
            OldMachineTerm::PureFunctionApplication { name, arguments } => {
                Self::from_call(name, arguments.into_iter().map(WrittenWordSlot::from))
            }
            word => Self::Word(word.into()),
        }
    }

    pub(super) fn from_call(
        name: String,
        slots: impl IntoIterator<Item = WrittenWordSlot>,
    ) -> Self {
        Self::Call(WrittenWordCall::new(name, slots))
    }

    pub(super) fn call(&self) -> Option<(&str, &[WrittenWordSlot])> {
        match self {
            Self::Call(call) => Some(call.parts()),
            Self::Word(_) => None,
        }
    }

    /// Only a caller that requests the whole legacy word needs this output.
    pub(super) fn value(&self) -> &OldMachineTerm {
        match self {
            Self::Word(slot) => slot.written(),
            Self::Call(call) => call.word(),
        }
    }
}

#[derive(Debug)]
pub(crate) enum WrittenWordSlot {
    /// A call builder already owns this argument and knows its result carrier.
    Produced(StoredMachineTerm),
    Call(WrittenWordCall),
    MixedCall(WrittenMixedCall),
    Leaf(WrittenOperandLeaf, OnceLock<OldMachineTerm>),
    Count(SharedPureApplication, OnceLock<OldMachineTerm>),
    Read(WrittenMachineRead, OnceLock<OldMachineTerm>),
    Address(Box<Address>, AddressObjectClass, OnceLock<OldMachineTerm>),
    IntegerConversion(
        SharedIntegerTerm,
        MachineIntegerType,
        OnceLock<OldMachineTerm>,
    ),
    FloatArithmetic(StoredFloatArithmetic, OnceLock<OldMachineTerm>),
    Binary(WrittenLeafBinary, OnceLock<OldMachineTerm>),
    Compound(WrittenCompound),
    BoolCast(
        MachineIntegerType,
        StoredConditionTerm,
        OnceLock<OldMachineTerm>,
    ),
}

impl From<StoredMachineTerm> for WrittenWordSlot {
    fn from(producer: StoredMachineTerm) -> Self {
        Self::Produced(producer)
    }
}

impl From<OldMachineTerm> for WrittenWordSlot {
    fn from(word: OldMachineTerm) -> Self {
        match word {
            OldMachineTerm::RetainedVariable(variable) => {
                Self::Leaf(WrittenOperandLeaf::Variable(variable), OnceLock::new())
            }
            OldMachineTerm::RetainedLiteral(leaf) => {
                Self::Leaf(WrittenOperandLeaf::Literal(leaf), OnceLock::new())
            }
            OldMachineTerm::SharedLeaf(leaf) => {
                Self::Leaf(WrittenOperandLeaf::Shared(leaf), OnceLock::new())
            }
            OldMachineTerm::PureApplicationCount(call) => Self::Count(call, OnceLock::new()),
            OldMachineTerm::IntegerAddress(address, class) => {
                Self::Address(address, class, OnceLock::new())
            }
            OldMachineTerm::IntegerToMachine { value, destination } => {
                Self::IntegerConversion(value, destination, OnceLock::new())
            }
            OldMachineTerm::FloatArithmetic(operation) => {
                Self::FloatArithmetic(operation, OnceLock::new())
            }
            word @ OldMachineTerm::RetainedBinary { format, .. } => {
                match WrittenLeafBinary::from_word(&word) {
                    Some(operation) => Self::Binary(operation, OnceLock::new()),
                    None => Self::Produced(
                        StoredMachineTerm::from_root(KernelTerm::owned_written_machine_operand(
                            format, word,
                        ))
                        .expect("binary word"),
                    ),
                }
            }
            OldMachineTerm::RetainedUnary(unary) => Self::Produced(
                StoredMachineTerm::from_root(unary.root()).expect("typed unary word"),
            ),
            word @ (OldMachineTerm::Cast { .. }
            | OldMachineTerm::If { .. }
            | OldMachineTerm::RangeFold { .. }
            | OldMachineTerm::AlgebraicMatch { .. }) => Self::Compound(WrittenCompound::new(word)),
            OldMachineTerm::BoolCast { to, value } => Self::BoolCast(to, value, OnceLock::new()),
            OldMachineTerm::PureFunctionApplication { name, arguments } => {
                Self::untyped_call(name, arguments.into_iter().map(Self::from))
            }
            OldMachineTerm::ClickFunctionApplication { name, arguments } => {
                Self::MixedCall(WrittenMixedCall {
                    name,
                    slots: arguments.into_iter().map(ApplicationSlot::new).collect(),
                    native: OnceLock::new(),
                })
            }
            read @ OldMachineTerm::MemoryLoad(..) => Self::Read(
                WrittenMachineRead::from_word(read).expect("matched read"),
                OnceLock::new(),
            ),
        }
    }
}

impl WrittenWordSlot {
    pub(crate) fn match_scrutinee(&self) -> Option<&StoredAlgebraicTerm> {
        let Self::Compound(word) = self else {
            return None;
        };
        let Some(WrittenCompoundPart::Match(scrutinee, _)) = word.parts().first() else {
            return None;
        };
        Some(scrutinee)
    }

    #[cfg(test)]
    pub(crate) fn match_has_native_output(&self) -> bool {
        matches!(self, Self::Compound(word) if word.has_native_output())
    }

    /// Supply a retained call for an argument whose result has no known carrier.
    pub(in crate::kernel) fn untyped_call(
        name: String,
        slots: impl IntoIterator<Item = Self>,
    ) -> Self {
        Self::Call(WrittenWordCall::new(name, slots))
    }

    pub(in crate::kernel) fn argument(
        &self,
    ) -> (Option<MachineIntegerType>, MachineOperandView<'_>) {
        crate::instrumentation::record_deterministic_work(1);
        match self {
            Self::Produced(producer) => (Some(producer.format()), producer.operand_view()),
            Self::Leaf(leaf, _) => leaf.argument(),
            _ => MachineOperandView::from(self.written()).word_argument(),
        }
    }

    pub(in crate::kernel) fn written_leaf(&self) -> Option<WrittenMachineLeaf> {
        match self {
            Self::Leaf(leaf, _) => Some(leaf.leaf()),
            Self::Produced(producer) => producer.operand_view().written_leaf(),
            _ => None,
        }
    }

    pub(in crate::kernel) fn has_written_source(&self) -> bool {
        match self {
            Self::Leaf(..) | Self::Binary(..) => false,
            Self::Compound(word) => word.has_written_source(),
            Self::Produced(producer)
                if let MachineOperandView::Shared(root) = producer.operand_view()
                    && matches!(
                        root.node(),
                        KernelTermNode::MachineBinary { .. } | KernelTermNode::MachineUnary { .. }
                    ) =>
            {
                root.retains_written_arithmetic_source()
            }
            _ => true,
        }
    }

    pub(in crate::kernel) fn written_read_point(
        &self,
    ) -> Option<(&ProgramPoint, Address, LoadKind)> {
        match self {
            Self::Read(read, _) => {
                let (point, address, kind) = read.written_read_parts();
                Some((point, address.clone(), kind))
            }
            Self::Produced(producer) => producer.operand_view().written_read_point(),
            _ => None,
        }
    }

    pub(crate) fn word(&self) -> &OldMachineTerm {
        crate::instrumentation::record_deterministic_work(1);
        self.written()
    }

    pub(in crate::kernel) fn written(&self) -> &OldMachineTerm {
        match self {
            Self::Produced(producer) => producer.old_form(),
            Self::Call(call) => call.word(),
            Self::MixedCall(call) => call.word(),
            Self::Leaf(leaf, word) => word.get_or_init(|| leaf.word()),
            Self::Count(call, word) => {
                word.get_or_init(|| OldMachineTerm::PureApplicationCount(call.clone()))
            }
            Self::Read(read, word) => word.get_or_init(|| read.clone().into_word()),
            Self::Address(address, class, word) => {
                word.get_or_init(|| OldMachineTerm::IntegerAddress(address.clone(), class.clone()))
            }
            Self::IntegerConversion(value, destination, word) => {
                word.get_or_init(|| OldMachineTerm::IntegerToMachine {
                    value: value.clone(),
                    destination: *destination,
                })
            }
            Self::FloatArithmetic(operation, word) => {
                word.get_or_init(|| OldMachineTerm::FloatArithmetic(operation.clone()))
            }
            Self::Binary(operation, word) => word.get_or_init(|| operation.word()),
            Self::Compound(operation) => operation.word(),
            Self::BoolCast(to, value, word) => word.get_or_init(|| OldMachineTerm::BoolCast {
                to: *to,
                value: value.clone(),
            }),
        }
    }
}

impl KernelTermNode {
    fn written_word_input(&self) -> Option<&WrittenWordInput> {
        Some(match self {
            KernelTermNode::WrittenMachine(KernelWrittenMachine {
                source: WrittenMachineSource::Expression { value, .. },
                ..
            }) => value,
            KernelTermNode::ImportedScalar(KernelImportedScalar {
                source: ImportedScalarSource::Exact(value) | ImportedScalarSource::Observed(value),
                ..
            }) => value,
            _ => return None,
        })
    }

    pub(crate) fn written_word_slot(&self) -> Option<&WrittenWordSlot> {
        match self.written_word_input()? {
            WrittenWordInput::Word(slot) => Some(slot),
            WrittenWordInput::Call(_) => None,
        }
    }

    /// Inspect the guard and destination of a written Boolean cast.
    pub(crate) fn written_word_boolean_cast(
        &self,
    ) -> Option<(MachineIntegerType, &StoredConditionTerm)> {
        let WrittenWordSlot::BoolCast(destination, guard, _) = self.written_word_slot()? else {
            return None;
        };
        Some((*destination, guard))
    }

    #[cfg(test)]
    pub(crate) fn written_boolean_cast_has_native_output(&self) -> bool {
        matches!(self.written_word_slot(), Some(WrittenWordSlot::BoolCast(_, _, native)) if native.get().is_some())
    }

    #[cfg(test)]
    pub(crate) fn written_call_has_native_output(&self) -> bool {
        if let Self::MachineObservationInput { observation, .. } = self {
            return matches!(observation.written_call_slot(), Some(WrittenWordSlot::Call(call)) if call.native.get().is_some());
        }
        matches!(self.written_word_input(), Some(WrittenWordInput::Call(call)) if call.native.get().is_some())
    }

    pub(crate) fn written_word_slots(&self) -> Option<(&str, &[WrittenWordSlot])> {
        self.written_word_input()?.call()
    }

    pub(in crate::kernel::primitives) fn nested_int32_word_call_key(
        &self,
    ) -> Option<ExactWrittenKey<'_>> {
        let (name, slots) = self.written_word_slots()?;
        // A call with an unsized child is opaque to the native arithmetic
        // importer. Reserved floating-point conversions use a separate route.
        if !slots
            .iter()
            .any(|slot| matches!(slot, WrittenWordSlot::Call(_)))
            || crate::kernel::primitives::float_conversion::numeric_float_conversion_types(name)
                .is_some()
        {
            return None;
        }
        self.exact_written_call_key()
    }

    pub(in crate::kernel::primitives) fn exact_written_call_key(
        &self,
    ) -> Option<ExactWrittenKey<'_>> {
        // The checked carrier expects a machine producer, not an imported
        // observation whose surrounding type boundary may differ.
        let Self::WrittenMachine(_) = self else {
            return None;
        };
        let call = self.written_word_call_input()?;
        call.exact_key()
            .map(|key| ExactWrittenKey::Call(std::borrow::Cow::Borrowed(key)))
    }

    fn written_word_call_input(&self) -> Option<&WrittenWordCall> {
        match self.written_word_input()? {
            WrittenWordInput::Call(call) => Some(call),
            WrittenWordInput::Word(WrittenWordSlot::Call(call)) => Some(call),
            WrittenWordInput::Word(_) => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::execution_value::storage_keys::ScalarStorageKey;

    #[test]
    fn exact_word_slot_leaves_preserve_the_written_constructor_in_all_traits() {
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

        let _session = crate::kernel::VerificationSession::enter();
        let literal = OldMachineTerm::uint64_constant(17);
        let OldMachineTerm::RetainedLiteral(leaf) = &literal else {
            panic!("retained literal");
        };
        let words = [
            literal.clone(),
            OldMachineTerm::SharedLeaf(leaf.clone()),
            OldMachineTerm::var(Variable(997_581)),
            OldMachineTerm::uint64_constant(18),
            KernelTerm::thread_handle(ThreadHandleId(23))
                .retained_machine_leaf()
                .unwrap(),
            literal,
        ];
        let slots = words.clone().map(WrittenWordSlot::from);
        let keys = slots.each_ref().map(|slot| {
            let WrittenWordSlot::Leaf(leaf, _) = slot else {
                panic!("written leaf");
            };
            leaf
        });
        let exports = KernelTermExport::machine_export_count();
        assert_ne!(keys[0], keys[1]);
        assert_eq!(
            ScalarStorageKey::for_written_slot(&slots[0]),
            ScalarStorageKey::for_written_slot(&slots[1])
        );
        for (left, left_key) in words.iter().zip(keys) {
            assert_eq!(hash_writes(left), hash_writes(left_key));
            for (right, right_key) in words.iter().zip(keys) {
                assert_eq!(left == right, left_key == right_key);
                assert_eq!(left.cmp(right), left_key.cmp(right_key));
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(slots.iter().all(|slot| {
            matches!(slot, WrittenWordSlot::Leaf(_, output) if output.get().is_none())
        }));
        for (word, slot) in words.iter().zip(&slots) {
            assert_eq!(slot.written(), word);
        }
    }

    #[test]
    fn nested_written_slots_preserve_leaf_constructors_in_call_and_cast_children() {
        let _session = crate::kernel::VerificationSession::enter();
        let retained = OldMachineTerm::uint64_constant(17);
        let OldMachineTerm::RetainedLiteral(leaf) = &retained else {
            panic!("retained literal");
        };
        let word = |argument: OldMachineTerm| OldMachineTerm::PureFunctionApplication {
            name: "outer".into(),
            arguments: vec![OldMachineTerm::PureFunctionApplication {
                name: "inner".into(),
                arguments: vec![
                    argument.clone(),
                    OldMachineTerm::Cast {
                        spelling: MachineCastSpelling::Generic,
                        value: Box::new(argument),
                        from: MachineIntegerType::UInt64,
                        to: MachineIntegerType::Int64,
                    },
                ],
            }],
        };
        let [left, right] = [
            word(retained.clone()),
            word(OldMachineTerm::SharedLeaf(leaf.clone())),
        ];
        let [left_slot, right_slot] =
            [&left, &right].map(|word| WrittenWordSlot::from(word.clone()));
        assert_eq!(
            ScalarStorageKey::for_written_slot(&left_slot),
            ScalarStorageKey::for_written_slot(&right_slot)
        );
        assert_eq!(left_slot.written(), &left);
        assert_eq!(right_slot.written(), &right);
        assert_ne!(left_slot.written(), right_slot.written());
    }

    #[test]
    fn unsized_mixed_calls_keep_their_selected_argument_reads() {
        for exact_first in [false, true] {
            let _session = crate::kernel::VerificationSession::enter();
            let point = ExecutionState::new()
                .begin_function_entry_memory()
                .program_point();
            let pointer = ProgramValue::Pointer(Pointer::new(
                Address::symbolic(Variable(997553)),
                ProgramType::Int32Pointer,
            ));
            let roots = [exact_first, !exact_first].map(|exact| {
                let point = if exact {
                    point.clone().for_exact_read()
                } else {
                    point.clone().for_indexed_cell_read()
                };
                let word = OldMachineTerm::PureFunctionApplication {
                    name: "outer".into(),
                    arguments: vec![OldMachineTerm::ClickFunctionApplication {
                        name: "inner".into(),
                        arguments: vec![
                            PureFunctionArgument::Value(ProgramValue::UInt32(
                                OldMachineTerm::uint32_constant(7),
                            )),
                            PureFunctionArgument::ArrayRef {
                                point: Some(point),
                                pointer: pointer.clone(),
                                element_type: ProgramType::Int32,
                            },
                        ],
                    }],
                };
                let expected = ScalarStorageKey::native(&word);
                let root =
                    KernelTerm::owned_written_machine_operand(MachineIntegerType::UInt64, word);
                assert_eq!(root.scalar_storage_key(), expected);
                root
            });
            assert_eq!(roots[0].scalar_storage_key(), roots[1].scalar_storage_key());
            for (root, exact) in [(&roots[1], !exact_first), (&roots[0], exact_first)] {
                let (_, slots) = root.node().written_word_slots().unwrap();
                let [WrittenWordSlot::MixedCall(call)] = slots else {
                    panic!("retained mixed call");
                };
                assert!(call.native.get().is_none());
                let selected = call.argument(1, &mut KernelTermImport::default());
                let KernelTermNode::ArrayReference {
                    point: Some(selected_point),
                    pointer: selected_pointer,
                    element_type,
                } = selected.node()
                else {
                    panic!("selected array reference slot");
                };
                assert_eq!(*element_type, ProgramType::Int32);
                assert_eq!(selected_point.is_exact_read(), exact);
                assert_eq!(selected_pointer.old_pointer_value(), Some(&pointer));
                assert!(!call.has_native_output());
                let OldMachineTerm::ClickFunctionApplication { arguments, .. } = slots[0].word()
                else {
                    panic!("written mixed call");
                };
                let PureFunctionArgument::ArrayRef {
                    point: Some(point), ..
                } = &arguments[1]
                else {
                    panic!("written array read");
                };
                assert_eq!(point.is_exact_read(), exact);
                assert!(!root.node().written_call_has_native_output());
            }
        }
    }

    #[test]
    fn observed_imported_addresses_share_the_numeric_key_without_opening_their_written_slot() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        for classes in [
            [CScalarClass::Char, CScalarClass::Int],
            [CScalarClass::Int, CScalarClass::Char],
        ] {
            let _session = crate::kernel::VerificationSession::enter();
            let addr = Address::symbolic(Variable(998943));
            let roots = classes.map(|class| {
                KernelTerm::imported_scalar(
                    ProgramType::UInt64,
                    &OldMachineTerm::IntegerAddress(
                        Box::new(addr.clone()),
                        AddressObjectClass::new(Some(CAccessClass::Scalar(class))),
                    ),
                )
            });
            let numeric = roots.each_ref().map(|root| {
                let KernelTermNode::ImportedScalar(input) = root.node() else {
                    panic!("scalar input");
                };
                root.observe_imported_scalar(input)
            });
            assert_eq!(numeric[0], numeric[1]);
            for (index, class) in classes.into_iter().enumerate().rev() {
                let Some(WrittenWordSlot::Address(_, selected, output)) =
                    roots[index].node().written_word_slot()
                else {
                    panic!("written address");
                };
                assert!(output.get().is_none());
                assert_eq!(selected.class(), Some(CAccessClass::Scalar(class)));
            }
        }
    }

    #[test]
    fn unsized_match_slots_keep_selected_binders_fold_bounds_and_choice_arms() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};

        for exact_first in [false, true] {
            let _session = crate::kernel::VerificationSession::enter();
            let point = ExecutionState::new()
                .begin_function_entry_memory()
                .program_point();
            let address = Address::symbolic(Variable(997555));
            let binder = Variable(997556);
            let scrutinee = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Integer]);
            let selection = |exact| {
                if exact {
                    (point.clone().for_exact_read(), "index", CScalarClass::Int)
                } else {
                    (
                        point.clone().for_indexed_cell_read(),
                        "position",
                        CScalarClass::Char,
                    )
                }
            };
            let roots = [exact_first, !exact_first].map(|exact| {
                let (point, name, class) = selection(exact);
                let word = OldMachineTerm::AlgebraicMatch {
                    scrutinee: Box::new(scrutinee.clone()),
                    arms: vec![AlgebraicBitvectorMatchArm {
                        variant: "Arm".into(),
                        bindings: vec![AlgebraicValue::Integer(IntegerTerm::Variable(binder))],
                        binding_names: BindingNames::written(&[name.into()]),
                        body: OldMachineTerm::RangeFold {
                            start: Box::new(OldMachineTerm::read_named(
                                point,
                                address.clone(),
                                LoadKind::Int32,
                            )),
                            end: Box::new(OldMachineTerm::constant(1)),
                            initial: Box::new(OldMachineTerm::constant(0)),
                            accumulator: Variable(997557),
                            item: Variable(997558),
                            body: Box::new(OldMachineTerm::If {
                                condition: StoredConditionTerm::variable(Variable(997559)),
                                then_term: Box::new(OldMachineTerm::IntegerAddress(
                                    Box::new(address.clone()),
                                    AddressObjectClass::new(Some(CAccessClass::Scalar(class))),
                                )),
                                else_term: Box::new(OldMachineTerm::var(binder)),
                            }),
                        },
                    }],
                };
                let expected = ScalarStorageKey::native(&word);
                let root =
                    KernelTerm::owned_written_machine_operand(MachineIntegerType::UInt64, word);
                assert_eq!(root.scalar_storage_key(), expected);
                let Some(WrittenWordSlot::Compound(compound)) = root.node().written_word_slot()
                else {
                    panic!("stored match");
                };
                assert!(!compound.has_native_output());
                root
            });
            assert_eq!(roots[0].scalar_storage_key(), roots[1].scalar_storage_key());
            for (root, exact) in [(&roots[1], !exact_first), (&roots[0], exact_first)] {
                let (_, name, class) = selection(exact);
                let Some(OldMachineTerm::AlgebraicMatch {
                    scrutinee: selected,
                    arms,
                }) = root.retained_machine_input()
                else {
                    panic!("written match");
                };
                assert_eq!(selected.as_ref(), &scrutinee);
                assert_eq!(arms[0].binding_names.get(0), Some(name));
                let OldMachineTerm::RangeFold {
                    start, item, body, ..
                } = &arms[0].body
                else {
                    panic!("written fold");
                };
                assert_eq!(*item, Variable(997558));
                let OldMachineTerm::MemoryLoad(point, _, _) = start.as_ref() else {
                    panic!("written bound read");
                };
                assert_eq!(point.is_exact_read(), exact);
                let OldMachineTerm::If { then_term, .. } = body.as_ref() else {
                    panic!("written choice");
                };
                let OldMachineTerm::IntegerAddress(_, declaration) = then_term.as_ref() else {
                    panic!("written address");
                };
                assert_eq!(declaration.class(), Some(CAccessClass::Scalar(class)));
            }
        }
    }

    #[test]
    fn unsized_arithmetic_slots_keep_written_reads_inside_casts_and_unary_nodes() {
        for exact_first in [false, true] {
            let _session = crate::kernel::VerificationSession::enter();
            let point = ExecutionState::new()
                .begin_function_entry_memory()
                .program_point();
            let address = Address::symbolic(Variable(997554));
            let roots = [exact_first, !exact_first].map(|exact| {
                let point = if exact {
                    point.clone().for_exact_read()
                } else {
                    point.clone().for_indexed_cell_read()
                };
                let word = OldMachineTerm::Cast {
                    spelling: MachineCastSpelling::Generic,
                    from: MachineIntegerType::Int32,
                    to: MachineIntegerType::UInt64,
                    value: Box::new(OldMachineTerm::written_unary(
                        MachineIntegerType::Int32,
                        MachineUnaryOp::BitwiseNot,
                        OldMachineTerm::read_named(point, address.clone(), LoadKind::Int32),
                    )),
                };
                let key = ScalarStorageKey::native(&word);
                let root =
                    KernelTerm::owned_written_machine_operand(MachineIntegerType::Int128, word);
                let Some(WrittenWordSlot::Compound(operation)) = root.node().written_word_slot()
                else {
                    panic!("written compound operand");
                };
                assert_eq!(root.scalar_storage_key(), key);
                assert!(!operation.has_native_output());
                root
            });
            assert_eq!(roots[0].scalar_storage_key(), roots[1].scalar_storage_key());
            for (root, exact) in [(&roots[1], !exact_first), (&roots[0], exact_first)] {
                let Some(OldMachineTerm::Cast { value, .. }) = root.retained_machine_input() else {
                    panic!("written cast");
                };
                let OldMachineTerm::RetainedUnary(unary) = value.as_ref() else {
                    panic!("written complement");
                };
                let OldMachineTerm::MemoryLoad(point, cell, _) = unary.written_child() else {
                    panic!("written read");
                };
                assert_eq!(cell.as_ref(), &address);
                assert_eq!(point.is_exact_read(), exact);
            }
        }
    }

    #[test]
    fn unsized_binary_slots_build_keys_without_reconstructing_other_words() {
        use crate::kernel::execution_value::storage_keys::ScalarStorageKey;

        for first in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
            let _session = crate::kernel::VerificationSession::enter();
            let second = if first == MachineIntegerType::Int32 {
                MachineIntegerType::UInt32
            } else {
                MachineIntegerType::Int32
            };
            let arguments = [first, second].map(|format| {
                OldMachineTerm::written_binary(
                    format,
                    MachineBinaryOp::Subtract,
                    OldMachineTerm::var(Variable(997552)),
                    OldMachineTerm::literal_word(MachineIntegerType::UInt8, 0x101),
                )
            });
            let word = OldMachineTerm::PureFunctionApplication {
                name: "subtract_slots".into(),
                arguments: arguments.to_vec(),
            };
            let before = ScalarStorageKey::native(&word);
            let producer =
                KernelTerm::owned_written_machine_operand(MachineIntegerType::UInt64, word);
            assert_eq!(producer.scalar_storage_key(), before);
            let (_, slots) = producer.node().written_word_slots().unwrap();
            let [
                WrittenWordSlot::Binary(a, a_output),
                WrittenWordSlot::Binary(b, b_output),
            ] = slots
            else {
                panic!("binary operands");
            };
            assert_ne!(a.key(), b.key());
            assert!(a_output.get().is_none());
            assert!(b_output.get().is_none());
            assert_eq!(slots[1].word(), &arguments[1]);
            assert!(a_output.get().is_none());
        }
    }

    #[test]
    fn unsized_word_keys_keep_the_chosen_address_declaration_and_conversion() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        for classes in [
            [CScalarClass::Char, CScalarClass::Int],
            [CScalarClass::Int, CScalarClass::Char],
        ] {
            let _session = crate::kernel::VerificationSession::enter();
            let make = |class, destination, bits| {
                let word = OldMachineTerm::PureFunctionApplication {
                    name: "selected_slots".to_owned(),
                    arguments: vec![
                        OldMachineTerm::IntegerAddress(
                            Box::new(Address::symbolic(Variable(997534))),
                            AddressObjectClass::new(Some(CAccessClass::Scalar(class))),
                        ),
                        OldMachineTerm::IntegerToMachine {
                            value: IntegerTerm::constant_i64(-1).into(),
                            destination,
                        },
                        KernelFloatType::Float32
                            .written_negate(&OldMachineTerm::uint32_constant(bits)),
                    ],
                };
                let key = ScalarStorageKey::native(&word);
                let root =
                    KernelTerm::owned_written_machine_operand(MachineIntegerType::UInt64, word);
                assert_eq!(root.scalar_storage_key(), key);
                root
            };
            let ty = MachineIntegerType::Int32;
            let [first, second] = classes.map(|class| make(class, ty, 0x7fc00001));
            assert_eq!(first.scalar_storage_key(), second.scalar_storage_key());
            assert_ne!(
                first.scalar_storage_key(),
                make(classes[0], MachineIntegerType::UInt32, 0x7fc00001).scalar_storage_key()
            );
            assert_ne!(
                first.scalar_storage_key(),
                make(classes[0], ty, 0x7fc00002).scalar_storage_key()
            );
            for (root, class) in [(second, classes[1]), (first, classes[0])] {
                let (_, slots) = root.node().written_word_slots().unwrap();
                let [
                    WrittenWordSlot::Address(_, _, address),
                    WrittenWordSlot::IntegerConversion(_, _, conversion),
                    WrittenWordSlot::FloatArithmetic(_, float),
                ] = slots
                else {
                    panic!("selected word slots")
                };
                assert!(
                    address.get().is_none() && conversion.get().is_none() && float.get().is_none()
                );
                let OldMachineTerm::IntegerAddress(_, selected) = slots[0].word() else {
                    panic!("selected address")
                };
                assert_eq!(selected.class(), Some(CAccessClass::Scalar(class)));
                let standalone = slots[0].word();
                let root = KernelTerm::owned_written_machine_operand(ty, standalone.clone());
                assert_eq!(
                    root.scalar_storage_key(),
                    ScalarStorageKey::native(standalone)
                );
                let Some(WrittenWordSlot::Address(_, selected, output)) =
                    root.node().written_word_slot()
                else {
                    panic!("standalone address slot");
                };
                assert_eq!(selected.class(), Some(CAccessClass::Scalar(class)));
                assert!(output.get().is_none());
                assert!(conversion.get().is_none() && float.get().is_none());
            }
        }
    }

    #[test]
    fn nested_word_arguments_keep_supplied_producers_carriers_and_written_children() {
        let _session = crate::kernel::VerificationSession::enter();
        let x = Variable(997540);
        let y = Variable(997541);
        let guard = Variable(997542);
        let call = |name: &str, arguments| OldMachineTerm::PureFunctionApplication {
            name: name.into(),
            arguments,
        };
        let g = call("g", vec![OldMachineTerm::var(x)]);
        let choice = OldMachineTerm::If {
            condition: StoredConditionTerm::variable(guard),
            then_term: Box::new(OldMachineTerm::var(x)),
            else_term: Box::new(OldMachineTerm::var(y)),
        };
        let outer = MachineIntegerType::UInt8;
        let raw = call("f", vec![g.clone(), choice.clone()]);
        for stored in [
            StoredMachineTerm::new(outer, raw.clone()),
            StoredMachineTerm::from_root(KernelTermImport::default().machine(outer, &raw)).unwrap(),
        ] {
            let exports = KernelTermExport::machine_export_count();
            let (name, slots) = stored.operand_view().word_call().unwrap();
            assert_eq!(name, "f");
            let (None, name, children) = slots.nested_call(0).unwrap() else {
                panic!("untyped g(x)")
            };
            assert_eq!(name, "g");
            let (None, arg) = children.argument(0).unwrap() else {
                panic!("bare x")
            };
            assert_eq!(arg.variable(), Some(&x));
            let (None, nested) = slots.argument(1).unwrap() else {
                panic!("untyped conditional")
            };
            let (condition, arms) = nested.conditional_view().unwrap();
            assert_eq!(condition.variable(), Some(&guard));
            for (arm, expected) in arms.into_iter().zip([x, y]) {
                assert_eq!(arm.word_argument().0, None);
                assert_eq!(arm.variable(), Some(&expected));
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(stored.old_form(), &raw);
        }

        let signed = MachineIntegerType::Int16;
        let g_root = KernelTerm::machine_word_call(
            signed,
            "g".into(),
            vec![KernelTerm::variable(
                KernelType::Program(signed.program_type()),
                x,
            )],
        );
        let supplied = StoredMachineTerm::from_root(g_root.clone()).unwrap();
        let wide = MachineIntegerType::UInt64;
        let formatted = StoredMachineTerm::new(wide, choice.clone());
        let root = KernelTerm::written_word_call(
            outer,
            "f".into(),
            [
                supplied.into(),
                formatted.into(),
                OldMachineTerm::var(y).into(),
            ],
        );
        let stored = StoredMachineTerm::from_root(root).unwrap();
        let exports = KernelTermExport::machine_export_count();
        let (_, slots) = stored.operand_view().word_call().unwrap();
        let (format, MachineOperandView::Shared(selected)) = slots.argument(0).unwrap() else {
            panic!("retained g(x)")
        };
        assert_eq!(format, Some(signed));
        assert_eq!(selected.id(), g_root.id());
        assert_eq!(
            slots.nested_call(0).map(|(ty, name, _)| (ty, name)),
            Some((Some(signed), "g"))
        );
        let (_, children) = MachineOperandView::Shared(selected).word_call().unwrap();
        let (format, child) = children.argument(0).unwrap();
        assert_eq!(format, Some(signed));
        assert_eq!(child.variable(), Some(&x));
        let (format, selected) = slots.argument(1).unwrap();
        assert_eq!(format, Some(wide));
        let (condition, [yes, no]) = selected.conditional_view().unwrap();
        assert_eq!(condition.variable(), Some(&guard));
        assert_eq!((yes.variable(), no.variable()), (Some(&x), Some(&y)));
        assert_eq!(slots.argument(2).unwrap().0, None);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let written = call("f", vec![g, choice, OldMachineTerm::var(y)]);
        assert_eq!(stored.storage_key(), &ScalarStorageKey::native(&written));
        assert_eq!(stored.old_form(), &written);
    }

    #[test]
    fn unsized_and_produced_literal_arguments_keep_their_own_carriers() {
        let _session = crate::kernel::VerificationSession::enter();
        let written = MachineIntegerType::UInt8;
        let carrier = MachineIntegerType::Int64;
        let root = KernelTerm::written_machine_literal(written, 0x101)
            .with_machine_observation_type(carrier);
        let native = root.retained_machine_leaf().unwrap();
        let stored = StoredMachineTerm::from_root(root.clone()).unwrap();
        let raw_slot = WrittenWordSlot::from(native.clone());
        let produced_slot = WrittenWordSlot::from(stored);
        for ((format, child), expected) in [
            (MachineOperandView::Old(&native).word_argument(), written),
            (raw_slot.argument(), written),
            (produced_slot.argument(), carrier),
        ] {
            assert_eq!(format, Some(expected));
            let MachineOperandView::Shared(child) = child else {
                panic!("literal producer")
            };
            assert_eq!(child, &root);
            assert_eq!(
                MachineOperandView::Shared(child).written_literal_bits(),
                Some((written, 0x101))
            );
        }
    }

    #[test]
    fn unsized_slot_keys_preserve_written_atoms_without_materializing_the_call() {
        let _session = crate::kernel::VerificationSession::enter();
        let make_call = |format, bits, id| OldMachineTerm::PureFunctionApplication {
            name: "unsized_atoms".into(),
            arguments: vec![
                OldMachineTerm::var(Variable(997531)),
                OldMachineTerm::literal_word(format, bits),
                KernelTerm::thread_handle(ThreadHandleId(id))
                    .retained_machine_leaf()
                    .unwrap(),
                OldMachineTerm::PureApplicationCount(SharedPureApplication::intern(
                    "n".into(),
                    vec![],
                )),
            ],
        };
        let format = MachineIntegerType::UInt8;
        let original = make_call(format, 0x101, 23);
        let root = KernelTerm::owned_written_machine_operand(format, original.clone());
        let key = root.scalar_storage_key();
        assert_eq!(key, ScalarStorageKey::native(&original));
        for other in [
            make_call(MachineIntegerType::Int8, 0x101, 23),
            make_call(format, 1, 23),
            make_call(format, 0x101, 24),
        ] {
            assert_ne!(key, ScalarStorageKey::native(&other));
        }
        let (_, slots) = root.node().written_word_slots().unwrap();
        let [
            _,
            WrittenWordSlot::Leaf(WrittenOperandLeaf::Literal(source), literal),
            WrittenWordSlot::Leaf(WrittenOperandLeaf::Shared(leaf), handle),
            WrittenWordSlot::Count(_, count),
        ] = slots
        else {
            panic!("expected distinct unsized word slots");
        };
        assert!(literal.get().is_none() && handle.get().is_none() && count.get().is_none());
        let OldMachineTerm::SharedLeaf(selected) = slots[2].word() else {
            panic!("thread handle");
        };
        assert_eq!(selected.root().id(), leaf.root().id());
        assert!(literal.get().is_none() && count.get().is_none());
        let (Some(selected_format), MachineOperandView::Shared(selected)) = slots[1].argument()
        else {
            panic!("typed literal producer");
        };
        assert_eq!(selected_format, format);
        assert_eq!(selected.id(), source.root().id());
        assert!(literal.get().is_none());
        let view = MachineOperandView::Shared(source.root());
        assert_eq!(view.written_literal_bits(), Some((format, 0x101)));
        assert!(view.written_literal().is_none());
        assert_eq!(
            slots[1].word().written_literal_bits(),
            Some((format, 0x101))
        );
        assert_ne!(*selected, KernelTerm::machine_word(format, 1));
        assert!(slots[1].word().as_machine_constant().is_none());
        assert!(count.get().is_none());
        assert_eq!(root.retained_machine_input(), Some(&original));
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/primitives/kernel_term/written_word.rs");
}
