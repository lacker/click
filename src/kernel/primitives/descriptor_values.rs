//! Evaluated machine operands in immutable resource descriptors.
//! Native input and selected native output retain their exact syntax; shared
//! producers own their common root and reuse its existing compatibility reader.
use super::kernel_term::ExactWrittenKey;
use super::*;
mod condition_facts;
mod retained_arithmetic_word;
mod retained_conditional_word;
mod retained_match_word;
use crate::kernel::execution_value::{WrittenOperandLeaf, storage_keys::ConditionStorageKey};
use crate::kernel::{ExecutionValue, RetainedProgramValue};
pub(in crate::kernel) use condition_facts::{ConditionFacts, WrittenConditionKey};
pub(in crate::kernel::primitives) use retained_arithmetic_word::RetainedArithmeticWord;
pub(in crate::kernel::primitives) use retained_conditional_word::RetainedConditionalWord;
pub(in crate::kernel::primitives) use retained_match_word::RetainedMatchWord;

#[derive(Clone)]
pub struct StoredMachineTerm(RetainedProgramValue);

/// A typed integer producer with its exact written storage identity.
#[derive(Clone)]
pub struct RetainedWrittenInteger<const SIGNED: bool, const BITS: u8> {
    root: KernelTerm,
    written: std::sync::OnceLock<crate::kernel::execution_value::storage_keys::ScalarStorageKey>,
}

pub type RetainedWord128<const SIGNED: bool> = RetainedWrittenInteger<SIGNED, 128>;
pub type RetainedInt8 = RetainedWrittenInteger<true, 8>;
pub type RetainedUInt8 = RetainedWrittenInteger<false, 8>;
pub type RetainedInt16 = RetainedWrittenInteger<true, 16>;
pub type RetainedInt32 = RetainedWrittenInteger<true, 32>;
pub type RetainedUInt16 = RetainedWrittenInteger<false, 16>;
pub type RetainedUInt32 = RetainedWrittenInteger<false, 32>;
pub type RetainedInt128 = RetainedWord128<true>;
pub type RetainedUInt128 = RetainedWord128<false>;

impl<const SIGNED: bool, const BITS: u8> RetainedWrittenInteger<SIGNED, BITS> {
    pub(in crate::kernel) const FORMAT: MachineIntegerType = match (BITS, SIGNED) {
        (8, true) => MachineIntegerType::Int8,
        (8, false) => MachineIntegerType::UInt8,
        (16, true) => MachineIntegerType::Int16,
        (16, false) => MachineIntegerType::UInt16,
        (32, true) => MachineIntegerType::Int32,
        (32, false) => MachineIntegerType::UInt32,
        (128, true) => MachineIntegerType::Int128,
        (128, false) => MachineIntegerType::UInt128,
        _ => panic!("unsupported retained integer format"),
    };

    fn from_admitted_root(root: KernelTerm) -> Self {
        Self {
            root,
            written: Default::default(),
        }
    }

    /// Box exact syntax from a compatibility caller. Numeric consumers check
    /// the wide observation profile separately from this written envelope.
    pub(crate) fn from_written_word(word: OldMachineTerm) -> Self {
        let root = match word {
            OldMachineTerm::AlgebraicMatch { scrutinee, arms } => {
                KernelMatch::from_written_machine_arms(Self::FORMAT, &scrutinee, arms).into_term()
            }
            word @ (OldMachineTerm::BoolCast { .. } | OldMachineTerm::IntegerToMachine { .. }) => {
                KernelTermImport::for_exact_field_inputs().machine(Self::FORMAT, &word)
            }
            OldMachineTerm::RangeFold {
                start,
                end,
                initial,
                accumulator,
                item,
                body,
            } if BITS == 32 => KernelFold::from_owned_machine_parts(
                accumulator,
                item,
                [start, end, initial, body].map(|word| *word),
            )
            .into_term()
            .with_machine_observation_type(Self::FORMAT),
            word @ OldMachineTerm::Cast { .. }
                if BITS == 32
                    && matches!(&word, OldMachineTerm::Cast { spelling, value, .. }
                    if *spelling != MachineCastSpelling::Generic
                        || matches!(value.as_ref(), OldMachineTerm::MemoryLoad(..))) =>
            {
                KernelTermImport::for_exact_field_inputs()
                    .machine_arithmetic(Self::FORMAT, &word)
                    .unwrap_or_else(|| {
                        KernelTerm::owned_written_machine_operand(Self::FORMAT, word)
                    })
            }
            word @ OldMachineTerm::PureFunctionApplication { .. } if BITS <= 16 => {
                KernelTermImport::default()
                    .machine_arithmetic(Self::FORMAT, &word)
                    .unwrap_or_else(|| {
                        KernelTerm::owned_written_machine_operand(Self::FORMAT, word)
                    })
            }
            word => KernelTerm::owned_written_machine_operand(Self::FORMAT, word),
        };
        Self::from_admitted_root(root)
    }

    /// A machine `match` producer at this format, admitted as written: its
    /// arms already carry their typed bodies.
    pub(in crate::kernel) fn from_match_root(root: KernelTerm) -> Option<Self> {
        (root.ty() == &KernelType::Program(Self::FORMAT.program_type())
            && matches!(root.node(), KernelTermNode::Match(_)))
        .then(|| Self::from_admitted_root(root))
    }

    /// The conversion table already checked this nonliteral operand.
    pub(in crate::kernel) fn from_checked_cast(
        source: MachineIntegerType,
        operand: &KernelTerm,
    ) -> Self {
        debug_assert_eq!(operand.ty(), &KernelType::Program(source.program_type()));
        Self::from_admitted_root(KernelTerm::machine_cast_shared(
            MachineCastSpelling::Generic,
            source,
            Self::FORMAT,
            operand.clone(),
        ))
    }

    fn written_key(&self) -> &crate::kernel::execution_value::storage_keys::ScalarStorageKey {
        self.written.get_or_init(|| self.root.scalar_storage_key())
    }

    pub(in crate::kernel) fn from_exact_root(root: &KernelTerm) -> Option<Self> {
        (root.ty() == &KernelType::Program(Self::FORMAT.program_type())
            && (!matches!(root.node(), KernelTermNode::MemoryLoad { .. })
                || root.selected_read_load().is_some())
            && if BITS == 128 {
                Self::FORMAT.accepts_wide_operand(MachineOperandView::Shared(root))
            } else {
                MachineOperandView::Shared(root).accepts_cast_operand(Self::FORMAT)
                    && MachineOperandView::Shared(root)
                        .read_kind()
                        .is_none_or(|kind| {
                            LoadKind::of_type(Self::FORMAT.program_type()) == Some(kind)
                        })
            })
        .then(|| Self::from_admitted_root(root.clone()))
    }

    pub(in crate::kernel) fn variable(variable: Variable) -> Self {
        Self::from_admitted_root(KernelTerm::variable(
            KernelType::Program(Self::FORMAT.program_type()),
            variable,
        ))
    }

    pub(in crate::kernel) fn literal(bits: u128) -> Self {
        Self::from_admitted_root(KernelTerm::written_machine_literal(Self::FORMAT, bits))
    }

    pub(in crate::kernel) fn operand_root(&self) -> &KernelTerm {
        &self.root
    }

    pub(crate) fn operand_view(&self) -> MachineOperandView<'_> {
        MachineOperandView::Shared(self.operand_root())
    }

    pub(crate) fn export_written_word(&self) -> Option<OldMachineTerm> {
        KernelTermExport::condition_machine_operand(&self.root).ok()
    }

    /// The owned read this word is, in its written slot or as its typed
    /// descriptor.
    pub(in crate::kernel) fn written_read(
        &self,
    ) -> Option<std::borrow::Cow<'_, WrittenMachineRead>> {
        match self.root.node() {
            KernelTermNode::ImportedScalar(input) => {
                let (format, read) = input.exact_machine_read()?;
                (format == Self::FORMAT).then_some(std::borrow::Cow::Borrowed(read))
            }
            _ => self.root.owned_integer_read(),
        }
    }

    pub(in crate::kernel) fn from_read(read: WrittenMachineRead) -> Option<Self> {
        read.is_registered_at_format(Self::FORMAT).then(|| {
            Self::from_admitted_root(KernelTerm::from_owned_machine_read(Self::FORMAT, read))
        })
    }

    pub(in crate::kernel) fn into_stored(self) -> StoredMachineTerm {
        if let Some(read) = self.written_read() {
            return StoredMachineTerm::from_written_read(Self::FORMAT, read.into_owned());
        }
        StoredMachineTerm::from_root(self.root).expect("retained machine producer")
    }
}

/// `written` memoizes a function of `root`, so it is not part of the value.
/// Debug omits it; whether it is filled must not change the printed value.
impl<const SIGNED: bool, const BITS: u8> std::fmt::Debug for RetainedWrittenInteger<SIGNED, BITS> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("RetainedWrittenInteger")
            .field("root", &self.root)
            .finish_non_exhaustive()
    }
}

#[test]
fn retained_written_integer_debug_ignores_its_written_key_memo() {
    let _session = crate::kernel::VerificationSession::enter();
    let value = RetainedInt32::variable(Variable(801_033));
    let before = format!("{value:?}");
    value.written_key();
    assert_eq!(format!("{value:?}"), before);
}

impl<const SIGNED: bool, const BITS: u8> PartialEq for RetainedWrittenInteger<SIGNED, BITS> {
    fn eq(&self, other: &Self) -> bool {
        self.written_key() == other.written_key()
    }
}

impl<const SIGNED: bool, const BITS: u8> Eq for RetainedWrittenInteger<SIGNED, BITS> {}

impl<const SIGNED: bool, const BITS: u8> PartialOrd for RetainedWrittenInteger<SIGNED, BITS> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl<const SIGNED: bool, const BITS: u8> Ord for RetainedWrittenInteger<SIGNED, BITS> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.written_key().cmp(other.written_key())
    }
}

impl<const SIGNED: bool, const BITS: u8> std::hash::Hash for RetainedWrittenInteger<SIGNED, BITS> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        if BITS == 32 {
            self.written_key().hash_word32_operand(state);
        } else {
            self.written_key().hash_word_operand(state);
        }
    }
}

#[test]
fn word32_cell_read_keeps_selected_operand_through_inverse_sign_casts() {
    let _session = crate::kernel::VerificationSession::enter();
    let point = ExecutionState::new()
        .begin_function_entry_memory()
        .program_point()
        .for_indexed_cell_read();
    let address = Address::symbolic(Variable(801_032));
    let exports = KernelTermExport::machine_export_count();
    let signed = point.symbolic_int32_load(&address);
    let (_, original) = signed.written_integer_operand().unwrap();
    let (selected_point, _, _) = original.written_read_parts().unwrap();
    let stored = RetainedProgramValue::from(signed.clone());
    let read = stored.registered_read_value().unwrap();
    assert_eq!(read, signed);
    let unsigned = ProgramType::UInt32.read_cell(&read).unwrap();
    let signed_again = ProgramType::Int32.read_cell(&unsigned).unwrap();
    let (_, word) = signed_again.written_integer_operand().unwrap();
    let (spelling, source, destination, inner) = word.cast().unwrap();
    assert_eq!(spelling, MachineCastSpelling::Generic);
    assert_eq!(
        (source, destination),
        (MachineIntegerType::UInt32, MachineIntegerType::Int32)
    );
    let (spelling, source, destination, word) = inner.cast().unwrap();
    assert_eq!(spelling, MachineCastSpelling::Generic);
    assert_eq!(
        (source, destination),
        (MachineIntegerType::Int32, MachineIntegerType::UInt32)
    );
    let (selected, cell, kind) = word.written_read_parts().unwrap();
    assert!(selected.written_read_key() == selected_point.written_read_key());
    assert_eq!((cell, kind), (&address, LoadKind::Int32));
    assert_eq!(
        crate::kernel::eval::read_access_width(selected, cell, kind),
        Some(4)
    );
    assert!(!stored.has_written_machine_output());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn retained_byte_read_keeps_kind_width_and_selection_without_export() {
    let _session = crate::kernel::VerificationSession::enter();
    let point = ExecutionState::new()
        .begin_function_entry_memory()
        .program_point()
        .for_indexed_cell_read();
    let address = Address::symbolic(Variable(801_008));
    for kind in [LoadKind::Int8, LoadKind::UInt8] {
        crate::kernel::eval::record_read_access_width(&point, &address, kind, 1);
        let read = WrittenMachineRead::named(point.clone(), Box::new(address.clone()), kind);
        let exports = KernelTermExport::machine_export_count();
        let value = match kind {
            LoadKind::Int8 => {
                assert!(RetainedUInt8::from_read(read.clone()).is_none());
                ProgramValue::Int8(RetainedInt8::from_read(read.clone()).unwrap())
            }
            LoadKind::UInt8 => {
                assert!(RetainedInt8::from_read(read.clone()).is_none());
                ProgramValue::UInt8(RetainedUInt8::from_read(read.clone()).unwrap())
            }
            _ => unreachable!(),
        };
        let stored = RetainedProgramValue::from(value.clone());
        let output = stored.registered_read_value().expect("registered byte");
        assert_eq!(output, value);
        let (_, written) = output.written_integer_operand().unwrap();
        let (selected, written_address, written_kind) = written.written_read_point().unwrap();
        assert!(selected.written_read_key() == point.written_read_key());
        assert_eq!((written_address, written_kind), (address.clone(), kind));
        assert_eq!(
            crate::kernel::eval::read_access_width(selected, &address, kind),
            Some(1)
        );
        assert!(!stored.has_written_machine_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn retained_128_bit_fields_keep_exact_written_order_without_export() {
    use std::hash::{DefaultHasher, Hash, Hasher};

    fn check<const SIGNED: bool>() {
        let format = RetainedWord128::<SIGNED>::FORMAT;
        let literal = format
            .constant_term(MachineIntegerConstant::from_term_bits(
                format.format(),
                1 << 127,
            ))
            .unwrap();
        let variable = OldMachineTerm::var(Variable(801_128));
        let integer = KernelTerm::variable(KernelType::Integer, Variable(801_129));
        let conversion = OldMachineTerm::IntegerToMachine {
            value: SharedIntegerTerm::from_root(integer),
            destination: format,
        };
        let cast = OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            value: Box::new(OldMachineTerm::var(Variable(801_130))),
            from: MachineIntegerType::Int32,
            to: format,
        };
        let written = [literal, variable, conversion, cast];
        let exports = KernelTermExport::machine_export_count();
        let retained = written
            .each_ref()
            .map(|word| RetainedWord128::<SIGNED>::from_written_word(word.clone()));
        let hash = |value: &RetainedWord128<SIGNED>| {
            let mut hasher = DefaultHasher::new();
            value.hash(&mut hasher);
            hasher.finish()
        };
        for (i, value) in retained.iter().enumerate() {
            assert!(!value.operand_root().has_cached_native_argument());
            let matching =
                RetainedWord128::<SIGNED>::from_exact_root(value.operand_root()).unwrap();
            assert_eq!(value, &matching);
            assert_eq!(hash(value), hash(&matching));
            for (j, other) in retained.iter().enumerate() {
                assert_eq!(value.cmp(other), written[i].cmp(&written[j]));
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    let _session = crate::kernel::VerificationSession::enter();
    check::<true>();
    check::<false>();
}

/// The admitted written UInt64 field owns its selected producer. Equality
/// uses the written spelling, including the load identity and kind for reads.
/// The producer's selected point is carried through independently.
#[derive(Clone)]
pub struct RetainedWord64<const SIGNED: bool>(WideWordProducer);

pub type RetainedUInt64 = RetainedWord64<false>;
pub type RetainedInt64 = RetainedWord64<true>;

impl<const SIGNED: bool> std::fmt::Debug for RetainedWord64<SIGNED> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let name = if SIGNED {
            "RetainedInt64"
        } else {
            "RetainedUInt64"
        };
        if let WideWordProducer::Call(root) = &self.0
            && let Some((name, arguments)) = root.node().written_word_slots()
        {
            return formatter
                .debug_struct(name)
                .field("call", &name)
                .field("argument_count", &arguments.len())
                .finish();
        }
        formatter.debug_tuple(name).field(&self.0).finish()
    }
}

#[test]
fn typed_uint64_literal_matches_written_word_without_opening_output() {
    use std::hash::{DefaultHasher, Hash, Hasher};

    let _session = crate::kernel::VerificationSession::enter();
    let exports = KernelTermExport::machine_export_count();
    for bits in [0, 1, 1 << 63, u64::MAX] {
        let retained = RetainedUInt64::literal(bits);
        let written = RetainedUInt64::from_exact_word(OldMachineTerm::uint64_constant(bits))
            .expect("legacy UInt64 literal");
        let hash = |value: &RetainedUInt64| {
            let mut state = DefaultHasher::new();
            value.hash(&mut state);
            state.finish()
        };
        assert_eq!(retained, written);
        assert!(retained.cmp(&written).is_eq());
        assert_eq!(hash(&retained), hash(&written));
        let local =
            crate::kernel::StoredExecutionValue::from(ProgramValue::UInt64(retained.clone()));
        assert_eq!(
            local.held_word_fingerprint(),
            Some(crate::kernel::held_term_fingerprint(
                &OldMachineTerm::uint64_constant(bits)
            ))
        );
        assert_eq!(
            local.written_machine_leaf(),
            Some(WrittenMachineLeaf::Literal(
                MachineIntegerType::UInt64,
                u128::from(bits)
            ))
        );
        assert_eq!(retained.operand_root(), written.operand_root());
        assert!(!retained.operand_root().has_cached_native_argument());
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn typed_uint64_declaration_preserves_the_written_name_and_numeric_observation() {
    let _session = crate::kernel::VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
    let reserved = Variable(crate::kernel::eval::LOAD_VARIABLE_RANGE.start);
    assert!(RetainedUInt64::from_declared_variable(reserved).is_none());

    let exports = KernelTermExport::machine_export_count();
    for variable in [Variable(117), Variable(118)] {
        let retained = RetainedUInt64::from_declared_variable(variable).unwrap();
        let written = OldMachineTerm::var(variable);
        let legacy = RetainedUInt64::from_exact_word(written.clone()).unwrap();
        assert_eq!(retained, legacy);
        assert!(retained.cmp(&legacy).is_eq());
        assert_eq!(
            MachineOperandView::Shared(retained.operand_root()).variable(),
            Some(&variable)
        );
        let value = format.symbolic_value(variable);
        assert_eq!(value.program_type(), ProgramType::UInt64);
        assert_eq!(single_variable_of_program_value(&value), Some(variable));
        assert_eq!(
            PureFunctionArgument::Value(value).machine_identity(),
            Some(SharedMachineIntegerTerm::intern(format, written))
        );
        let declared = KernelTerm::variable(KernelType::Program(ProgramType::UInt64), variable);
        assert_eq!(retained.operand_root(), &declared);
        assert_eq!(legacy.operand_root(), &declared);
        assert!(!retained.operand_root().has_cached_native_argument());
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[derive(Clone, Debug)]
enum WideWordProducer {
    /// A selected read, retained beside its root from the read site.
    Read(KernelTerm, WrittenMachineRead),
    Call(KernelTerm),
    Arithmetic(RetainedArithmeticWord),
    Atom(KernelTerm, ExactWrittenKey<'static>),
}

impl<const SIGNED: bool> RetainedWord64<SIGNED> {
    pub(in crate::kernel) const FORMAT: MachineIntegerType = if SIGNED {
        MachineIntegerType::Int64
    } else {
        MachineIntegerType::UInt64
    };

    pub(in crate::kernel) fn literal(bits: u64) -> Self {
        let format = Self::FORMAT;
        let root = KernelTerm::written_machine_literal(format, u128::from(bits));
        let leaf = WrittenOperandLeaf::Literal(SharedMachineLeaf(root.clone()));
        Self(WideWordProducer::Atom(root, ExactWrittenKey::Word(leaf)))
    }

    /// Admit the written name of a declared scalar without resolving it through
    /// the load registry. Load names need their separately selected producer.
    pub(in crate::kernel) fn from_declared_variable(variable: Variable) -> Option<Self> {
        if crate::kernel::is_load_variable(&variable) {
            return None;
        }
        let root = KernelTerm::variable(KernelType::Program(Self::FORMAT.program_type()), variable);
        let leaf = WrittenOperandLeaf::Variable(RetainedMachineVariable(root.clone()));
        Some(Self(WideWordProducer::Atom(
            root,
            ExactWrittenKey::Word(leaf),
        )))
    }

    fn accepts_read(point: &ProgramPoint, kind: LoadKind) -> bool {
        Some(kind) == LoadKind::of_type(Self::FORMAT.program_type())
            && point.read_version_id().is_some()
    }

    pub(in crate::kernel) fn written_numeric_leaf_producer(&self) -> Option<&KernelTerm> {
        match &self.0 {
            WideWordProducer::Atom(
                _,
                ExactWrittenKey::Word(WrittenOperandLeaf::Literal(literal)),
            ) => Some(literal.root()),
            WideWordProducer::Atom(
                _,
                ExactWrittenKey::Word(WrittenOperandLeaf::Variable(variable)),
            ) => Some(variable.root()),
            _ => None,
        }
    }

    pub(in crate::kernel) fn written_leaf(&self) -> Option<WrittenMachineLeaf> {
        match &self.0 {
            WideWordProducer::Atom(_, ExactWrittenKey::Word(leaf)) => Some(leaf.leaf()),
            _ => None,
        }
    }

    pub(crate) fn written_read(&self) -> Option<&WrittenMachineRead> {
        match &self.0 {
            WideWordProducer::Read(_, read) => Some(read),
            _ => None,
        }
    }

    pub(crate) fn from_read(read: WrittenMachineRead) -> Result<Self, WrittenMachineRead> {
        let (point, _, kind) = read.written_read_parts();
        if Self::accepts_read(point, kind) && read.is_registered() {
            Ok(Self(WideWordProducer::Read(
                KernelTerm::from_owned_machine_read(Self::FORMAT, read.clone()),
                read,
            )))
        } else {
            Err(read)
        }
    }

    pub(crate) fn from_written_call(root: KernelTerm) -> Result<Self, KernelTerm> {
        if root.ty() == &KernelType::Program(Self::FORMAT.program_type())
            && root.node().exact_written_call_key().is_some()
        {
            Ok(Self(WideWordProducer::Call(root)))
        } else {
            Err(root)
        }
    }

    pub(in crate::kernel::primitives) fn from_keyed_mixed_call(
        root: KernelTerm,
        key: ExactWrittenKey<'static>,
    ) -> Self {
        debug_assert!(root.ty() == &KernelType::Program(Self::FORMAT.program_type()));
        debug_assert!(matches!(key, ExactWrittenKey::MixedCall(_)));
        Self(WideWordProducer::Atom(root, key))
    }

    pub(crate) fn from_written_operator(root: KernelTerm) -> Result<Self, KernelTerm> {
        if root.ty() != &KernelType::Program(Self::FORMAT.program_type()) {
            return Err(root);
        }
        RetainedArithmeticWord::from_root(root).map(|word| Self(WideWordProducer::Arithmetic(word)))
    }

    pub(crate) fn operand_root(&self) -> &KernelTerm {
        self.0.operand_root()
    }

    /// Return the selected written word for APIs that still take native syntax.
    pub(crate) fn export_written_word(&self) -> Option<OldMachineTerm> {
        KernelTermExport::condition_machine_operand(self.operand_root()).ok()
    }

    pub(crate) fn into_operator_root(self) -> KernelTerm {
        match self.0 {
            WideWordProducer::Read(root, _)
            | WideWordProducer::Call(root)
            | WideWordProducer::Atom(root, _) => root,
            WideWordProducer::Arithmetic(word) => word.into_root(),
        }
    }

    /// Rule C1 on the selected truth of a Boolean byte.
    pub(in crate::kernel) fn from_boolean(word: &RetainedBool) -> Option<Self> {
        let root = KernelTerm::boolean_cast(Self::FORMAT, word.truth());
        Self::from_operator_result(root).ok()
    }

    pub(super) fn accepts_boolean_guard(guard: &KernelTerm) -> bool {
        let mut visited = std::collections::HashSet::new();
        Self::accepts_boolean_guard_in(guard, &mut visited)
    }

    pub(super) fn accepts_boolean_guard_in(
        guard: &KernelTerm,
        visited: &mut std::collections::HashSet<u64>,
    ) -> bool {
        let mut pending = vec![guard];
        let byte = KernelType::Program(ProgramType::UInt8);
        while let Some(node) = pending.pop() {
            if !visited.insert(node.id()) {
                continue;
            }
            crate::instrumentation::record_deterministic_work(1);
            match node.node() {
                KernelTermNode::BoolLiteral(_) | KernelTermNode::Variable(_) => {}
                KernelTermNode::BoolIf { arguments } => pending.extend(arguments),
                KernelTermNode::BoolEqual { arguments } => pending.extend(arguments),
                KernelTermNode::IntegerCompare { .. } => {}
                KernelTermNode::Call { arguments, .. }
                    if arguments.is_empty() || node.written_boolean_application().is_some() => {}
                // A raw Boolean match is interpreted through its UInt8
                // nonzero comparison. Check all arms at their written scope.
                KernelTermNode::Match(matched) if node.ty() == &byte => {
                    if RetainedMatchWord::algebraic_leaf(&matched.arguments[0]).is_none()
                        || matched.arms.iter().any(|arm| {
                            arm.bindings
                                .iter()
                                .any(|binding| RetainedMatchWord::declaration(binding).is_none())
                        })
                    {
                        return false;
                    }
                    pending.extend(&matched.arguments[1..]);
                }
                KernelTermNode::BoolCast {
                    destination: MachineIntegerType::UInt8,
                    operand,
                } if node.ty() == &byte => pending.push(operand),
                KernelTermNode::MachineLiteral(_) if node.ty() == &byte => {}
                kind if node.ty() == &byte
                    && let Some(WrittenWordSlot::Compound(compound)) = kind.written_word_slot()
                    && matches!(
                        compound.parts().first(),
                        Some(WrittenCompoundPart::Match(..))
                    ) =>
                {
                    for part in compound.parts() {
                        crate::instrumentation::record_deterministic_work(1);
                        match part {
                            WrittenCompoundPart::Match(scrutinee, arms)
                                if RetainedMatchWord::algebraic_leaf(
                                    &scrutinee.kernel_operand(),
                                )
                                .is_some()
                                    && arms.iter().all(|arm| {
                                        arm.bindings.iter().all(|binding| {
                                            binding.machine_variable().is_some_and(|name| {
                                                !crate::kernel::is_load_variable(&name)
                                            })
                                        })
                                    }) => {}
                            WrittenCompoundPart::Atom(atom) => match atom.leaf() {
                                WrittenMachineLeaf::Literal(MachineIntegerType::UInt8, _) => {}
                                WrittenMachineLeaf::Variable(name)
                                    if !crate::kernel::is_load_variable(&name) => {}
                                _ => return false,
                            },
                            WrittenCompoundPart::Choice(guard)
                            | WrittenCompoundPart::Leaf(WrittenWordSlot::BoolCast(
                                MachineIntegerType::UInt8,
                                guard,
                                _,
                            )) => pending.push(guard.producer_view().root()),
                            _ => return false,
                        }
                    }
                }
                _ if let Some((_, operands)) = node.machine_predicate_roots() => {
                    for operand in operands {
                        match operand.node() {
                            KernelTermNode::MachineLiteral(_) => {}
                            KernelTermNode::Variable(variable)
                                if !crate::kernel::is_load_variable(variable) => {}
                            kind if operand.ty() == &byte
                                && (matches!(kind, KernelTermNode::Match(_))
                                    || matches!(
                                        kind.written_word_slot(),
                                        Some(WrittenWordSlot::Compound(compound))
                                            if matches!(compound.parts().first(), Some(WrittenCompoundPart::Match(..)))
                                    )) =>
                            {
                                pending.push(operand)
                            }
                            _ if retained_arithmetic_word::has_written_arithmetic_children_in(
                                operand, visited,
                            ) => {}
                            _ => return false,
                        }
                    }
                }
                _ => return false,
            }
        }
        true
    }

    fn accepts_exact_leaf(leaf: &WrittenOperandLeaf) -> bool {
        match leaf.leaf() {
            WrittenMachineLeaf::Literal(carrier, _) => carrier.format().bits() <= 64,
            WrittenMachineLeaf::Variable(variable) => !crate::kernel::is_load_variable(&variable),
            WrittenMachineLeaf::ThreadHandle(_) => true,
        }
    }

    fn accepts_exact_cast(word: &OldMachineTerm) -> bool {
        let mut child = word;
        let mut source = Self::FORMAT;
        while let OldMachineTerm::Cast { value, from, .. } = child {
            source = *from;
            child = value;
        }
        if let OldMachineTerm::IntegerToMachine { destination, .. } = child {
            return *destination == source;
        }
        if matches!(child, OldMachineTerm::IntegerAddress(..)) {
            return source.format().bits() == 64;
        }
        if let OldMachineTerm::MemoryLoad(point, _, kind) = child {
            return point.point().read_version_id().is_some()
                && (LoadKind::of_type(source.program_type()) == Some(*kind)
                    || kind.written_integer_format() == Some(source));
        }
        if matches!(
            child,
            OldMachineTerm::PureFunctionApplication { .. }
                | OldMachineTerm::ClickFunctionApplication { .. }
        ) {
            let root = KernelTerm::owned_written_machine_operand(source, child.clone());
            return retained_arithmetic_word::has_written_arithmetic_children(&root);
        }
        if let OldMachineTerm::RetainedBinary { format, .. } = child
            && source.format().bits() == format.format().bits()
        {
            let root = KernelTerm::owned_written_machine_operand(*format, child.clone());
            return RetainedArithmeticWord::from_cast_source(root).is_ok();
        }
        if let OldMachineTerm::RetainedUnary(unary) = child {
            let root = unary.root();
            let KernelType::Program(ty) = root.ty() else {
                return false;
            };
            return MachineIntegerType::from_program_type(*ty)
                .is_some_and(|format| format.format().bits() == source.format().bits())
                && RetainedArithmeticWord::from_cast_source(root).is_ok();
        }
        WrittenOperandLeaf::from_word(child).is_some_and(|leaf| Self::accepts_exact_leaf(&leaf))
    }

    #[cfg(test)]
    pub(crate) fn from_test_word(word: OldMachineTerm) -> Self {
        Self::from_exact_word(word).expect("test word has a retained wide producer")
    }

    /// Admit an already-written word without changing its constructor or the
    /// selected read. The word is consumed only at this compatibility ingress.
    pub(in crate::kernel) fn from_exact_word(word: OldMachineTerm) -> Option<Self> {
        let format = Self::FORMAT;
        if matches!(word, OldMachineTerm::If { .. }) {
            return RetainedConditionalWord::from_written::<SIGNED>(word);
        }
        if let OldMachineTerm::AlgebraicMatch { scrutinee, arms } = word {
            let root = KernelMatch::from_written_machine_arms(format, &scrutinee, arms).into_term();
            return RetainedMatchWord::from_root::<SIGNED>(&root);
        }
        if let Some(leaf) = WrittenOperandLeaf::from_word(&word) {
            if !Self::accepts_exact_leaf(&leaf) {
                return None;
            }
            // Plain leaves have one typed term identity at this carrier. Only
            // SharedLeaf needs its distinct written constructor on the term.
            let root = match &leaf {
                WrittenOperandLeaf::Literal(literal) => {
                    literal.root().with_machine_observation_type(format)
                }
                WrittenOperandLeaf::Variable(variable) => KernelTerm::variable(
                    KernelType::Program(Self::FORMAT.program_type()),
                    *variable.variable(),
                ),
                WrittenOperandLeaf::Shared(_) => {
                    KernelTerm::from_owned_machine_leaf(format, leaf.clone())
                }
            };
            return Some(Self(WideWordProducer::Atom(
                root,
                ExactWrittenKey::Word(leaf),
            )));
        }
        if let OldMachineTerm::PureApplicationCount(application) = word {
            let root = KernelTerm::application_count(&application);
            return Some(Self(WideWordProducer::Atom(
                root,
                ExactWrittenKey::ApplicationCount(application),
            )));
        }
        if let OldMachineTerm::IntegerAddress(address, declaration) = &word {
            return Self::from_operator_result(KernelTerm::numeric_address_term(
                format,
                address,
                declaration.clone(),
            ))
            .ok();
        }
        if let OldMachineTerm::IntegerToMachine { value, destination } = &word {
            if *destination != format {
                return None;
            }
            return Self::from_integer_conversion(value);
        }
        if let OldMachineTerm::BoolCast { to, value } = &word {
            if *to != format {
                return None;
            }
            let root = KernelTerm::bool_cast(*to, value.kernel_operand()).ok()?;
            return Self::from_operator_result(root).ok();
        }
        if matches!(word, OldMachineTerm::MemoryLoad(..)) {
            return Self::from_read(WrittenMachineRead::from_word(word).ok()?).ok();
        }
        if matches!(word, OldMachineTerm::ClickFunctionApplication { .. }) {
            // The native boundary already has the declared argument envelopes.
            // Read them before preparing the call's independently stored slots.
            let key = ExactWrittenKey::from_native(&word)?;
            let root = KernelTerm::owned_written_machine_operand(format, word);
            return Some(Self::from_keyed_mixed_call(root, key));
        }
        if let OldMachineTerm::Cast {
            spelling,
            from,
            to,
            value,
        } = &word
            && to.format().bits() == 64
            && let Some(leaf @ (WrittenOperandLeaf::Variable(_) | WrittenOperandLeaf::Literal(_))) =
                WrittenOperandLeaf::from_word(value)
            && Self::accepts_exact_leaf(&leaf)
        {
            let operand = KernelTerm::owned_written_machine_operand(*from, value.as_ref().clone());
            let root = KernelTerm::machine_cast_shared(*spelling, *from, *to, operand);
            return Self::from_operator_result(root).ok();
        }
        match &word {
            OldMachineTerm::RetainedBinary { format, .. } if format.format().bits() == 64 => {}
            OldMachineTerm::RetainedUnary(unary)
                if matches!(
                    unary.root().ty(),
                    KernelType::Program(ProgramType::Int64 | ProgramType::UInt64)
                ) => {}
            OldMachineTerm::Cast { to, .. }
                if to.format().bits() == 64 && Self::accepts_exact_cast(&word) => {}
            OldMachineTerm::PureFunctionApplication { .. } => {}
            _ => return None,
        }
        Self::from_operator_result(KernelTerm::owned_written_machine_operand(format, word)).ok()
    }

    /// Admit a selected producer at its existing carrier. In particular an
    /// imported read carries its registered Load while a cold descriptor alone
    /// cannot supply one.
    pub(in crate::kernel) fn from_exact_root(root: &KernelTerm) -> Option<Self> {
        if root.ty() != &KernelType::Program(Self::FORMAT.program_type()) {
            return None;
        }
        let mut root = root;
        while let Some(argument) = root.captured_machine_argument() {
            let Some(producer) = argument.written_root() else {
                return Self::from_exact_word(argument.retained_written_operand()?.clone());
            };
            root = producer;
        }
        if let Some(slot) = root.written_scalar_slot() {
            if slot.is_pointer_integer() {
                return None;
            }
            if !SIGNED && let Some(value) = slot.retained_uint64_payload() {
                return Some(Self(value.0));
            }
        }
        if let KernelTermNode::ImportedScalar(input) = root.node()
            && let Some((carrier, read)) = input.exact_machine_read()
            && carrier == Self::FORMAT
        {
            return Self::from_read(read.clone()).ok();
        }
        if let Some(WrittenWordSlot::Leaf(WrittenOperandLeaf::Variable(variable), _)) =
            root.node().written_word_slot()
            && crate::kernel::is_load_variable(variable.variable())
        {
            return None;
        }
        if let KernelTermNode::Variable(variable) = root.node()
            && crate::kernel::is_load_variable(variable)
        {
            return None;
        }
        Self::from_operator_result(root.clone()).ok()
    }

    pub(in crate::kernel) fn from_integer_conversion(value: &SharedIntegerTerm) -> Option<Self> {
        let root = KernelTerm::integer_to_machine(Self::FORMAT, value.root().clone()).ok()?;
        Self::from_operator_result(root).ok()
    }

    pub(in crate::kernel) fn from_stored(producer: &StoredMachineTerm) -> Option<Self> {
        if producer.format() != Self::FORMAT {
            return None;
        }
        if !SIGNED && let Some(value) = producer.0.retained_uint64_payload() {
            return Some(Self(value.0));
        }
        if let Some(root) = producer.root() {
            return Self::from_exact_root(root);
        }
        let (carrier, read) = producer.exact_written_read()?;
        if carrier != Self::FORMAT {
            return None;
        }
        Self::from_read(read.into_owned()).ok()
    }

    pub(crate) fn from_operator_result(root: KernelTerm) -> Result<Self, KernelTerm> {
        let format = Self::FORMAT;
        let root = root.with_machine_observation_type(format);
        if matches!(root.node(), KernelTermNode::MachineIf { .. }) {
            return RetainedConditionalWord::from_root::<SIGNED>(&root).ok_or(root);
        }
        if matches!(root.node(), KernelTermNode::Match(_)) {
            return RetainedMatchWord::from_root::<SIGNED>(&root).ok_or(root);
        }
        if let KernelTermNode::MachineWordCall { name, arguments } = root.node()
            && arguments.is_empty()
        {
            return Self::from_written_call(KernelTerm::written_word_call(
                format,
                name.clone(),
                [],
            ));
        }
        if let KernelTermNode::ApplicationCount(count) = root.node() {
            let key = ExactWrittenKey::ApplicationCount(count.application.clone());
            return Ok(Self(WideWordProducer::Atom(root, key)));
        }
        if let KernelTermNode::IntegerAddress { address, .. } = root.node() {
            let Ok(address) = address.written() else {
                return Err(root);
            };
            let key = ExactWrittenKey::ProjectedAddress(address.clone());
            return Ok(Self(WideWordProducer::Atom(root, key)));
        }
        if let KernelTermNode::IntegerToMachine {
            destination,
            operand,
        } = root.node()
        {
            if *destination != format {
                return Err(root);
            }
            let key = ExactWrittenKey::IntegerConversion(
                SharedIntegerTerm::from_root(operand.clone()),
                *destination,
            );
            return Ok(Self(WideWordProducer::Atom(root, key)));
        }
        if let KernelTermNode::BoolCast {
            destination,
            operand,
        } = root.node()
        {
            if *destination != format || !Self::accepts_boolean_guard(operand) {
                return Err(root);
            }
            let guard =
                StoredConditionTerm::from_root(operand.clone()).expect("Boolean cast guard");
            return Ok(Self(WideWordProducer::Atom(
                root,
                ExactWrittenKey::BooleanCast(format, guard),
            )));
        }
        // An owned read: its written slot, or, for a descriptor format, the
        // typed descriptor its producer interned at a read-site load.
        let descriptor = matches!(root.node(), KernelTermNode::MemoryLoad { .. });
        if (!descriptor || KernelTerm::owns_reads_as_descriptor(Self::FORMAT))
            && let Some(read) = root.owned_integer_read()
        {
            let (point, _, kind) = read.written_read_parts();
            let admitted = Self::accepts_read(point, kind) && read.is_registered();
            let read = read.into_owned();
            return if admitted {
                Ok(Self(WideWordProducer::Read(root, read)))
            } else {
                Err(root)
            };
        }
        let root = match Self::from_written_operator(root) {
            Ok(word) => return Ok(word),
            Err(root) => root,
        };
        let root = match Self::from_written_call(root) {
            Ok(word) => return Ok(word),
            Err(root) => root,
        };
        if !retained_arithmetic_word::has_written_arithmetic_children(&root) {
            return Err(root);
        }
        let Some(key) = root.exact_written_scalar_atom() else {
            return Err(root);
        };
        Ok(Self(WideWordProducer::Atom(root, key)))
    }

    pub(crate) fn into_stored(self) -> StoredMachineTerm {
        let carrier = Self::FORMAT;
        match self.0 {
            WideWordProducer::Read(_, read) => {
                StoredMachineTerm(RetainedProgramValue::from_machine_read(carrier, read))
            }
            WideWordProducer::Call(root) | WideWordProducer::Atom(root, _) => {
                StoredMachineTerm::from_root(root).expect("wide result")
            }

            WideWordProducer::Arithmetic(word) => {
                StoredMachineTerm::from_root(word.into_root()).expect("wide operator")
            }
        }
    }
}

impl RetainedUInt64 {
    fn is_stored_read(value: &RetainedProgramValue) -> bool {
        value.written_machine_read().is_some_and(|(carrier, read)| {
            let (point, _, kind) = read.written_read_parts();
            carrier == MachineIntegerType::UInt64 && Self::accepts_read(point, kind)
        })
    }

    /// The slice count is an unsigned result with its own registered load.
    /// Ordinary word admission still requires the scalar read kind.
    pub(in crate::kernel) fn from_slice_count_operand(
        operand: MachineOperandView<'_>,
    ) -> Option<Self> {
        let read = match operand {
            MachineOperandView::Old(word) => {
                if let Some(result) = Self::from_exact_word(word.clone()) {
                    return Some(result);
                }
                WrittenMachineRead::from_word(word.clone()).ok()?
            }
            MachineOperandView::Shared(root) => {
                if root.ty() != &KernelType::Program(ProgramType::UInt64) {
                    return None;
                }
                if let Some(result) = Self::from_exact_root(root) {
                    return Some(result);
                }
                match root.node() {
                    KernelTermNode::ImportedScalar(input) => {
                        let (MachineIntegerType::UInt64, read) = input.exact_machine_read()? else {
                            return None;
                        };
                        read.clone()
                    }
                    _ => root.owned_integer_read()?.into_owned(),
                }
            }
        };
        let (point, _, kind) = read.written_read_parts();
        if kind != LoadKind::SliceCount
            || point.read_version_id().is_none()
            || !read.is_registered()
        {
            return None;
        }
        let root = KernelTerm::from_owned_machine_read(MachineIntegerType::UInt64, read.clone());
        Some(Self(WideWordProducer::Read(root, read)))
    }

    pub(crate) fn operator_binary(
        self,
        op: MachineBinaryOp,
        right: KernelTerm,
    ) -> Result<Self, KernelTerm> {
        if !retained_arithmetic_word::has_written_arithmetic_children(&right) {
            return Err(right);
        }
        Self::from_operator_result(retained_arithmetic_word::binary(
            op,
            self.into_operator_root(),
            right,
        ))
    }

    pub(crate) fn operator_logical_binary(
        self,
        op: MachineBinaryOp,
        right: KernelTerm,
    ) -> Result<Self, KernelTerm> {
        let left = self.into_operator_root();
        if !retained_arithmetic_word::has_written_arithmetic_children(&right) {
            return Err(right);
        }
        Self::from_operator_result(retained_arithmetic_word::logical_binary(op, left, right))
    }

    pub(crate) fn operator_complement(self) -> Result<Self, KernelTerm> {
        let operand = self.into_operator_root();
        let format = MachineIntegerType::UInt64;
        let root = if let Some(bits) = retained_arithmetic_word::constant(&operand) {
            KernelTerm::machine_word(format, (!bits).into())
        } else {
            KernelTerm::machine_unary_shared(format, MachineUnaryOp::BitwiseNot, operand)
        };
        Self::from_operator_result(root)
    }

    /// Explicit LP64 projection of an already written pointer's address.
    /// The caller still owns the pointer and its full representation record.
    pub(in crate::kernel) fn from_pointer_address(pointer: &Pointer) -> Self {
        let format = MachineIntegerType::UInt64;
        let address = pointer.address();
        if address == &Address::null() {
            let zero = KernelTerm::machine_word(format, 0);
            return Self::from_operator_result(zero).expect("UInt64 literal");
        }
        let root = KernelTerm::numeric_address_term(
            format,
            address,
            AddressObjectClass::new(pointer.object_class()),
        );
        Self(WideWordProducer::Atom(
            root,
            ExactWrittenKey::ProjectedAddress(address.clone()),
        ))
    }

    /// These written forms pass numeric address admission directly. The
    /// arithmetic case also requires total written output: other typed
    /// arithmetic may contain children that legacy address admission refuses.
    pub(super) fn is_direct_numeric_address_operand(&self) -> bool {
        match &self.0 {
            WideWordProducer::Atom(_, ExactWrittenKey::Word(leaf)) => {
                Self::accepts_exact_leaf(leaf) || matches!(leaf, WrittenOperandLeaf::Variable(_))
            }
            WideWordProducer::Atom(_, ExactWrittenKey::ApplicationCount(_)) => true,
            WideWordProducer::Arithmetic(word) => word.root().has_known_machine_output(),
            _ => false,
        }
    }

    /// A numeric address can preserve a raw load name without selecting any read.
    /// Keep this spelling at the address boundary; general scalar admission
    /// still requires a registered read producer for reserved names.
    pub(in crate::kernel) fn from_numeric_address_word(word: OldMachineTerm) -> Option<Self> {
        if let OldMachineTerm::RetainedVariable(variable) = &word
            && crate::kernel::is_load_variable(variable.variable())
        {
            let leaf = WrittenOperandLeaf::Variable(variable.clone());
            let root =
                KernelTerm::from_owned_machine_leaf(MachineIntegerType::UInt64, leaf.clone());
            return Some(Self(WideWordProducer::Atom(
                root,
                ExactWrittenKey::Word(leaf),
            )));
        }
        if matches!(
            &word,
            OldMachineTerm::RetainedBinary {
                format: MachineIntegerType::UInt64,
                op: MachineBinaryOp::Add,
                ..
            }
        ) {
            let root = KernelTerm::owned_written_machine_operand(MachineIntegerType::UInt64, word);
            return match RetainedArithmeticWord::from_numeric_address_addition(root) {
                Ok(address) => Some(Self(WideWordProducer::Arithmetic(address))),
                Err(root) => Self::from_operator_result(root).ok(),
            };
        }
        Self::from_exact_word(word)
    }
}

impl WideWordProducer {
    fn operand_root(&self) -> &KernelTerm {
        match self {
            Self::Read(root, _) | Self::Call(root) | Self::Atom(root, _) => root,
            Self::Arithmetic(word) => word.root(),
        }
    }

    fn written_key(&self) -> ExactWrittenKey<'_> {
        match self {
            WideWordProducer::Read(_, read) => {
                let (load, kind) = read.identity();
                ExactWrittenKey::Read(load, kind)
            }
            WideWordProducer::Call(root) => {
                root.node().exact_written_call_key().expect("checked call")
            }
            WideWordProducer::Atom(_, key) => key.clone(),
            WideWordProducer::Arithmetic(_) => unreachable!("operator has its own key"),
        }
    }
}

impl PartialEq for WideWordProducer {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (WideWordProducer::Arithmetic(left), WideWordProducer::Arithmetic(right)) => {
                left == right
            }
            (WideWordProducer::Arithmetic(_), _) | (_, WideWordProducer::Arithmetic(_)) => false,
            _ => self.written_key() == other.written_key(),
        }
    }
}

impl Eq for WideWordProducer {}

impl Ord for WideWordProducer {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match (self, other) {
            (WideWordProducer::Arithmetic(left), WideWordProducer::Arithmetic(right)) => {
                left.cmp(right)
            }
            (WideWordProducer::Arithmetic(left), _) => left.rank().cmp(&other.written_key().rank()),
            (_, WideWordProducer::Arithmetic(right)) => {
                self.written_key().rank().cmp(&right.rank())
            }
            _ => self.written_key().cmp(&other.written_key()),
        }
    }
}

impl PartialOrd for WideWordProducer {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl std::hash::Hash for WideWordProducer {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        match self {
            WideWordProducer::Arithmetic(word) => word.hash(state),
            _ => self.written_key().hash(state),
        }
    }
}

impl<const SIGNED: bool> PartialEq for RetainedWord64<SIGNED> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}
impl<const SIGNED: bool> Eq for RetainedWord64<SIGNED> {}
impl<const SIGNED: bool> Ord for RetainedWord64<SIGNED> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0.cmp(&other.0)
    }
}
impl<const SIGNED: bool> PartialOrd for RetainedWord64<SIGNED> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl<const SIGNED: bool> std::hash::Hash for RetainedWord64<SIGNED> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}
impl From<OldMachineTerm> for StoredMachineTerm {
    fn from(value: OldMachineTerm) -> Self {
        Self::new(MachineIntegerType::Int32, value)
    }
}
impl From<u32> for StoredMachineTerm {
    fn from(value: u32) -> Self {
        Self(ExecutionValue::Shared(KernelTerm::int32_literal(value)).into())
    }
}
impl StoredMachineTerm {
    /// Retain a declared machine integer at its written type.
    pub fn variable(format: MachineIntegerType, variable: Variable) -> Self {
        let root = KernelTerm::variable(KernelType::Program(format.program_type()), variable);
        Self(ExecutionValue::Shared(root).into())
    }

    /// The machine read of `address` at this exact execution state, including
    /// when a disjoint store preserved the cell's earlier value.
    pub fn read_at(state: &ExecutionState, address: &Address, format: MachineIntegerType) -> Self {
        let kind = LoadKind::of_type(format.program_type()).expect("machine integer load kind");
        let point = state.program_point().for_exact_read();
        let root = KernelMemoryRead::at(point, address).scalar_operand(format, kind);
        Self(ExecutionValue::Shared(root).into())
    }

    /// Form a comparison of two operands written at the same machine type.
    pub fn compare(&self, relation: CompareRelation, other: &Self) -> Option<StoredConditionTerm> {
        let format = self.format();
        (format == other.format()).then(|| {
            let arguments = [self, other].map(|term| {
                term.producer_root().unwrap_or_else(|| {
                    StoredConditionTerm::machine_predicate_operand(format, term.operand_view())
                })
            });
            StoredConditionTerm(KernelTerm::boolean_comparison_raw(
                format, relation, arguments,
            ))
        })
    }

    /// Own an exact machine producer for a result or descriptor. Its type and
    /// children remain those of the producer, including match and fold binders.
    pub(crate) fn from_root(root: KernelTerm) -> Option<Self> {
        let KernelType::Program(ty) = root.ty() else {
            return None;
        };
        MachineIntegerType::from_program_type(*ty)?;
        Some(Self(ExecutionValue::Shared(root).into()))
    }

    /// Hand a stored operand to execution without constructing a program-value DTO.
    pub(crate) fn into_value(self) -> ExecutionValue {
        self.0.into_value()
    }

    pub(crate) fn new(ty: MachineIntegerType, value: OldMachineTerm) -> Self {
        Self(RetainedProgramValue::from_machine_word(ty, value))
    }
    pub(super) fn from_retained_value(value: &RetainedProgramValue) -> Option<Self> {
        MachineIntegerType::from_program_type(value.program_type())?;
        if value.is_pointer_integer()
            || value
                .root()
                .is_some_and(|root| ExecutionValue::Shared(root.clone()).is_pointer_integer())
        {
            return None;
        }
        Some(Self(value.clone()))
    }

    pub(crate) fn from_value(value: ExecutionValue) -> Option<Self> {
        match value {
            ExecutionValue::Shared(root) => Self::from_root(root),
            ExecutionValue::Native(value) => Some(match value {
                ProgramValue::Int8(payload) => payload.into_stored(),
                ProgramValue::UInt8(payload) => payload.into_stored(),
                ProgramValue::Int16(payload) => payload.into_stored(),
                ProgramValue::UInt16(payload) => payload.into_stored(),
                ProgramValue::Int32(payload) => payload.into_stored(),
                ProgramValue::UInt32(payload) => payload.into_stored(),
                ProgramValue::Int64(payload) => payload.into_stored(),
                ProgramValue::UInt64(payload) => payload.into_stored(),
                ProgramValue::Int128(payload) => payload.into_stored(),
                ProgramValue::UInt128(payload) => payload.into_stored(),
                _ => return None,
            }),
        }
    }
    pub(in crate::kernel) fn from_uint64_read(read: WrittenMachineRead) -> Self {
        Self::from_written_read(MachineIntegerType::UInt64, read)
    }

    pub(in crate::kernel) fn from_written_read(
        carrier: MachineIntegerType,
        read: WrittenMachineRead,
    ) -> Self {
        Self(RetainedProgramValue::from_machine_read(carrier, read))
    }

    pub(in crate::kernel) fn format(&self) -> MachineIntegerType {
        MachineIntegerType::from_program_type(self.0.program_type()).expect("machine descriptor")
    }
    pub(crate) fn as_const(&self) -> Option<u32> {
        if let Some(operation) = self.0.written_leaf_binary() {
            return operation.word32_constant();
        }
        match self.0.written_machine_leaf() {
            Some(WrittenMachineLeaf::Literal(
                MachineIntegerType::Int32 | MachineIntegerType::UInt32,
                bits,
            )) => Some(bits as u32),
            Some(_) => None,
            None => self.operand_view().word32_constant(),
        }
    }
    pub(crate) fn operand_view(&self) -> MachineOperandView<'_> {
        match self.0.written_operand_root() {
            Some(root) => MachineOperandView::Shared(root),
            None => self.old_form().into(),
        }
    }
    pub(crate) fn value(&self) -> &ExecutionValue {
        self.0.value()
    }
    pub(crate) fn root(&self) -> Option<&KernelTerm> {
        self.0.root()
    }

    /// A registered read only when the selected producer actually carries
    /// its original Load: its written read, or an owned read
    /// ([`KernelTerm::owned_integer_read`]). A cached output is not a
    /// registration source, and a cast is a different written producer.
    pub(in crate::kernel) fn exact_written_read(
        &self,
    ) -> Option<(MachineIntegerType, std::borrow::Cow<'_, WrittenMachineRead>)> {
        let (carrier, read) = if let Some((carrier, read)) = self.0.written_machine_read() {
            (carrier, std::borrow::Cow::Borrowed(read))
        } else {
            (self.format(), self.root()?.owned_integer_read()?)
        };
        let (point, _, kind) = read.written_read_parts();
        (point.read_version_id().is_some()
            && (LoadKind::of_type(carrier.program_type()) == Some(kind)
                || kind.written_integer_format() == Some(carrier)))
        .then_some((carrier, read))
    }

    /// Recover an exact retained producer, including an input read whose
    /// native compatibility result has not been requested.
    pub(in crate::kernel::primitives) fn owned_written_read_key(
        &self,
    ) -> Option<ExactWrittenKey<'static>> {
        let (_, read) = self.exact_written_read()?;
        let (load, kind) = read.identity();
        Some(ExactWrittenKey::Read(load, kind))
    }

    /// Recover an exact retained producer, including a cold input read.
    pub(crate) fn producer_root(&self) -> Option<KernelTerm> {
        self.0.producer_root()
    }

    /// The root a rewrite of this word starts from.
    pub(in crate::kernel) fn rewrite_root(&self) -> Option<KernelTerm> {
        self.0.rewrite_root()
    }

    #[cfg(test)]
    pub(crate) fn has_written_output(&self) -> bool {
        self.0.has_written_machine_output()
    }
    pub(in crate::kernel) fn storage_key(
        &self,
    ) -> &crate::kernel::execution_value::storage_keys::ScalarStorageKey {
        use crate::kernel::execution_value::storage_keys::ProgramStorageKey;
        let ProgramStorageKey::Scalar(_, key) = self.0.storage_key() else {
            unreachable!("machine descriptor");
        };
        key
    }

    pub(crate) fn old_form(&self) -> &OldMachineTerm {
        if matches!(
            self.format(),
            MachineIntegerType::Int8
                | MachineIntegerType::UInt8
                | MachineIntegerType::Int16
                | MachineIntegerType::UInt16
                | MachineIntegerType::Int32
                | MachineIntegerType::UInt32
                | MachineIntegerType::Int64
                | MachineIntegerType::UInt64
                | MachineIntegerType::Int128
                | MachineIntegerType::UInt128
        ) {
            return self
                .0
                .legacy_retained_word()
                .expect("written retained machine descriptor");
        }
        match self.0.old_form() {
            ProgramValue::Bool(v) => v.old_form(),
            _ => unreachable!("machine descriptor operand"),
        }
    }
}
impl std::fmt::Debug for StoredMachineTerm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.old_form().fmt(f)
    }
}
impl PartialEq for StoredMachineTerm {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}
impl Eq for StoredMachineTerm {}
impl PartialOrd for StoredMachineTerm {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for StoredMachineTerm {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        if let (Some(left), Some(right)) =
            (self.0.written_leaf_binary(), other.0.written_leaf_binary())
        {
            return left.cmp(right);
        }
        use WrittenMachineLeaf::{Literal, Variable};
        match (
            self.0.written_machine_leaf(),
            other.0.written_machine_leaf(),
        ) {
            (Some(left), Some(right)) => return left.cmp(&right),
            (Some(Literal(..) | Variable(_)), None)
                if other.root().is_none() || other.operand_view().binary().is_some() =>
            {
                return std::cmp::Ordering::Less;
            }
            (None, Some(Literal(..) | Variable(_)))
                if self.root().is_none() || self.operand_view().binary().is_some() =>
            {
                return std::cmp::Ordering::Greater;
            }
            _ => {}
        }
        match (self.root(), other.root()) {
            (Some(a), Some(b)) if a == b => std::cmp::Ordering::Equal,
            _ => self.storage_key().cmp(other.storage_key()),
        }
    }
}
impl std::hash::Hash for StoredMachineTerm {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        if let Some((MachineIntegerType::UInt64, read)) = self.0.written_machine_read() {
            let (load, kind) = read.identity();
            ExactWrittenKey::Read(load, kind).hash(h);
        } else if let Some(atom) = self.0.written_machine_atom() {
            atom.hash(h);
        } else if let Some(arithmetic) = self.0.written_arithmetic() {
            arithmetic.hash(h);
        } else if !self
            .root()
            .is_some_and(|root| root.hash_leaf_binary_as_word(h))
        {
            self.old_form().hash(h);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::hash::{Hash, Hasher};

    #[test]
    fn retained_uint64_admits_written_literals_and_keeps_each_selected_read() {
        let _session = crate::kernel::VerificationSession::enter();
        let state = crate::kernel::ExecutionState::new().begin_function_entry_memory();
        let point = state.program_point();
        let cell = Address::symbolic(Variable(997_574));
        #[derive(Default)]
        struct HashWrites(Vec<Vec<u8>>);
        impl Hasher for HashWrites {
            fn write(&mut self, bytes: &[u8]) {
                self.0.push(bytes.to_vec());
            }
            fn finish(&self) -> u64 {
                unreachable!("compare hasher writes directly")
            }
        }
        fn hash_writes(value: &impl Hash) -> Vec<Vec<u8>> {
            let mut hasher = HashWrites::default();
            value.hash(&mut hasher);
            hasher.0
        }
        for exact_first in [false, true] {
            let exports = KernelTermExport::machine_export_count();
            let points = [exact_first, !exact_first].map(|exact| {
                if exact {
                    point.clone().for_exact_read()
                } else {
                    point.clone().for_indexed_cell_read()
                }
            });
            let words = [
                OldMachineTerm::read_named(points[0].clone(), cell.clone(), LoadKind::Bits64),
                OldMachineTerm::read_named(points[1].clone(), cell.clone(), LoadKind::Bits64),
                OldMachineTerm::uint32_constant(7),
                OldMachineTerm::uint64_constant(7),
                OldMachineTerm::var(Variable(997_575)),
                OldMachineTerm::SharedLeaf(SharedMachineLeaf(KernelTerm::thread_handle(
                    ThreadHandleId(7),
                ))),
            ];
            let retained = words.each_ref().map(|word| {
                RetainedUInt64::from_exact_word(word.clone()).expect("retained test producer")
            });
            for (i, value) in retained.iter().enumerate() {
                assert_eq!(hash_writes(value), hash_writes(&words[i]));
                for (j, other) in retained.iter().enumerate() {
                    assert_eq!(value == other, words[i] == words[j]);
                    assert_eq!(value.cmp(other), words[i].cmp(&words[j]));
                }
            }

            let stored = words.each_ref().map(|word| {
                StoredMachineTerm::from_value(
                    ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(
                        word.clone(),
                    ))
                    .into(),
                )
                .expect("admitted descriptor")
            });
            assert!(
                stored
                    .iter()
                    .all(|operand| operand.format() == MachineIntegerType::UInt64)
            );
            assert_eq!(stored[0].storage_key(), stored[1].storage_key());
            let roots = [&stored[0], &stored[1]].map(|value| value.producer_root().unwrap());
            assert_ne!(roots[0], roots[1]);
            assert_eq!(retained[0], retained[1]);
            let mut selections = std::collections::BTreeSet::new();
            assert!(selections.insert(retained[0].clone()));
            assert!(!selections.insert(retained[1].clone()));
            let retained_first = selections.first().unwrap().clone().into_stored();
            let retained_root = retained_first.producer_root().unwrap();
            let (selected, _, _) = retained_root.borrowed_read_descriptor().unwrap();
            assert!(selected.written_read_key() == points[0].written_read_key());

            for (index, root) in roots.iter().enumerate() {
                let (selected, address, kind) = root.borrowed_read_descriptor().unwrap();
                assert!(selected.written_read_key() == points[index].written_read_key());
                assert_eq!(
                    (address, kind, kind.byte_width()),
                    (&cell, LoadKind::Bits64, 8)
                );
                assert!(!root.has_cached_machine_leaf());
                assert_eq!(hash_writes(&stored[index]), hash_writes(&words[index]));
                assert!(
                    StoredProgramValue::from(stored[index].clone())
                        .machine_literal()
                        .is_none()
                );
                assert!(!stored[index].has_written_output());
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports);

            for (index, value) in stored[..2].iter().enumerate() {
                assert_eq!(value.old_form(), &words[index]);
                assert!(value.has_written_output());
            }
        }

        let retained = RetainedUInt64::literal(7);
        let complete = ProgramValue::UInt64(retained.clone()).complete_word(cell.clone());
        assert!(complete.written_integer_operand().is_none());
        assert_eq!(complete.numeric_value(), &ProgramValue::UInt64(retained));
        let signed = ProgramValue::int64_literal(7);
        assert!(matches!(
            signed.written_integer_operand(),
            Some((MachineIntegerType::Int64, _))
        ));
        let address_word = OldMachineTerm::object_pointer_address(cell.clone(), None);
        let ProgramValue::UInt64(projected) =
            crate::kernel::api::uint64(address_word.clone()).expect("explicit numeric address")
        else {
            panic!("numeric address must remain a plain word");
        };
        assert_eq!(projected.export_written_word(), Some(address_word));
        for kind in [LoadKind::Int32, LoadKind::SliceCount] {
            let word =
                OldMachineTerm::read_named(point.clone().for_exact_read(), cell.clone(), kind);
            assert!(RetainedUInt64::from_exact_word(word).is_none());
        }
    }

    #[test]
    fn symbolic_uint64_writer_admits_the_original_registered_read() {
        let _session = crate::kernel::VerificationSession::enter();
        let state = crate::kernel::ExecutionState::new().begin_function_entry_memory();
        let site = state.program_point();
        let kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
        let address = Address::symbolic(Variable(997_576));
        let selected = site
            .point_for_read(&address, kind)
            .unwrap_or_else(|| site.clone().for_exact_read());
        let exports = KernelTermExport::machine_export_count();
        let retained = site.symbolic_uint64_read(&address);
        let WideWordProducer::Read(_, held) = &retained.0 else {
            panic!("symbolic writer must supply its own registered read");
        };
        let (point, written_address, written_kind) = held.written_read_parts();
        assert!(point.written_read_key() == selected.written_read_key());
        assert_eq!((written_address, written_kind), (&address, kind));
        assert_eq!(
            crate::kernel::eval::read_access_width(point, &address, kind),
            Some(8)
        );
        let value =
            crate::kernel::eval::symbolic_load_value(&site, &address, ProgramType::UInt64).unwrap();
        let ProgramValue::UInt64(payload) = &value else {
            panic!("symbolic writer must wrap the retained UInt64 directly");
        };
        assert_eq!(payload, &retained);
        let stored = value.into_written_integer().ok().unwrap();
        assert_eq!(stored.format(), MachineIntegerType::UInt64);
        assert!(!stored.has_written_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        let count = WrittenMachineRead::named(selected, Box::new(address), LoadKind::SliceCount);
        let identity = count.identity();
        let rejected = RetainedUInt64::from_read(count).unwrap_err();
        assert_eq!(rejected.identity(), identity);
    }

    #[test]
    fn retained_uint64_variable_and_literal_roots_match_written_words() {
        let _session = crate::kernel::VerificationSession::enter();
        for (word, root) in [
            (
                OldMachineTerm::var(crate::kernel::Variable(996_301)),
                crate::kernel::test_terms::machine_variable(
                    MachineIntegerType::UInt64,
                    crate::kernel::Variable(996_301),
                ),
            ),
            (
                OldMachineTerm::uint64_constant(u64::MAX - 7),
                crate::kernel::test_terms::uint64_literal(u64::MAX - 7),
            ),
        ] {
            let from_word = RetainedUInt64::from_exact_word(word).unwrap();
            let from_root = RetainedUInt64::from_exact_root(&root).unwrap();
            assert_eq!(from_word, from_root);
            assert_eq!(from_word.operand_root(), &root);
        }
    }

    #[test]
    fn retained_uint64_slice_count_keeps_application_identity_and_its_own_read() {
        let _session = crate::kernel::VerificationSession::enter();
        let application = SharedPureApplication::intern("unsigned_slice".into(), vec![]);
        let native = OldMachineTerm::PureApplicationCount(application.clone());
        let root = KernelTerm::application_count(&application);
        let exports = KernelTermExport::machine_export_count();
        let from_word = RetainedUInt64::from_exact_word(native.clone()).unwrap();
        let from_root = RetainedUInt64::from_exact_root(&root).unwrap();
        assert_eq!(from_word, from_root);
        assert_eq!(from_root.operand_root(), &root);
        let incremented = from_root
            .clone()
            .operator_binary(
                MachineBinaryOp::Add,
                KernelTerm::machine_word(MachineIntegerType::UInt64, 1),
            )
            .unwrap();
        let KernelTermNode::MachineBinary { arguments, .. } = incremented.operand_root().node()
        else {
            panic!("slice count must remain an arithmetic operand");
        };
        assert_eq!(arguments[0], root);

        let hash = |value: &dyn Fn(&mut std::collections::hash_map::DefaultHasher)| {
            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            value(&mut hasher);
            std::hash::Hasher::finish(&hasher)
        };
        assert_eq!(
            hash(&|hasher| std::hash::Hash::hash(&native, hasher)),
            hash(&|hasher| std::hash::Hash::hash(&from_root, hasher)),
        );

        let point = crate::kernel::ExecutionState::new()
            .program_point()
            .for_exact_read();
        let address = Address::symbolic(Variable(997_581));
        let read = WrittenMachineRead::named(point, Box::new(address), LoadKind::SliceCount);
        let count = RetainedUInt64::from_slice_count_operand(MachineOperandView::Old(
            &read.clone().into_word(),
        ))
        .unwrap();
        assert_eq!(count.written_read().unwrap().identity(), read.identity());
        assert!(RetainedUInt64::from_read(read).is_err());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_machine_results_keep_match_and_fold_producers() {
        let _session = crate::kernel::VerificationSession::enter();
        let fold = OldMachineTerm::RangeFold {
            start: Box::new(0u32.into()),
            end: Box::new(2u32.into()),
            initial: Box::new(7u32.into()),
            accumulator: Variable(10994021),
            item: Variable(10994022),
            body: Box::new(OldMachineTerm::var(Variable(10994021))),
        };
        let matched = OldMachineTerm::AlgebraicMatch {
            scrutinee: Box::new(KernelMatch::test_scrutinee(vec![])),
            arms: vec![AlgebraicBitvectorMatchArm {
                variant: "Arm".into(),
                bindings: vec![],
                body: OldMachineTerm::uint64_constant(7),
                binding_names: Default::default(),
            }],
        };
        for (format, word) in [
            (MachineIntegerType::Int32, fold),
            (MachineIntegerType::UInt64, matched),
        ] {
            let root = KernelTermImport::default().machine(format, &word);
            assert!(matches!(
                root.node(),
                KernelTermNode::Fold(_) | KernelTermNode::Match(_)
            ));
            let before = KernelTermExport::machine_export_count();
            let result = StoredMachineTerm::from_root(root.clone()).unwrap();
            assert!(
                matches!(result.operand_view(), MachineOperandView::Shared(view) if view == &root)
            );
            assert_eq!(result.into_value().shared(), Some(&root));
            let argument = PureFunctionArgument::SharedMachine(
                SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap(),
            );
            assert_eq!(KernelTermImport::default().argument(&argument), root);
            assert_eq!(KernelTermExport::machine_export_count(), before);
            assert!(!root.has_cached_native_argument());
        }
        assert!(StoredMachineTerm::from_root(KernelTerm::boolean_literal(true)).is_none());
    }

    #[test]
    fn hashing_and_ordering_read_descriptors_keep_sibling_outputs_cold() {
        let _session = crate::kernel::VerificationSession::enter();
        let point = crate::kernel::ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let addr = Address::symbolic(Variable(997552));
        for exact_first in [true, false] {
            let [first, second] = [exact_first, !exact_first].map(|exact| {
                let at = if exact {
                    point.clone().for_exact_read()
                } else {
                    point.clone().for_indexed_cell_read()
                };
                let native = OldMachineTerm::read_named(at, addr.clone(), LoadKind::Bits64);
                let stored = StoredMachineTerm::new(MachineIntegerType::UInt64, native.clone());
                let wrapped = StoredMachineTerm::from_value(
                    ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(
                        native.clone(),
                    ))
                    .into(),
                )
                .unwrap();
                fn hash(value: &impl Hash) -> u64 {
                    let mut state = std::collections::hash_map::DefaultHasher::new();
                    value.hash(&mut state);
                    state.finish()
                }
                assert_eq!(hash(&native), hash(&stored));
                assert_eq!(stored, wrapped);
                assert_eq!(hash(&stored), hash(&wrapped));
                assert_eq!(stored.producer_root(), wrapped.producer_root());
                assert!(!wrapped.has_written_output());
                stored
            });
            assert_eq!(first.cmp(&second), std::cmp::Ordering::Equal);
            assert!(!first.0.has_written_machine_output());
            assert!(!second.0.has_written_machine_output());
            for (stored, exact) in [(second, !exact_first), (first, exact_first)] {
                let OldMachineTerm::MemoryLoad(at, _, _) = stored.old_form() else {
                    panic!("stored read")
                };
                assert_eq!(at.is_exact_read(), exact);
            }
        }
    }

    #[test]
    fn hashing_a_quantity_addition_keeps_both_written_leaves_on_their_roots() {
        let _session = crate::kernel::VerificationSession::enter();
        fn hash(word: &impl Hash) -> u64 {
            let mut h = std::collections::hash_map::DefaultHasher::new();
            word.hash(&mut h);
            h.finish()
        }
        let format = MachineIntegerType::Int32;
        let variable = OldMachineTerm::var(Variable(10994061));
        let literal = OldMachineTerm::uint32_constant(u32::MAX);
        for (left, right) in [(variable.clone(), literal.clone()), (literal, variable)] {
            let native = OldMachineTerm::written_binary(
                format,
                MachineBinaryOp::Add,
                left.clone(),
                right.clone(),
            );
            let root = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [
                    KernelTerm::from_written_machine_leaf(format, &left).unwrap(),
                    KernelTerm::from_written_machine_leaf(format, &right).unwrap(),
                ],
            );
            let field = StoredMachineTerm::from_root(root.clone()).unwrap();
            let before = KernelTermExport::machine_export_count();
            assert_eq!(hash(&field), hash(&native));
            assert_eq!(KernelTermExport::machine_export_count(), before);
            assert!(!root.has_cached_native_argument());
        }
    }

    #[test]
    fn hashing_a_compound_descriptor_keeps_its_written_output_cold() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let native = OldMachineTerm::written_binary(
            format,
            MachineBinaryOp::Add,
            OldMachineTerm::written_unary(
                format,
                MachineUnaryOp::BitwiseNot,
                OldMachineTerm::var(Variable(10994062)),
            ),
            OldMachineTerm::constant(7),
        );
        let descriptor = StoredMachineTerm::new(format, native.clone());
        fn hash(word: &impl Hash) -> u64 {
            let mut state = std::hash::DefaultHasher::new();
            word.hash(&mut state);
            state.finish()
        }
        assert_eq!(hash(&descriptor), hash(&native));
        assert!(!descriptor.0.has_written_machine_output());
        assert_eq!(descriptor.old_form(), &native);
    }

    #[test]
    fn native_descriptor_machine_inputs_keep_exact_syntax_and_hash() {
        let _session = crate::kernel::VerificationSession::enter();
        fn hash(v: &impl Hash) -> u64 {
            let mut h = std::collections::hash_map::DefaultHasher::new();
            v.hash(&mut h);
            h.finish()
        }
        let values = [
            OldMachineTerm::constant(7),
            OldMachineTerm::uint32_constant(7),
            OldMachineTerm::uint64_constant(7),
            OldMachineTerm::var(Variable(10993613)),
        ];
        for ty in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
            for value in &values {
                let stored = StoredMachineTerm::new(ty, value.clone());
                let wrapped = StoredMachineTerm::from_value(
                    crate::kernel::wrap_exact_machine_value(ty, value.clone())
                        .expect("written test value")
                        .into(),
                )
                .unwrap();
                assert_eq!(stored, wrapped);
                let root = stored.root().expect("typed descriptor leaf");
                assert_eq!(root.ty(), &KernelType::Program(ty.program_type()));
                assert_eq!(
                    stored.operand_view().written_leaf(),
                    MachineOperandView::from(value).written_leaf()
                );
                assert_eq!(hash(&stored), hash(value));
                assert!(!root.has_cached_native_argument());
                assert_eq!(stored.old_form(), value);
                assert_eq!(format!("{stored:?}"), format!("{value:?}"));
                for other in &values {
                    let other_stored = StoredMachineTerm::new(ty, other.clone());
                    assert_eq!(stored == other_stored, value == other);
                    assert_eq!(stored.cmp(&other_stored), value.cmp(other));
                }
            }
        }
    }
}

/// Exact program payload storage for protocol values and native output DTOs.
#[derive(Clone)]
pub struct StoredProgramValue(RetainedProgramValue);
impl From<StoredMachineTerm> for StoredProgramValue {
    fn from(value: StoredMachineTerm) -> Self {
        Self(value.0)
    }
}
impl From<RetainedProgramValue> for StoredProgramValue {
    fn from(value: RetainedProgramValue) -> Self {
        Self(value)
    }
}
impl From<ProgramValue> for StoredProgramValue {
    fn from(value: ProgramValue) -> Self {
        Self(value.into())
    }
}
impl From<crate::kernel::StoredExecutionValue> for StoredProgramValue {
    fn from(value: crate::kernel::StoredExecutionValue) -> Self {
        Self(value.into_value().into())
    }
}
impl From<ExecutionValue> for StoredProgramValue {
    fn from(value: ExecutionValue) -> Self {
        Self(
            crate::kernel::StoredExecutionValue::from(value)
                .into_value()
                .into(),
        )
    }
}
impl From<StoredProgramValue> for ProgramValue {
    fn from(value: StoredProgramValue) -> Self {
        value.0.into_native_compat()
    }
}
impl PartialEq<ProgramValue> for StoredProgramValue {
    fn eq(&self, other: &ProgramValue) -> bool {
        match self.value() {
            ExecutionValue::Native(value) => value == other,
            value => value.same_written_value(&ExecutionValue::Native(other.clone())),
        }
    }
}
impl StoredProgramValue {
    pub(crate) fn retained(&self) -> &RetainedProgramValue {
        &self.0
    }

    pub(crate) fn program_type(&self) -> ProgramType {
        self.0.program_type()
    }

    pub(crate) fn producer_root(&self) -> Option<KernelTerm> {
        self.0.producer_root()
    }

    pub(crate) fn pointer(&self) -> Option<&Pointer> {
        if MachineIntegerType::from_program_type(self.program_type()).is_some() {
            return None;
        }
        self.value().pointer()
    }

    pub(crate) fn machine_literal(&self) -> Option<MachineIntegerConstant> {
        if let Some(leaf) = self.0.written_machine_leaf() {
            let WrittenMachineLeaf::Literal(format, bits) = leaf else {
                return None;
            };
            let carrier = MachineIntegerType::from_program_type(self.program_type())?;
            return KernelMachineLiteral::from_term_bits(format, bits).constant_at(carrier);
        }
        if RetainedUInt64::is_stored_read(&self.0) {
            return None;
        }
        let (format, word) = self.value().written_machine()?;
        word.written_input_view()
            .written_literal()?
            .constant_at(format)
    }

    pub(crate) fn int32_word(&self) -> Option<MachineOperandView<'_>> {
        self.machine_word(MachineIntegerType::Int32)
    }
    pub(crate) fn machine_word(
        &self,
        expected: MachineIntegerType,
    ) -> Option<MachineOperandView<'_>> {
        let (format, word) = self.value().written_machine()?;
        (format == expected).then(|| word.written_input_view())
    }
    pub(crate) fn value(&self) -> &ExecutionValue {
        self.0.value()
    }
    pub(crate) fn root(&self) -> Option<&KernelTerm> {
        self.0.root()
    }
    pub(crate) fn old_form(&self) -> &ProgramValue {
        self.0.old_form()
    }
}

/// An exact native Integer field, or an already-produced common Integer.
#[derive(Clone)]
pub struct StoredIntegerTerm(StoredInteger);
#[derive(Clone)]
enum StoredInteger {
    Input(Arc<IntegerTerm>),
    Shared(KernelTerm),
}
impl From<IntegerTerm> for StoredIntegerTerm {
    fn from(value: IntegerTerm) -> Self {
        if let Some(root) = value.mathematical_root() {
            Self(StoredInteger::Shared(root))
        } else {
            Self(StoredInteger::Input(Arc::new(value)))
        }
    }
}
impl StoredIntegerTerm {
    pub(crate) fn from_root(root: KernelTerm) -> Option<Self> {
        (root.ty() == &KernelType::Integer).then(|| Self(StoredInteger::Shared(root)))
    }
    pub(crate) fn root(&self) -> Option<&KernelTerm> {
        match &self.0 {
            StoredInteger::Input(_) => None,
            StoredInteger::Shared(root) => Some(root),
        }
    }
    pub(crate) fn into_shared(self) -> SharedIntegerTerm {
        match self.0 {
            StoredInteger::Shared(root) => SharedIntegerTerm::from_root(root),
            StoredInteger::Input(value) => Arc::unwrap_or_clone(value).into(),
        }
    }

    fn exact_key(&self) -> super::integer::IntegerShallowKey {
        self.root()
            .and_then(KernelTerm::integer_exact_key)
            .unwrap_or_else(|| self.old_form().shallow_key())
    }

    pub(crate) fn old_form(&self) -> &IntegerTerm {
        match &self.0 {
            StoredInteger::Input(value) => value,
            StoredInteger::Shared(root) => {
                root.integer_native_compat().expect("Integer field output")
            }
        }
    }
    pub(crate) fn into_native_compat(self) -> IntegerTerm {
        match self.0 {
            StoredInteger::Input(value) => {
                Arc::try_unwrap(value).unwrap_or_else(|value| (*value).clone())
            }
            StoredInteger::Shared(root) => root
                .integer_native_compat()
                .expect("Integer field output")
                .clone(),
        }
    }
}

/// Exact algebraic field input and retained algebraic expression output.
#[derive(Clone)]
pub struct StoredAlgebraicTerm(StoredAlgebraic);
#[derive(Clone)]
enum StoredAlgebraic {
    Input(Arc<AlgebraicInput>),
    Shared(KernelTerm),
}
/// An exact algebraic field input and its storage key, built once.
struct AlgebraicInput {
    term: AlgebraicTerm,
    key: std::sync::OnceLock<AlgebraicStorageKey>,
}
use crate::kernel::execution_value::storage_keys::AlgebraicStorageKey;
impl From<AlgebraicTerm> for StoredAlgebraicTerm {
    fn from(value: AlgebraicTerm) -> Self {
        Self(StoredAlgebraic::Input(Arc::new(AlgebraicInput {
            term: value,
            key: std::sync::OnceLock::new(),
        })))
    }
}
impl StoredAlgebraicTerm {
    pub(in crate::kernel) fn kernel_operand(&self) -> KernelTerm {
        self.root().cloned().unwrap_or_else(|| {
            KernelTermImport::for_exact_field_inputs().algebraic(self.old_form())
        })
    }

    pub(crate) fn from_root(root: KernelTerm) -> Option<Self> {
        matches!(root.ty(), KernelType::Algebraic(_)).then(|| Self(StoredAlgebraic::Shared(root)))
    }
    pub(crate) fn root(&self) -> Option<&KernelTerm> {
        match &self.0 {
            StoredAlgebraic::Input(_) => None,
            StoredAlgebraic::Shared(root) => Some(root),
        }
    }
    pub(crate) fn into_native_compat(self) -> AlgebraicTerm {
        match self.0 {
            StoredAlgebraic::Input(value) => match Arc::try_unwrap(value) {
                Ok(input) => input.term,
                Err(value) => value.term.clone(),
            },
            StoredAlgebraic::Shared(root) => KernelTermExport::default()
                .algebraic(&root)
                .expect("algebraic field output"),
        }
    }
    pub(crate) fn algebraic_type(&self) -> &AlgebraicType {
        match &self.0 {
            StoredAlgebraic::Input(value) => &value.term.algebraic_type,
            StoredAlgebraic::Shared(root) => match root.ty() {
                KernelType::Algebraic(ty) => ty,
                _ => unreachable!("stored algebraic type"),
            },
        }
    }
    /// The structural storage key this term orders and hashes by: the
    /// shared root's key, or the input's, built once. Both read native
    /// algebraic order without exporting a shared root.
    pub(in crate::kernel) fn storage_key(&self) -> AlgebraicStorageKey {
        use crate::kernel::execution_value::storage_keys::algebraic_for_root;
        match &self.0 {
            StoredAlgebraic::Input(value) => value
                .key
                .get_or_init(|| AlgebraicStorageKey::native(&value.term))
                .clone(),
            StoredAlgebraic::Shared(root) => algebraic_for_root(root),
        }
    }
    pub(crate) fn old_form(&self) -> &AlgebraicTerm {
        match &self.0 {
            StoredAlgebraic::Input(value) => &value.term,
            StoredAlgebraic::Shared(root) => root
                .algebraic_native_term()
                .expect("algebraic field output"),
        }
    }
}

/// A logical Boolean field retains its typed kernel root.
#[derive(Clone)]
pub struct StoredConditionTerm(KernelTerm);
fn is_literal_or_variable(term: &OldMachineTerm) -> bool {
    matches!(
        term,
        OldMachineTerm::RetainedLiteral(_) | OldMachineTerm::RetainedVariable(_)
    )
}

fn is_machine_atom(term: &OldMachineTerm) -> bool {
    is_literal_or_variable(term) || matches!(term, OldMachineTerm::SharedLeaf(_))
}

/// Import the written arithmetic tree bottom-up. The result carrier is selected
/// by the parent, and may differ from the operator's own signedness.
fn written_arithmetic_operand(
    result: MachineIntegerType,
    term: &OldMachineTerm,
    import: &mut KernelTermImport,
    mut retain_numeric_import: bool,
) -> Option<KernelTerm> {
    use MachineOperandView as V;
    enum Frame<'a> {
        Visit(MachineIntegerType, V<'a>),
        Remember(u64, MachineIntegerType),
        Binary(MachineIntegerType, MachineIntegerType, MachineBinaryOp),
        Cast(
            MachineIntegerType,
            MachineCastSpelling,
            MachineIntegerType,
            MachineIntegerType,
        ),
    }
    let view = V::from(term);
    if is_machine_atom(term)
        || view.binary().is_some_and(|(_, _, operands)| {
            operands
                .iter()
                .all(|operand| operand.written_leaf().is_some())
        })
    {
        return Some(import.machine(result, term));
    }
    let mut pending = vec![Frame::Visit(result, view)];
    let mut operands: Vec<KernelTerm> = Vec::new();
    let mut imported = std::collections::HashMap::<(u64, MachineIntegerType), KernelTerm>::new();
    while let Some(frame) = pending.pop() {
        match frame {
            Frame::Remember(id, result) => {
                imported.insert((id, result), operands.last()?.clone());
            }
            Frame::Visit(result, operand) => {
                if let V::Shared(root) = operand {
                    if let Some(done) = imported.get(&(root.id(), result)) {
                        operands.push(done.clone());
                        continue;
                    }
                    pending.push(Frame::Remember(root.id(), result));
                }
                if let Some((format, op, [left, right])) = operand.binary() {
                    crate::instrumentation::record_deterministic_work(1);
                    pending.push(Frame::Binary(result, format, op));
                    pending.push(Frame::Visit(right.binary_right_format(op, format), right));
                    pending.push(Frame::Visit(format, left));
                } else if let Some((encoding, from, to, value)) = operand.cast() {
                    if encoding
                        .legacy_formats()
                        .is_some_and(|pair| pair != (from, to))
                    {
                        return None;
                    }
                    crate::instrumentation::record_deterministic_work(1);
                    pending.push(Frame::Cast(result, encoding, from, to));
                    pending.push(Frame::Visit(from, value));
                } else if operand.unary().is_some() {
                    retain_numeric_import = false;
                    operands.push(KernelTerm::retained_machine_operand(result, operand));
                } else if let Some(id) = operand.variable() {
                    retain_numeric_import &= !crate::kernel::is_load_variable(id);
                    operands.push(KernelTerm::variable(
                        KernelType::Program(result.program_type()),
                        *id,
                    ));
                } else if operand.written_leaf().is_some() {
                    operands.push(KernelTerm::retained_machine_operand(result, operand));
                } else {
                    return None;
                }
            }
            Frame::Binary(result, format, op) => {
                let right = operands.pop().expect("right arithmetic operand");
                let left = operands.pop().expect("left arithmetic operand");
                operands.push(KernelTerm::machine_binary_shared_as(
                    result,
                    format,
                    op,
                    [left, right],
                ));
            }
            Frame::Cast(result, encoding, source, destination) => {
                let operand = operands.pop().expect("cast operand");
                operands.push(KernelTerm::intern(
                    KernelType::Program(result.program_type()),
                    KernelTermNode::MachineCast {
                        encoding,
                        source,
                        destination,
                        operand,
                    },
                ));
            }
        }
    }
    let root = operands.pop()?;
    if retain_numeric_import {
        // A wide equality files its numeric endpoints on admission. In this
        // fragment only a load name can give the numeric import a different
        // reading from the exact written root.
        SharedMachineIntegerTerm::remember_arithmetic_root(result, term, root.clone());
    }
    Some(root)
}

fn written_machine_comparison(
    format: MachineIntegerType,
    relation: CompareRelation,
    operands: [&OldMachineTerm; 2],
    import: &mut KernelTermImport,
) -> Option<KernelTerm> {
    if !operands.iter().all(|term| {
        is_machine_atom(term)
            || matches!(
                term,
                OldMachineTerm::RetainedUnary(_)
                    | OldMachineTerm::RetainedBinary { .. }
                    | OldMachineTerm::Cast { .. }
            )
    }) {
        return None;
    }
    let wide_equality = relation == CompareRelation::Equal && format.format().bits() == 64;
    let mut operand = |term| written_arithmetic_operand(format, term, import, wide_equality);
    let [left, right] = operands;
    let arguments = [operand(left)?, operand(right)?];
    crate::instrumentation::record_deterministic_work(1);
    Some(KernelTerm::boolean_comparison_raw(
        format, relation, arguments,
    ))
}

/// Exact operands of a stored pointer-domain equality, in written order.
pub(crate) enum PointerEquality<'a> {
    Address(&'a [SharedAddress; 2]),
    Offset(&'a [SharedAddressOffset; 2]),
    Pointer(&'a [SharedPointer; 2]),
}

impl ConditionFacts {
    pub(in crate::kernel) fn literal_value(&self, literal: bool) -> Option<bool> {
        self.get_atomic(ConditionIdentity::Constant(literal))
    }

    pub(in crate::kernel) fn written_overflow_value(
        &self,
        format: MachineIntegerType,
        op: OverflowOperation,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> Option<bool> {
        self.get_atomic(ConditionIdentity::machine_predicate(
            BitvectorComparisonOp::Overflows(format, op),
            [left, right],
        ))
    }
}

/// Borrowed operands at interfaces shared with written condition producers.
#[derive(Clone, Copy)]
pub(crate) enum WrittenPointerEquality<'a> {
    Address([&'a Address; 2]),
    Offset([&'a AddressOffset; 2]),
    Pointer([&'a Pointer; 2]),
}

impl<'a> WrittenPointerEquality<'a> {
    pub(in crate::kernel) fn stored(self) -> StoredConditionTerm {
        let root = match self {
            Self::Address(pair) => KernelTerm::address_equal_raw(pair.map(|a| a.shared().clone())),
            Self::Offset(pair) => {
                KernelTerm::address_offset_equal_raw(pair.map(|a| a.shared().clone()))
            }
            Self::Pointer(pair) => KernelTerm::pointer_equal_raw(pair.map(|p| p.shared().clone())),
        };
        StoredConditionTerm(root)
    }

    fn identity(self) -> ConditionIdentity<'a> {
        match self {
            Self::Address([a, b]) => ConditionIdentity::AddressEqual(a, b),
            Self::Offset([a, b]) => ConditionIdentity::AddressOffsetEqual(a, b),
            Self::Pointer([a, b]) => ConditionIdentity::PointerEqual(a, b),
        }
    }
    pub(in crate::kernel) fn reversed(self) -> Self {
        match self {
            Self::Address([a, b]) => Self::Address([b, a]),
            Self::Offset([a, b]) => Self::Offset([b, a]),
            Self::Pointer([a, b]) => Self::Pointer([b, a]),
        }
    }

    pub(in crate::kernel) fn written_constant(self) -> Option<bool> {
        match self {
            Self::Address([a, b]) => a
                .shared()
                .equality_value(b.shared(), SharedAddressOffset::written_constant),
            Self::Offset([a, b]) => a
                .shared()
                .equality_value(b.shared(), SharedAddressOffset::written_constant),
            Self::Pointer(_) => None,
        }
    }

    pub(in crate::kernel) fn exact_value(self, facts: &ConditionFacts) -> Option<bool> {
        facts.get_atomic(self.identity())
    }

    /// Exact fact lookup uses the same constant folding as the reversed
    /// address and offset constructors. Full pointer equality stays as written.
    pub(in crate::kernel) fn reversed_exact_value(self, facts: &ConditionFacts) -> Option<bool> {
        let reversed = self.reversed();
        let constant = reversed.written_constant();
        let key = constant.map_or_else(|| reversed.identity(), ConditionIdentity::Constant);
        facts.get_atomic(key)
    }
}

impl PointerEquality<'_> {
    pub(in crate::kernel) fn atomic_key(&self) -> AtomicConditionKey {
        self.with_written(|pair| match pair {
            WrittenPointerEquality::Address(pair) => {
                AtomicConditionKey::AddressEquality(pair.map(Clone::clone))
            }
            WrittenPointerEquality::Offset(pair) => {
                AtomicConditionKey::OffsetEquality(pair.map(Clone::clone))
            }
            WrittenPointerEquality::Pointer(pair) => {
                AtomicConditionKey::PointerEquality(pair.map(Clone::clone))
            }
        })
    }

    pub(crate) fn with_written<R>(&self, read: impl FnOnce(WrittenPointerEquality<'_>) -> R) -> R {
        match self {
            Self::Address(pair) => read(WrittenPointerEquality::Address(
                pair.each_ref()
                    .map(|a| a.written().expect("written address")),
            )),
            Self::Offset(pair) => {
                read(WrittenPointerEquality::Offset(pair.each_ref().map(|a| {
                    AddressOffset::try_from_ref(a).expect("written offset")
                })))
            }
            Self::Pointer(pair) => {
                let written = pair
                    .each_ref()
                    .map(|p| p.export().expect("written pointer"));
                read(WrittenPointerEquality::Pointer(written.each_ref()))
            }
        }
    }
    pub(crate) fn is_reflexive(&self) -> bool {
        match self {
            Self::Address([a, b]) => a.syntax_equal(b),
            Self::Offset([a, b]) => a.syntax_equal(b),
            Self::Pointer([a, b]) => a.condition_syntax_equal(b),
        }
    }

    pub(crate) fn mirrored(&self) -> StoredConditionTerm {
        let root = match self {
            Self::Address([a, b]) => KernelTerm::address_equal_raw([b.clone(), a.clone()]),
            Self::Offset([a, b]) => KernelTerm::address_offset_equal_raw([b.clone(), a.clone()]),
            Self::Pointer([a, b]) => KernelTerm::pointer_equal_raw([b.clone(), a.clone()]),
        };
        StoredConditionTerm(root)
    }
}
impl<'a> MachineOperandView<'a> {
    /// Compare the operands as written inside machine predicates, preserving
    /// the argument carriers of nested calls.
    pub(crate) fn written_scalar_key(self) -> crate::kernel::ScalarStorageKey {
        match self {
            Self::Old(word) => crate::kernel::ScalarStorageKey::native(word),
            Self::Shared(root) => root.scalar_storage_key(),
        }
    }

    pub(crate) fn same_predicate_operand(self, other: Self) -> bool {
        match (self, other) {
            (Self::Old(a), Self::Old(b)) => a == b,
            (Self::Shared(a), Self::Shared(b)) if a == b => true,
            _ => self.written_scalar_key() == other.written_scalar_key(),
        }
    }

    /// The exact operand spelling for a consumer of a written machine predicate.
    pub(crate) fn written_predicate_operand(self) -> std::borrow::Cow<'a, OldMachineTerm> {
        self.try_written_predicate_operand()
            .expect("written machine predicate operand")
    }

    /// A diagnostic may see a typed shape with no compatibility spelling.
    pub(crate) fn try_written_predicate_operand(
        self,
    ) -> Result<std::borrow::Cow<'a, OldMachineTerm>, &'static str> {
        match self {
            Self::Old(value) => Ok(std::borrow::Cow::Borrowed(value)),
            Self::Shared(root) => {
                if let Some(input) = root.retained_machine_input() {
                    return Ok(std::borrow::Cow::Borrowed(input));
                }
                let word = match root.written_shallow_machine_arithmetic() {
                    Some(word) => word,
                    None => KernelTermExport::condition_machine_operand(root)?,
                };
                Ok(std::borrow::Cow::Owned(word))
            }
        }
    }
}

impl StoredConditionTerm {
    /// The condition root's content fingerprint.
    pub(crate) fn root_fingerprint(&self) -> u64 {
        self.0.fingerprint()
    }

    #[cfg(test)]
    /// Fold two literal words and retain the written operands of a symbolic comparison.
    pub(crate) fn signed_word32_comparison(
        relation: CompareRelation,
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> Self {
        Self::signed_word32_comparison_views(relation, (&left).into(), (&right).into())
    }

    pub(crate) fn signed_word32_comparison_views(
        relation: CompareRelation,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> Self {
        if let (Some(a), Some(b)) = (
            left.written_input_view().written_word32(),
            right.written_input_view().written_word32(),
        ) {
            return Self::constant(relation.holds(a as i32, b as i32));
        }
        let format = MachineIntegerType::Int32;
        let (MachineOperandView::Old(left), MachineOperandView::Old(right)) = (left, right) else {
            return Self::written_machine_comparison(format, relation, [left, right]);
        };
        let mut import = KernelTermImport::for_exact_field_inputs();
        let operands = [left, right].map(|operand| {
            written_arithmetic_operand(format, operand, &mut import, false).unwrap_or_else(|| {
                Self::machine_predicate_operand(format, MachineOperandView::Old(operand))
            })
        });
        crate::instrumentation::record_deterministic_work(1);
        Self(KernelTerm::boolean_comparison_raw(
            format, relation, operands,
        ))
    }

    pub(in crate::kernel) fn address_offset_equal(
        left: &AddressOffset,
        right: &AddressOffset,
    ) -> Self {
        let pair = WrittenPointerEquality::Offset([left, right]);
        pair.written_constant()
            .map_or_else(|| pair.stored(), Self::constant)
    }

    pub(crate) fn pointer_offset_sides(&self) -> Option<(&AddressOffset, &AddressOffset)> {
        let sides = self.true_pointer_offset_sides()?;
        if let Some(PointerEquality::Pointer([a, b])) = self.pointer_equality()
            && !(a.condition_domains_equal(b) && a.condition_counts_equal(b))
        {
            return None;
        }
        Some(sides)
    }

    /// A true full-pointer equation implies equality of its same-block offsets.
    pub(in crate::kernel) fn true_pointer_offset_sides(
        &self,
    ) -> Option<(&AddressOffset, &AddressOffset)> {
        let (left, right) = match self.pointer_equality()? {
            PointerEquality::Address([a, b]) => (a, b),
            PointerEquality::Pointer([a, b]) => (&a.node().address, &b.node().address),
            PointerEquality::Offset([a, b]) => {
                return Some((
                    AddressOffset::try_from_ref(a).expect("written offset"),
                    AddressOffset::try_from_ref(b).expect("written offset"),
                ));
            }
        };
        (left.atom() == right.atom()).then(|| {
            (
                &left.written().expect("written address").offset,
                &right.written().expect("written address").offset,
            )
        })
    }

    pub(crate) fn pointer_equality(&self) -> Option<PointerEquality<'_>> {
        match self.root()?.node() {
            KernelTermNode::AddressEqual { arguments, .. } => {
                Some(PointerEquality::Address(arguments))
            }
            KernelTermNode::AddressOffsetEqual { arguments } => {
                Some(PointerEquality::Offset(arguments))
            }
            KernelTermNode::PointerEqual(pair) => Some(PointerEquality::Pointer(pair.arguments())),
            _ => None,
        }
    }

    pub(crate) fn is_pointer_equality(&self) -> bool {
        self.pointer_equality().is_some()
    }

    pub(crate) fn with_written_pointer_equality<R>(
        &self,
        read: impl FnOnce(WrittenPointerEquality<'_>) -> R,
    ) -> Option<R> {
        Some(self.pointer_equality()?.with_written(read))
    }

    pub(crate) fn mirrored_pointer_equality(&self) -> Option<Self> {
        Some(self.pointer_equality()?.mirrored())
    }

    pub(crate) fn reflexive_value(&self) -> Option<bool> {
        self.with_written_pointer_equality(|pair| match pair {
            WrittenPointerEquality::Address([a, b]) => a == b,
            WrittenPointerEquality::Offset([a, b]) => a == b,
            WrittenPointerEquality::Pointer([a, b]) => a == b,
        })?
        .then_some(true)
    }

    pub(crate) fn is_reflexive_pointer_equality(&self) -> bool {
        let view = self.producer_view();
        view.pointer_addresses()
            .is_some_and(|[a, b]| a.syntax_equal(&b))
            || view
                .pointer_values()
                .is_some_and(|[a, b]| a.condition_syntax_equal(&b))
    }

    pub(crate) fn compared_pointer_addresses(&self) -> Option<[SharedAddress; 2]> {
        let view = self.operand_view();
        view.pointer_addresses().or_else(|| {
            view.pointer_values()
                .map(|pair| pair.map(|p| p.node().address.clone()))
        })
    }

    /// Logical lowering keeps a reflexive thin, non-null pointer comparison
    /// as written evidence, including the declaration on each operand.
    pub(crate) fn logical_pointer_equal(left: &Pointer, right: &Pointer) -> Self {
        if left == right && !left.is_null() && !left.is_wide() {
            return Self::written_address_equal(left.address(), right.address());
        }
        Self::pointer_equal(left, right)
    }

    /// The algebraic equality condition `left == right` of an equation's
    /// stored sides, sharing each side's retained root.
    pub(in crate::kernel) fn algebraic_equation(
        left: &StoredAlgebraicTerm,
        right: &StoredAlgebraicTerm,
    ) -> Self {
        Self(KernelTerm::algebraic_equal_raw([
            left.kernel_operand(),
            right.kernel_operand(),
        ]))
    }

    pub(crate) fn algebraic_equal(left: &AlgebraicTerm, right: &AlgebraicTerm) -> Self {
        let mut import = KernelTermImport::for_exact_field_inputs();
        Self(KernelTerm::algebraic_equal_raw([
            import.algebraic(left),
            import.algebraic(right),
        ]))
    }

    pub(crate) fn pointer_equal(left: &Pointer, right: &Pointer) -> Self {
        let root = match left.equality_kind(right) {
            PointerEqualityKind::Complete => {
                KernelTerm::pointer_equal_raw([left.shared().clone(), right.shared().clone()])
            }
            PointerEqualityKind::Address => {
                return Self::address_equal(left.address(), right.address());
            }
            PointerEqualityKind::IntegerAddress => KernelTermImport::for_exact_field_inputs()
                .integer_address_equality(
                    MachineIntegerType::Int64,
                    [left.address().shared(), right.address().shared()],
                ),
        };
        Self(root)
    }

    #[cfg(test)]
    pub(crate) fn written_pointer_equal(left: &Pointer, right: &Pointer) -> Self {
        WrittenPointerEquality::Pointer([left, right]).stored()
    }

    pub(crate) fn written_offset_equal(left: &AddressOffset, right: &AddressOffset) -> Self {
        WrittenPointerEquality::Offset([left, right]).stored()
    }

    /// Keep both address operands as evidence, including reflexive equalities.
    pub(crate) fn written_address_equal(left: &Address, right: &Address) -> Self {
        WrittenPointerEquality::Address([left, right]).stored()
    }

    /// Construct an address comparison from written operands, preserving the
    /// producer's block payloads when the comparison stays symbolic.
    pub(crate) fn address_equal(left: &Address, right: &Address) -> Self {
        Self::shared_address_equal([left.shared().clone(), right.shared().clone()])
    }

    pub(in crate::kernel) fn shared_address_equal(addresses: [SharedAddress; 2]) -> Self {
        Self(KernelTerm::address_equal_with(
            addresses,
            SharedAddressOffset::written_constant,
        ))
    }

    /// Preserve operand order and spelling for exact overflow premises.
    pub(crate) fn written_overflow(
        format: MachineIntegerType,
        op: OverflowOperation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Self {
        Self(Self::written_overflow_root(format, op, operands))
    }

    fn written_overflow_root(
        format: MachineIntegerType,
        op: OverflowOperation,
        operands: [MachineOperandView<'_>; 2],
    ) -> KernelTerm {
        KernelTerm::boolean_overflow_raw(
            format,
            op,
            Self::machine_predicate_operands(format, operands),
        )
    }

    pub(super) fn written_word_comparison(
        format: MachineIntegerType,
        relation: CompareRelation,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> Self {
        // Rebuild indexed read equalities as lowering does. Declaration-bearing
        // blocks keep their producer's payload even when their read keys match.
        let operands = [left, right].map(|word| match word {
            OldMachineTerm::MemoryLoad(_, cell, _)
                if relation == CompareRelation::Equal && cell.base.block_payload().is_none() =>
            {
                KernelTerm::compared_read_operand(format, word)
            }
            _ => Self::machine_predicate_operand(format, MachineOperandView::Old(word)),
        });
        Self(KernelTerm::boolean_comparison_raw(
            format, relation, operands,
        ))
    }

    /// Keep the predicate and both written operands without evaluating them
    /// or renaming an operand that reads memory.
    pub(crate) fn written_machine_comparison(
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Self {
        let operands = operands.map(|operand| match operand {
            // Read keys identify storage. A declaration-bearing address must also
            // reproduce the name and type selected by this operand's producer.
            MachineOperandView::Old(OldMachineTerm::MemoryLoad(point, address, kind))
                if address.base.block_payload().is_none() =>
            {
                KernelTerm::scalar_read_descriptor(format, point, address, *kind)
                    .unwrap_or_else(|| Self::machine_predicate_operand(format, operand))
            }
            _ => Self::machine_predicate_operand(format, operand),
        });
        Self(KernelTerm::boolean_comparison_raw(
            format, relation, operands,
        ))
    }

    pub(in crate::kernel) fn written_comparison_read_operand(
        format: MachineIntegerType,
        read: &WrittenMachineRead,
    ) -> KernelTerm {
        let (_, address, _) = read.written_read_parts();
        if address.base.block_payload().is_none()
            && let Some(root) = read.producer(format)
        {
            return root;
        }
        KernelTerm::from_owned_machine_read(format, read.clone())
    }

    pub(in crate::kernel) fn written_read_equality(
        format: MachineIntegerType,
        read: &WrittenMachineRead,
        other: MachineOperandView<'_>,
    ) -> Self {
        let operand = Self::written_comparison_read_operand(format, read);
        Self::written_machine_comparison(
            format,
            CompareRelation::Equal,
            [MachineOperandView::Shared(&operand), other],
        )
    }

    /// Store an exact comparison without folding, retaining structure when the
    /// arithmetic importer can round-trip both operands.
    pub fn from_written_machine_comparison(
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [&OldMachineTerm; 2],
    ) -> Self {
        written_machine_comparison(
            format,
            relation,
            operands,
            &mut KernelTermImport::for_exact_field_inputs(),
        )
        .map_or_else(
            || {
                Self::written_machine_comparison_with_raw_reads(
                    format,
                    relation,
                    operands.map(MachineOperandView::Old),
                )
            },
            Self,
        )
    }

    /// Keep raw load descriptors with their producer's written address and state.
    pub(in crate::kernel) fn written_machine_comparison_with_raw_reads(
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Self {
        Self(KernelTerm::boolean_comparison_raw(
            format,
            relation,
            Self::machine_predicate_operands(format, operands),
        ))
    }

    fn machine_predicate_operands(
        format: MachineIntegerType,
        operands: [MachineOperandView<'_>; 2],
    ) -> [KernelTerm; 2] {
        operands.map(|operand| Self::machine_predicate_operand(format, operand))
    }

    fn machine_predicate_operand(
        format: MachineIntegerType,
        operand: MachineOperandView<'_>,
    ) -> KernelTerm {
        match operand {
            MachineOperandView::Shared(root) => root.clone(),
            MachineOperandView::Old(written @ OldMachineTerm::AlgebraicMatch { .. })
                if matches!(
                    format,
                    MachineIntegerType::Int128 | MachineIntegerType::UInt128
                ) =>
            {
                KernelMatch::import_machine(
                    &mut KernelTermImport::for_exact_field_inputs(),
                    format,
                    written,
                )
                .expect("written machine match")
                .into_term()
            }
            MachineOperandView::Old(written) => {
                KernelTerm::written_machine_operand(format, written)
            }
        }
    }

    /// Compare the exact written operands with the folding rules of their machine format.
    pub(super) fn shared_machine_comparison(
        format: MachineIntegerType,
        relation: CompareRelation,
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> Self {
        if let [Some(a), Some(b)] =
            [&left, &right].map(|word| MachineOperandView::from(word).written_literal())
            && let Some(value) = a.compare_at(format, relation, &b)
        {
            return Self::constant(value);
        }
        let operands = if format == MachineIntegerType::Int32 {
            Self::machine_predicate_operands(format, [&left, &right].map(MachineOperandView::Old))
        } else {
            let mut import = KernelTermImport::for_exact_field_inputs();
            [&left, &right].map(|word| {
                written_arithmetic_operand(format, word, &mut import, false)
                    .unwrap_or_else(|| KernelTerm::written_machine_operand(format, word))
            })
        };
        Self(KernelTerm::boolean_comparison(format, relation, operands))
    }

    pub(crate) fn machine_overflows(
        format: MachineIntegerType,
        op: OverflowOperation,
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> Self {
        // A closed guard needs only its Boolean result in the store.
        if let [Some(a), Some(b)] =
            [&left, &right].map(|word| MachineOperandView::from(word).written_literal())
            && let Some(value) = a.overflows(format, op, &b)
        {
            return Self::constant(value);
        }
        Self::machine_overflows_views(format, op, [&left, &right].map(MachineOperandView::Old))
    }

    pub(in crate::kernel) fn machine_overflows_views(
        format: MachineIntegerType,
        op: OverflowOperation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Self {
        Self(KernelTerm::boolean_overflow(
            format,
            op,
            Self::machine_predicate_operands(format, operands),
        ))
    }

    pub(crate) fn signed_add_overflows(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::machine_overflows(
            MachineIntegerType::Int32,
            OverflowOperation::Add,
            left,
            right,
        )
    }

    pub(crate) fn signed_subtract_overflows(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::machine_overflows(
            MachineIntegerType::Int32,
            OverflowOperation::Subtract,
            left,
            right,
        )
    }

    pub(crate) fn signed_multiply_overflows(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::machine_overflows(
            MachineIntegerType::Int32,
            OverflowOperation::Multiply,
            left,
            right,
        )
    }

    #[cfg(test)]
    pub(crate) fn signed_divide_overflows(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::machine_overflows(
            MachineIntegerType::Int32,
            OverflowOperation::Divide,
            left,
            right,
        )
    }

    #[cfg(test)]
    pub(crate) fn signed_shift_left_overflows(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::machine_overflows(
            MachineIntegerType::Int32,
            OverflowOperation::ShiftLeft,
            left,
            right,
        )
    }

    pub(crate) fn int64_signed_add_overflows(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::machine_overflows(
            MachineIntegerType::Int64,
            OverflowOperation::Add,
            left,
            right,
        )
    }

    pub(crate) fn int64_signed_subtract_overflows(
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> Self {
        Self::machine_overflows(
            MachineIntegerType::Int64,
            OverflowOperation::Subtract,
            left,
            right,
        )
    }

    #[cfg(test)]
    pub(crate) fn int64_signed_multiply_overflows(
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> Self {
        Self::machine_overflows(
            MachineIntegerType::Int64,
            OverflowOperation::Multiply,
            left,
            right,
        )
    }

    #[cfg(test)]
    pub(crate) fn int64_signed_divide_overflows(
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> Self {
        Self::machine_overflows(
            MachineIntegerType::Int64,
            OverflowOperation::Divide,
            left,
            right,
        )
    }

    /// A signed count bound folds two literal words and keeps the written
    /// direction for exact fact lookup otherwise.
    pub(in crate::kernel) fn signed_int32_at_least(
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> Self {
        Self::signed_int32_at_least_views(left.into(), right.into())
    }

    pub(in crate::kernel) fn signed_int32_at_least_views(
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> Self {
        let format = MachineIntegerType::Int32;
        let mut import = KernelTermImport::for_exact_field_inputs();
        let operands = [left, right].map(|operand| match operand {
            MachineOperandView::Shared(root) => root.clone(),
            MachineOperandView::Old(word) => import.machine(format, word),
        });
        Self::from_root(KernelTerm::boolean_comparison(
            format,
            CompareRelation::GreaterEqual,
            operands,
        ))
        .expect("signed int32 comparison")
    }

    #[cfg(test)]
    pub(crate) fn boolean_if_raw(
        guard: impl Into<Self>,
        yes: impl Into<Self>,
        no: impl Into<Self>,
    ) -> Self {
        let mut import = KernelTermImport::for_exact_field_inputs();
        let arguments =
            [guard.into(), yes.into(), no.into()].map(|field| import.stored_condition(&field));
        Self(KernelTerm::boolean_if_raw(arguments))
    }

    pub(crate) fn boolean_equal_raw(left: impl Into<Self>, right: impl Into<Self>) -> Self {
        let mut import = KernelTermImport::for_exact_field_inputs();
        Self(KernelTerm::boolean_equal_raw([
            import.stored_condition(&left.into()),
            import.stored_condition(&right.into()),
        ]))
    }

    /// A binder of the kernel Boolean sort.
    pub fn variable(variable: Variable) -> Self {
        Self(KernelTerm::variable(KernelType::Bool, variable))
    }

    /// A literal of the kernel Boolean sort.
    pub fn constant(value: bool) -> Self {
        Self(KernelTerm::boolean_literal(value))
    }

    pub(crate) fn kernel_operand(&self) -> KernelTerm {
        self.0.clone()
    }

    pub(crate) fn operand_view(&self) -> BooleanOperandView<'_> {
        BooleanOperandView::Shared(&self.0)
    }
    pub(crate) fn from_root(root: KernelTerm) -> Option<Self> {
        (root.ty() == &KernelType::Bool).then(|| Self(root))
    }
    pub(in crate::kernel) fn from_written_call(application: &SharedPureApplication) -> Self {
        let root = KernelTermImport::for_exact_field_inputs().boolean_call(application);
        Self(root)
    }

    pub(crate) fn root(&self) -> Option<&KernelTerm> {
        Some(&self.0)
    }
    pub(crate) fn producer_view(&self) -> BooleanOperandView<'_> {
        self.operand_view()
    }

    /// Logical calls, connectives and typed value predicates match by written syntax. Other
    /// pairs may have additional matches through arithmetic or memory facts.
    pub(in crate::kernel) fn exact_syntax_match(
        &self,
        target: BooleanOperandView<'_>,
    ) -> Option<bool> {
        let view = self.producer_view();
        if view.constant().is_some() || target.constant().is_some() {
            return Some(view.constant() == target.constant());
        }
        if view.is_value_predicate() || target.is_value_predicate() {
            return Some(view.syntax_equal(target));
        }
        match (view.is_bool_value_form(), target.is_bool_value_form()) {
            (true, true) => Some(view.syntax_equal(target)),
            (false, false) => None,
            _ => Some(false),
        }
    }

    pub(in crate::kernel) fn written_algebraic_sides(
        &self,
    ) -> Option<(&AlgebraicTerm, &AlgebraicTerm)> {
        let [a, b] = self.producer_view().written_algebraic_equality()?;
        Some((a, b))
    }

    /// Recover a Rust narrow comparison from the exact operands of its signed
    /// int32 promotion. K8 narrows only when both operands admit the same format.
    pub(in crate::kernel) fn native_narrow_comparison(&self) -> Option<Self> {
        let (MachineIntegerType::Int32, relation, _) = self.producer_view().comparison()? else {
            return None;
        };
        let (_, [left, right]) = self.written_machine_predicate_operands()?;
        let (format, left, right) =
            comparison_identity(MachineIntegerType::Int32, relation, left, right);
        (format.format().bits() < 32).then(|| {
            Self::machine_compare(
                format,
                relation,
                left.term(format).into_owned(),
                right.term(format).into_owned(),
            )
        })
    }

    /// Stable across clones while the premise-selection walk holds the fact.
    pub(super) fn producer_address(&self) -> usize {
        std::ptr::from_ref(self.0.node()) as usize
    }
}

/// Retained contract displacement. Opaque indices retain their exact
/// carrier in the corresponding typed machine input.
#[derive(Clone)]
pub struct StoredPointerOffset(Arc<PointerOffsetStorage>);

struct PointerOffsetStorage {
    key: crate::kernel::execution_value::storage_keys::OffsetKey,
    value: PointerOffsetValue,
}

struct PointerOffsetValue {
    root: SharedAddressOffset,
    native: OnceLock<AddressOffset>,
}

impl From<AddressOffset> for StoredPointerOffset {
    fn from(written: AddressOffset) -> Self {
        Self::from_rewritten_root(written.into_shared())
    }
}

impl StoredPointerOffset {
    pub(in crate::kernel) fn from_rewritten_root(root: SharedAddressOffset) -> Self {
        let key = crate::kernel::execution_value::storage_keys::offset_for_root(&root);
        Self(Arc::new(PointerOffsetStorage {
            key,
            value: PointerOffsetValue {
                root,
                native: OnceLock::new(),
            },
        }))
    }

    #[cfg(test)]
    pub(crate) fn has_cached_native_offset(&self) -> bool {
        self.0.value.native.get().is_some()
    }

    pub(in crate::kernel) fn from_written(written: &AddressOffset) -> Self {
        Self::from_rewritten_root(written.shared().clone())
    }

    pub(crate) fn old_form(&self) -> &AddressOffset {
        let PointerOffsetValue { root, native } = &self.0.value;
        native.get_or_init(|| AddressOffset::try_from_shared(root.clone()).expect("stored offset"))
    }

    pub(crate) fn root(&self) -> &SharedAddressOffset {
        &self.0.value.root
    }
}

impl std::fmt::Debug for StoredProgramValue {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.old_form().fmt(f)
    }
}
impl PartialEq for StoredProgramValue {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}
impl Eq for StoredProgramValue {}
impl PartialOrd for StoredProgramValue {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for StoredProgramValue {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        // Comparing two leaves at the same carrier needs only their written
        // atom ordering, including their literal formats and declaration IDs.
        if let (Some(a), Some(b)) = (
            self.0.written_machine_leaf(),
            other.0.written_machine_leaf(),
        ) && self.0.program_type() == other.0.program_type()
        {
            use crate::kernel::execution_value::storage_keys::ScalarAtom;
            return ScalarAtom::written(a).cmp(&ScalarAtom::written(b));
        }
        self.0.cmp(&other.0)
    }
}
impl std::hash::Hash for StoredProgramValue {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.old_form().hash(state);
    }
}
impl std::fmt::Debug for StoredIntegerTerm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.old_form().fmt(f)
    }
}
impl PartialEq for StoredIntegerTerm {
    fn eq(&self, other: &Self) -> bool {
        if let (Some(left), Some(right)) = (self.root(), other.root()) {
            if left == right {
                return true;
            }
            if let (Some(left), Some(right)) = (
                left.retained_integer_exact_id(),
                right.retained_integer_exact_id(),
            ) {
                return left == right;
            }
        }
        self.exact_key() == other.exact_key()
    }
}
impl Eq for StoredIntegerTerm {}
impl PartialOrd for StoredIntegerTerm {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for StoredIntegerTerm {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        if matches!((self.root(), other.root()), (Some(left), Some(right)) if left == right) {
            std::cmp::Ordering::Equal
        } else {
            self.exact_key().cmp(&other.exact_key())
        }
    }
}
impl std::hash::Hash for StoredIntegerTerm {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.exact_key().hash(state);
    }
}
impl std::fmt::Debug for StoredAlgebraicTerm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.old_form().fmt(f)
    }
}
impl PartialEq for StoredAlgebraicTerm {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}
impl Eq for StoredAlgebraicTerm {}
impl PartialOrd for StoredAlgebraicTerm {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
/// Native algebraic order without exporting a shared root: two inputs
/// compare as written, and any pair with a shared root through the
/// structural storage key, whose order is the native terms' order. Hashing
/// is by the storage key, so an input and a shared root of one value hash
/// alike.
impl Ord for StoredAlgebraicTerm {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match (&self.0, &other.0) {
            // Inputs are native terms already: compare them as written.
            (StoredAlgebraic::Input(left), StoredAlgebraic::Input(right)) => {
                left.term.cmp(&right.term)
            }
            (StoredAlgebraic::Shared(left), StoredAlgebraic::Shared(right)) if left == right => {
                std::cmp::Ordering::Equal
            }
            _ => self.storage_key().cmp(&other.storage_key()),
        }
    }
}
impl std::hash::Hash for StoredAlgebraicTerm {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.storage_key().hash(state);
    }
}
impl std::fmt::Debug for StoredConditionTerm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.producer_view().fmt(f)
    }
}
impl StoredConditionTerm {
    /// Compare this borrowed machine query with a stored fact key in index order.
    pub(in crate::kernel) fn machine_comparison_lookup<'a>(
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [impl Into<MachineOperandView<'a>>; 2],
    ) -> impl Fn(&Self) -> std::cmp::Ordering + 'a {
        let query = match operands.map(Into::into) {
            [
                MachineOperandView::Old(left),
                MachineOperandView::Old(right),
            ] => ConditionIdentity::comparison(format, relation, left, right),
            operands => ConditionIdentity::retained_machine_predicate(
                BitvectorComparisonOp::Compare(format, relation),
                operands,
            ),
        };
        move |stored| {
            if stored.connective_key().is_some() {
                return std::cmp::Ordering::Less;
            }
            stored.with_atomic_identity(|key| query.cmp(&key))
        }
    }

    /// The same ordering and hash as the written condition. Address comparisons
    /// already hold the operands that the identity borrows.
    fn with_atomic_identity<R>(&self, read: impl FnOnce(ConditionIdentity<'_>) -> R) -> R {
        let root = &self.0;
        match root.node() {
            KernelTermNode::BoolLiteral(value) => read(ConditionIdentity::Constant(*value)),
            KernelTermNode::Variable(variable) => read(ConditionIdentity::Variable(variable)),
            KernelTermNode::Call { .. } => read(ConditionIdentity::BoolApplication(
                root.condition_storage_key().call_identity().id,
            )),
            KernelTermNode::FloatIdentity { .. }
            | KernelTermNode::FloatCompare { .. }
            | KernelTermNode::FloatClassify { .. }
            | KernelTermNode::AlgebraicEqual { .. } => read(
                root.value_predicate_key()
                    .expect("value predicate")
                    .identity(),
            ),
            KernelTermNode::IntegerCompare { .. } => {
                let (operator, [left, right]) =
                    crate::kernel::machine_integer::comparison::integer_comparison_field(root)
                        .expect("Integer comparison");
                read(ConditionIdentity::integer_comparison(
                    operator, &left, &right,
                ))
            }
            KernelTermNode::BoolCompare { .. } | KernelTermNode::BoolOverflow { .. } => {
                // A side orders as its view when it is a predicate word or a
                // keyed leaf chain, and as its retained written input when it
                // has one. A condition with another side keeps its memoized
                // written operands unless a predicate word other than an
                // operator root without folds needs the views: such a root
                // exports once into the memo rather than its other side on
                // each read.
                // `Some(true)` for a word that needs the views, `Some(false)`
                // for a fold-free operator root, `None` for no word.
                let predicate = |root: &KernelTerm| {
                    PredicateWord::from_predicate_view(MachineOperandView::Shared(root)).map(
                        |word| !matches!(word, PredicateWord::Arithmetic(root) if !root.has_machine_folds()),
                    )
                };
                let word = |root: &KernelTerm| predicate(root) == Some(true);
                let keyed = |root: &KernelTerm| {
                    predicate(root).is_some() || PredicateWord::is_exact_leaf_chain(root)
                };
                if let Some((operator, operands)) = root.machine_predicate_roots()
                    && (operands.iter().copied().any(word)
                        || operands.iter().copied().any(keyed)
                            && operands
                                .iter()
                                .copied()
                                .all(|root| keyed(root) || root.retained_machine_input().is_some()))
                {
                    let written = operands.map(|root| {
                        (!keyed(root))
                            .then(|| MachineOperandView::Shared(root).written_predicate_operand())
                    });
                    let operands = [0, 1].map(|index| match &written[index] {
                        Some(word) => MachineOperandView::Old(word.as_ref()),
                        None => MachineOperandView::Shared(operands[index]),
                    });
                    return read(ConditionIdentity::retained_machine_predicate(
                        operator, operands,
                    ));
                }
                let (operator, operands) = self
                    .written_machine_predicate_operands()
                    .expect("machine predicate");
                read(ConditionIdentity::machine_predicate(operator, operands))
            }
            _ => self
                .pointer_equality()
                .expect("atomic Boolean predicate")
                .with_written(|written| read(written.identity())),
        }
    }

    fn connective_key(&self) -> Option<ConditionStorageKey> {
        matches!(
            self.0.node(),
            KernelTermNode::BoolIf { .. } | KernelTermNode::BoolEqual { .. }
        )
        .then(|| self.0.condition_storage_key())
    }
}
impl PartialEq for StoredConditionTerm {
    fn eq(&self, other: &Self) -> bool {
        // Normalized Boolean words share their two literal branches. Comparing
        // the supplied guard spellings avoids building an entire storage key
        // for each candidate when looking up a local with the same cast.
        fn byte_local_guard(root: &KernelTerm) -> Option<Variable> {
            let KernelTermNode::BoolCompare {
                format: MachineIntegerType::UInt8,
                relation: CompareRelation::Equal,
                arguments: [word, zero],
            } = root.node()
            else {
                return None;
            };
            let KernelTermNode::Variable(variable) = word.node() else {
                return None;
            };
            let KernelTermNode::MachineLiteral(literal) = zero.node() else {
                return None;
            };
            (!crate::kernel::is_load_variable(variable)
                && literal.constant_at(MachineIntegerType::UInt8)?.bits() == 0)
                .then_some(*variable)
        }
        if let (Some(left), Some(right)) = (self.root(), other.root()) {
            if left == right {
                return true;
            }
            if let Some(left_key) = left.value_predicate_key() {
                // Hash-table probes can compare unrelated predicates. Key equality
                // rejects unequal fingerprints before ordering constructor fields.
                return right
                    .value_predicate_key()
                    .is_some_and(|right_key| left_key == right_key);
            }
            if let (
                KernelTermNode::BoolIf {
                    arguments: [a, a_yes, a_no],
                },
                KernelTermNode::BoolIf {
                    arguments: [b, b_yes, b_no],
                },
            ) = (left.node(), right.node())
                && a_yes == b_yes
                && a_no == b_no
                && let (Some(a), Some(b)) = (byte_local_guard(a), byte_local_guard(b))
            {
                return a == b;
            }
        }
        self.cmp(other).is_eq()
    }
}
impl Eq for StoredConditionTerm {}
impl PartialOrd for StoredConditionTerm {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for StoredConditionTerm {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        if matches!((self.root(), other.root()), (Some(left), Some(right)) if left == right) {
            return Ordering::Equal;
        }
        match (self.connective_key(), other.connective_key()) {
            (Some(left), Some(right)) => left.cmp(&right),
            // Connectives sort after atomic conditions in the fact index.
            (Some(_), None) => Ordering::Greater,
            (None, Some(_)) => Ordering::Less,
            (None, None) => self
                .with_atomic_identity(|left| other.with_atomic_identity(|right| left.cmp(&right))),
        }
    }
}
impl std::hash::Hash for StoredConditionTerm {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        if let Some(key) = self.connective_key() {
            key.hash(state);
        } else {
            self.with_atomic_identity(|value| value.hash(state));
        }
    }
}
impl std::fmt::Debug for StoredPointerOffset {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.old_form().fmt(f)
    }
}
impl PartialEq for StoredPointerOffset {
    fn eq(&self, other: &Self) -> bool {
        self.0.key == other.0.key
    }
}
impl Eq for StoredPointerOffset {}
impl PartialOrd for StoredPointerOffset {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for StoredPointerOffset {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0.key.cmp(&other.0.key)
    }
}
impl std::hash::Hash for StoredPointerOffset {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.key.hash(state);
    }
}

#[cfg(test)]
mod protocol_value_tests {
    use super::*;
    use std::hash::{Hash, Hasher};
    fn hash(value: &impl Hash) -> u64 {
        let mut h = std::collections::hash_map::DefaultHasher::new();
        value.hash(&mut h);
        h.finish()
    }
    #[test]
    fn mathematical_integer_descriptor_identity_uses_retained_children() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = Variable(87654011);
        let native = IntegerTerm::Add(
            IntegerTerm::Variable(variable).into(),
            IntegerTerm::constant_i64(87654012).into(),
        );
        let root = KernelTerm::integer_operation(
            KernelIntegerOperator::Add,
            vec![
                KernelTerm::variable(KernelType::Integer, variable),
                KernelTerm::integer_literal(87654012.into()),
            ],
        )
        .unwrap();
        let input = StoredIntegerTerm::from(native.clone());
        let retained = StoredIntegerTerm::from_root(root.clone()).unwrap();
        assert_eq!(input, retained);
        assert_eq!(input.cmp(&retained), std::cmp::Ordering::Equal);
        assert_eq!(hash(&input), hash(&native));
        assert_eq!(hash(&retained), hash(&native));
        assert!(!root.has_cached_native_argument());
    }

    #[test]
    fn retained_contract_offset_preserves_written_identity_after_input_drops() {
        let _session = crate::kernel::VerificationSession::enter();
        let first = AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(998981)), 4);
        let second =
            AddressOffset::scaled_int64_node(OldMachineTerm::var(Variable(998982)), 8, true);
        let input = AddressOffset::raw_add(first, second);
        let expected_debug = format!("{input:?}");
        let stored = StoredPointerOffset::from(input);
        let _ = hash(&stored);
        assert!(!stored.has_cached_native_offset());
        assert_eq!(format!("{stored:?}"), expected_debug);

        let same = StoredPointerOffset::from(stored.old_form().clone());
        let distinct = StoredPointerOffset::from(AddressOffset::raw_add(
            AddressOffset::constant(0),
            stored.old_form().clone(),
        ));
        assert_eq!(stored, same);
        assert_ne!(stored, distinct);
        assert_eq!(
            stored.cmp(&distinct),
            stored.old_form().cmp(distinct.old_form()),
        );
        assert_eq!(hash(&stored), hash(&same));
    }

    #[test]
    fn retained_contract_offset_keeps_opaque_index_carrier() {
        let _session = crate::kernel::VerificationSession::enter();
        let index = SharedMachineIntegerTerm::index(
            MachineIntegerType::Int32,
            OldMachineTerm::PureFunctionApplication {
                name: "opaque_displacement".into(),
                arguments: vec![OldMachineTerm::var(Variable(998985))],
            },
        );
        let source = AddressOffset::int32_scaled(index.clone(), 4);
        let stored = StoredPointerOffset::from_written(&source.clone());
        let root = stored.root();
        let first = KernelAddressOffset::index_key(root.node().index().unwrap()).unwrap();
        assert!(std::ptr::eq(
            first.structural_value(),
            index.structural_value()
        ));
        assert_eq!(first, index);
        let equal = StoredPointerOffset::from(AddressOffset::int32_scaled(
            SharedMachineIntegerTerm::index(index.ty(), index.structural_value().clone()),
            4,
        ));
        assert_ne!(stored.root(), equal.root());
        assert_eq!(stored, equal);
        assert_eq!(stored.cmp(&equal), std::cmp::Ordering::Equal);
        // A leaf key hashes as the written offset it stores.
        let written = source.clone();
        assert_eq!(hash(&stored), hash(&written));
        assert_eq!(hash(&equal), hash(&written));
        assert!(!stored.has_cached_native_offset());
        assert!(!equal.has_cached_native_offset());
        assert_eq!(stored.old_form(), &source);
    }

    #[test]
    fn protocol_native_values_keep_exact_identity_and_scalar_conditions_round_trip() {
        let _session = crate::kernel::VerificationSession::enter();
        let values = [
            crate::kernel::test_terms::int32_literal_value(7),
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                OldMachineTerm::uint32_constant(7),
            )),
            ProgramValue::from_written_bool(OldMachineTerm::constant(2)),
            crate::kernel::float32(OldMachineTerm::uint32_constant(0x7fc00123)),
            crate::kernel::float64(OldMachineTerm::uint64_constant(0x8000000000000000)),
        ];
        for value in &values {
            let stored = StoredProgramValue::from(value.clone());
            assert_eq!(hash(&stored), hash(value));
            assert_eq!(format!("{stored:?}"), format!("{value:?}"));
            for other in &values {
                let other_stored = StoredProgramValue::from(other.clone());
                assert_eq!(stored == other_stored, value == other);
                assert_eq!(stored.cmp(&other_stored), value.cmp(other));
            }
        }
        let comparison = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            [
                &OldMachineTerm::var(Variable(10993643)),
                &OldMachineTerm::constant(1),
            ],
        );
        let binder = StoredConditionTerm::variable(Variable(10993642));
        assert_eq!(binder.operand_view().variable(), Some(&Variable(10993642)));

        let literals = [false, true].map(StoredConditionTerm::constant);
        assert!(literals[0] < literals[1] && literals[1] < binder);
        for (value, field) in [false, true].into_iter().zip(&literals) {
            assert_eq!(field.root(), Some(&KernelTerm::boolean_literal(value)));

            assert_eq!(hash(field), hash(&ConditionIdentity::Constant(value)));
        }
        assert!(binder < comparison);

        let equality = crate::kernel::StoredConditionTerm::boolean_equal_raw(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::UInt32,
                CompareRelation::LessThan,
                [
                    &OldMachineTerm::var(Variable(10993644)),
                    &OldMachineTerm::uint32_constant(1),
                ],
            ),
            crate::kernel::StoredConditionTerm::constant(false),
        );
        let retained = StoredConditionTerm::from_root(equality.kernel_operand()).unwrap();
        assert_eq!(hash(&equality), hash(&retained));
        for field in literals.into_iter().chain([comparison]) {
            assert_ne!(retained, field);
        }
    }
    #[test]
    fn retained_program_values_compare_pointers_and_float_trees_without_export() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};

        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Pointer::new(
            Address::symbolic(Variable(998991)),
            ProgramType::Int32Pointer,
        );
        let pointers = [CScalarClass::Int, CScalarClass::Char].map(|class| {
            pointer
                .clone()
                .with_declared_object_class(Some(CAccessClass::Scalar(class)))
        });
        let [left, right] = pointers.each_ref().map(|pointer| {
            let root = KernelTerm::shared_pointer_value(pointer.shared().clone());
            StoredProgramValue::from(ExecutionValue::Shared(root))
        });
        assert_ne!(left.root(), right.root());
        assert_eq!(left == right, pointers[0] == pointers[1]);
        assert_eq!(left.cmp(&right), pointers[0].cmp(&pointers[1]));
        assert!(!left.root().unwrap().has_cached_native_argument());
        assert!(!right.root().unwrap().has_cached_native_argument());

        let floats = [0x3f800000, 0x40000000].map(|bits| {
            crate::kernel::KernelFloatType::Float32
                .written_negate(&OldMachineTerm::uint32_constant(bits))
        });
        let [left, right] = floats.each_ref().map(|term| {
            let root = KernelTermImport::default().float(KernelFloatType::Float32, term);
            StoredProgramValue::from(ExecutionValue::Shared(root))
        });
        assert!(left != right);
        assert_eq!(left.cmp(&right), floats[0].cmp(&floats[1]));
        assert!(!left.root().unwrap().has_cached_native_argument());
        assert!(!right.root().unwrap().has_cached_native_argument());
    }

    #[test]
    fn retained_algebraic_ordering_keeps_constructor_fields_unboxed() {
        let _session = crate::kernel::VerificationSession::enter();
        let constructors = [1, 2].map(|value| {
            let mut constructor =
                crate::kernel::KernelMatch::test_scrutinee(vec![AlgebraicValueType::Integer]);
            constructor.node = AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: vec![AlgebraicValue::Integer(IntegerTerm::constant_i64(value))],
            };
            constructor
        });
        let [left, right] = constructors.each_ref().map(|value| {
            StoredAlgebraicTerm::from_root(KernelTermImport::default().algebraic(value)).unwrap()
        });
        assert!(left != right);
        assert_eq!(left.cmp(&right), constructors[0].cmp(&constructors[1]));
        assert!(!left.root().unwrap().has_cached_native_argument());
        assert!(!right.root().unwrap().has_cached_native_argument());
    }

    #[test]
    fn reversed_pointer_fact_lookup_preserves_folded_and_written_keys() {
        let a = Address::symbolic(Variable(982861));
        let b = Address::symbolic(Variable(982862));
        let p = Pointer::new(a.clone(), ProgramType::Int32Pointer);
        let q = Pointer::new(b.clone(), ProgramType::Int32Pointer);
        let facts = [(
            StoredConditionTerm::written_pointer_equal(&p.clone(), &q.clone()),
            false,
        )]
        .into_iter()
        .collect::<ConditionFacts>();
        for (pair, expected) in [([&p, &q], Some(false)), ([&q, &p], None)] {
            let query = WrittenPointerEquality::Pointer(pair).stored();
            assert_eq!(facts.stored_value(&query), expected);
        }
        let x = AddressOffset::variable(Variable(982863));
        let y = AddressOffset::constant(3);
        let z = AddressOffset::constant(4);
        for (pair, expected) in [
            (
                WrittenPointerEquality::Address([&a, &b]),
                StoredConditionTerm::address_equal(&b.clone(), &a.clone()),
            ),
            (
                WrittenPointerEquality::Address([&a, &a]),
                crate::kernel::StoredConditionTerm::constant(true),
            ),
            (
                WrittenPointerEquality::Offset([&x, &y]),
                StoredConditionTerm::address_offset_equal(&y.clone(), &x.clone()),
            ),
            (
                WrittenPointerEquality::Offset([&y, &z]),
                crate::kernel::StoredConditionTerm::constant(false),
            ),
            (
                WrittenPointerEquality::Pointer([&p, &q]),
                StoredConditionTerm::written_pointer_equal(&q.clone(), &p.clone()),
            ),
            (
                WrittenPointerEquality::Pointer([&p, &p]),
                StoredConditionTerm::written_pointer_equal(&p.clone(), &p.clone()),
            ),
        ] {
            assert_eq!(pair.reversed_exact_value(&Default::default()), None);
            for truth in [false, true] {
                let facts = ConditionFacts::default().with_inserted(expected.clone(), truth);
                assert_eq!(pair.reversed_exact_value(&facts), Some(truth));
            }
        }
    }

    #[test]
    fn exact_membership_reads_shared_comparison_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = OldMachineTerm::var(Variable(982869));
        let comparison = |format, left, right| {
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                format,
                CompareRelation::Equal,
                [&left, &right],
            )
        };
        let stated = comparison(
            MachineIntegerType::Int32,
            variable.clone(),
            OldMachineTerm::constant(u32::MAX),
        );
        let facts = ConditionFacts::default().with_inserted(stated.clone(), false);
        let bits = OldMachineTerm::uint32_constant(u32::MAX);
        for (left, right, expected) in [
            (variable.clone(), bits.clone(), Some(false)),
            (bits, variable, None),
        ] {
            let query = comparison(MachineIntegerType::UInt32, left, right);
            let root = KernelTermImport::for_exact_field_inputs().stored_condition(&query);
            let stored = StoredConditionTerm::from_root(root.clone()).unwrap();
            let indexed = ConditionFacts::default()
                .with_inserted(StoredConditionTerm::constant(true), true)
                .with_inserted(stored.clone(), false);
            assert_eq!(indexed.stored_value(&stated), expected);
            assert_eq!(indexed.stored_value(&query), Some(false));
            assert_eq!(facts.stored_value(&stored), expected);
        }
    }

    #[test]
    fn exact_overflow_membership_preserves_written_operands() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let op = OverflowOperation::Subtract;
        let word = OldMachineTerm::var(Variable(982870));
        let mask = OldMachineTerm::written_unary(
            MachineIntegerType::UInt32,
            MachineUnaryOp::BitwiseNot,
            word.clone(),
        );
        let written = StoredConditionTerm::written_overflow(
            format,
            op,
            [&mask, &word].map(MachineOperandView::Old),
        );
        let facts = ConditionFacts::default().with_inserted(written, false);
        let root = KernelTerm::boolean_overflow_raw(
            format,
            op,
            [
                KernelTerm::written_machine_operand(format, &mask),
                KernelTerm::variable(KernelType::Program(format.program_type()), Variable(982870)),
            ],
        );
        let stored = StoredConditionTerm::from_root(root).unwrap();
        for (condition, expected) in [
            (stored, Some(false)),
            (
                StoredConditionTerm::written_overflow(
                    format,
                    op,
                    [&mask, &word].map(MachineOperandView::Old),
                ),
                Some(false),
            ),
            (
                StoredConditionTerm::written_overflow(
                    format,
                    op,
                    [&word, &mask].map(MachineOperandView::Old),
                ),
                None,
            ),
        ] {
            assert_eq!(facts.stored_value(&condition), expected);
        }
    }

    #[test]
    fn shared_address_comparisons_keep_written_order_and_hash() {
        let _session = crate::kernel::VerificationSession::enter();
        let a = Address::symbolic(Variable(982866));
        let b = Address::symbolic(Variable(982867));
        let x = AddressOffset::variable(Variable(982868));
        let y = AddressOffset::constant(7);
        let written = [
            StoredConditionTerm::written_address_equal(&a.clone(), &b.clone()),
            StoredConditionTerm::written_address_equal(&b, &a),
            StoredConditionTerm::written_offset_equal(&x.clone(), &y.clone()),
            StoredConditionTerm::written_offset_equal(&y, &x),
        ];
        let stored = written.each_ref().map(|value| {
            StoredConditionTerm::from_root(KernelTermImport::default().stored_condition(value))
                .unwrap()
        });
        for (i, left) in stored.iter().enumerate() {
            assert!(StoredConditionTerm::constant(false) < *left);
            assert_eq!(hash(left), hash(&written[i]));
            for (j, right) in stored.iter().enumerate() {
                assert_eq!(left.cmp(right), written[i].cmp(&written[j]));
            }
        }
        assert!(
            stored
                .iter()
                .all(|condition| !condition.root().unwrap().has_cached_native_argument())
        );
    }

    #[test]
    fn stored_boolean_connectives_preserve_written_literals_without_eager_legacy_output() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = crate::kernel::StoredConditionTerm::variable(Variable(10993744));
        let written = [
            crate::kernel::StoredConditionTerm::boolean_equal_raw(
                variable.clone(),
                variable.clone(),
            ),
            crate::kernel::StoredConditionTerm::boolean_equal_raw(
                crate::kernel::StoredConditionTerm::constant(false),
                crate::kernel::StoredConditionTerm::constant(true),
            ),
            crate::kernel::StoredConditionTerm::boolean_if_raw(
                crate::kernel::StoredConditionTerm::constant(true),
                variable.clone(),
                variable,
            ),
        ];
        for reverse in [false, true] {
            let mut indexed = ConditionFacts::default();
            for i in 0..written.len() {
                let i = if reverse { written.len() - 1 - i } else { i };
                indexed = indexed.with_inserted(written[i].clone(), i == 1);
            }
            let mut ordered = written.each_ref();
            ordered.sort();
            assert!(indexed.iter_stored().map(|(key, _)| key).eq(ordered));
            for (i, query) in written.iter().enumerate() {
                assert_eq!(indexed.stored_value(query), Some(i == 1));
            }
            assert_eq!(indexed.literal_value(false), None);
            indexed = indexed.with_inserted(StoredConditionTerm::constant(false), true);
            assert_eq!(indexed.literal_value(false), Some(true));
            assert_eq!(indexed.len(), 4);
        }
        assert!(written[0].operand_view().equality().is_some());
        let [left, right] = written[1].operand_view().equality().unwrap();
        assert_eq!(
            [left.constant(), right.constant()],
            [Some(false), Some(true)]
        );
        assert!(written[2].operand_view().conditional().is_some());
    }

    #[test]
    fn retained_condition_ordering_keeps_connectives_unboxed() {
        let _session = crate::kernel::VerificationSession::enter();
        let input = |variable| {
            KernelTerm::boolean_if_raw([
                KernelTerm::boolean_equal_raw([
                    KernelTerm::variable(KernelType::Bool, variable),
                    KernelTerm::boolean_literal(true),
                ]),
                KernelTerm::boolean_literal(true),
                KernelTerm::boolean_literal(false),
            ])
        };
        let roots = [Variable(10993742), Variable(10993743)].map(input);
        let [left, right] = roots
            .each_ref()
            .map(|root| StoredConditionTerm::from_root(root.clone()).unwrap());
        assert!(left < right);
        let repeated = StoredConditionTerm::from_root(input(Variable(10993742))).unwrap();
        assert_eq!(left, repeated);
        assert_eq!(hash(&left), hash(&repeated));
        assert!(roots.iter().all(|root| !root.has_cached_native_argument()));
    }

    #[test]
    fn nested_overflow_keys_follow_the_written_format_operation_and_operands() {
        let _session = crate::kernel::VerificationSession::enter();
        let [a, b] = [Variable(10994010), Variable(10994011)].map(OldMachineTerm::var);
        let fields = [
            (MachineIntegerType::Int32, OverflowOperation::Add, &a, &b),
            (MachineIntegerType::Int32, OverflowOperation::Add, &b, &a),
            (
                MachineIntegerType::Int32,
                OverflowOperation::Subtract,
                &a,
                &b,
            ),
            (MachineIntegerType::Int64, OverflowOperation::Add, &a, &b),
        ];
        let guards = fields.map(|(format, op, left, right)| {
            StoredConditionTerm::written_overflow(
                format,
                op,
                [left, right].map(MachineOperandView::Old),
            )
            .root()
            .unwrap()
            .clone()
        });
        let nested = guards.each_ref().map(|guard| {
            KernelTerm::boolean_if_raw([
                guard.clone(),
                KernelTerm::boolean_literal(true),
                KernelTerm::boolean_literal(false),
            ])
        });
        for (i, field) in fields.iter().enumerate() {
            let key = guards[i].condition_storage_key();
            for (j, other) in fields.iter().enumerate() {
                assert_eq!(
                    key.cmp(&guards[j].condition_storage_key()),
                    field.cmp(other)
                );
                assert_eq!(
                    BooleanOperandView::Shared(&nested[i])
                        .cmp_written(BooleanOperandView::Shared(&nested[j])),
                    field.cmp(other),
                );
                assert_eq!(
                    nested[i]
                        .condition_storage_key()
                        .cmp(&nested[j].condition_storage_key()),
                    field.cmp(other),
                );
            }
        }
    }

    #[test]
    fn nested_boolean_comparison_keeps_the_overflow_operands() {
        let _session = crate::kernel::VerificationSession::enter();
        let value = OldMachineTerm::var(Variable(10994006));
        let cast = OldMachineTerm::cast_node(
            MachineCastSpelling::Generic,
            MachineIntegerType::UInt8,
            MachineIntegerType::Int32,
            value.clone(),
        );
        let compare = |left| {
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                [&left, &OldMachineTerm::constant(8)],
            )
        };
        let nested = |condition: &StoredConditionTerm| {
            let guard = condition.kernel_operand();
            StoredConditionTerm::from_root(KernelTerm::boolean_if_raw([
                guard.clone(),
                KernelTerm::boolean_equal_raw([guard, KernelTerm::boolean_literal(false)]),
                KernelTerm::boolean_literal(true),
            ]))
            .unwrap()
        };
        let written = compare(cast);
        let stored = nested(&written);
        let root = stored.root().unwrap();
        assert_eq!(root.children()[0], root.children()[1].children()[0]);
        assert_eq!(
            StoredConditionTerm::from_root(root.children()[0].clone())
                .unwrap()
                .written_comparison_operands(),
            written.written_comparison_operands()
        );
        let facts = ConditionFacts::default().with_inserted(stored.clone(), false);
        assert_eq!(facts.stored_value(&stored), Some(false));
        assert_eq!(facts.stored_value(&nested(&compare(value.clone()))), None);
        assert!(!root.has_cached_native_argument());
        let unusual = compare(OldMachineTerm::Cast {
            spelling: MachineCastSpelling::UInt32From64,
            from: MachineIntegerType::UInt8,
            to: MachineIntegerType::UInt32,
            value: Box::new(value),
        });
        let nested = nested(&unusual);
        let guard = &nested.root().unwrap().children()[0];
        assert_eq!(
            format!(
                "{:?}",
                StoredConditionTerm::from_root(guard.clone()).unwrap()
            ),
            format!("{unusual:?}")
        );
    }

    #[test]
    fn nested_comparison_shift_keeps_the_count_type_and_written_operands() {
        use MachineIntegerType as T;
        let _session = crate::kernel::VerificationSession::enter();
        for (word, count) in [(T::Int32, T::UInt64), (T::UInt64, T::Int32)] {
            let variable = OldMachineTerm::var(Variable(87654127));
            let count_expression = OldMachineTerm::written_binary(
                count,
                MachineBinaryOp::Add,
                variable.clone(),
                variable.clone(),
            );
            let shift = OldMachineTerm::written_binary(
                word,
                MachineBinaryOp::ShiftRight,
                variable.clone(),
                count_expression,
            );
            let comparison = StoredConditionTerm::from_written_machine_comparison(
                word,
                CompareRelation::LessThan,
                [&shift, &variable],
            );
            let root = comparison.kernel_operand();
            let retained = &root.children()[0];
            let (_, MachineBinaryOp::ShiftRight, [_, MachineOperandView::Shared(right)]) =
                MachineOperandView::Shared(retained).binary().unwrap()
            else {
                panic!("expected a retained shift");
            };
            assert_eq!(right.ty(), &KernelType::Program(count.program_type()));
            assert_eq!(
                comparison.written_comparison_operands(),
                Some((word, CompareRelation::LessThan, [&shift, &variable])),
            );
        }
    }

    #[test]
    fn nested_machine_comparison_reuses_the_exact_arithmetic_root() {
        let _session = crate::kernel::VerificationSession::enter();
        for (signed, unsigned, initial, atom) in [
            (
                MachineIntegerType::Int32,
                MachineIntegerType::UInt32,
                OldMachineTerm::uint32_constant(0xf1234567),
                OldMachineTerm::uint32_constant(42),
            ),
            (
                MachineIntegerType::Int64,
                MachineIntegerType::UInt64,
                OldMachineTerm::uint64_constant(0xf123456789abcdef),
                OldMachineTerm::uint64_constant(42),
            ),
            (
                MachineIntegerType::Int64,
                MachineIntegerType::UInt64,
                crate::kernel::KernelTerm::thread_handle(ThreadHandleId(10994003))
                    .retained_machine_leaf()
                    .unwrap(),
                crate::kernel::KernelTerm::thread_handle(ThreadHandleId(10994004))
                    .retained_machine_leaf()
                    .unwrap(),
            ),
        ] {
            let mut operand = initial;
            for index in 0..24 {
                operand = OldMachineTerm::written_unary(
                    signed,
                    MachineUnaryOp::BitwiseNot,
                    OldMachineTerm::written_binary(
                        unsigned,
                        MachineBinaryOp::ShiftRight,
                        operand,
                        OldMachineTerm::var(Variable(10993900 + index)),
                    ),
                );
            }

            let variable = OldMachineTerm::var(Variable(10993999));
            for (relation, left, right) in [
                (CompareRelation::GreaterThan, &atom, &operand),
                (CompareRelation::Equal, &variable, &operand),
                (CompareRelation::Equal, &operand, &variable),
                (CompareRelation::Equal, &operand, &operand),
                (CompareRelation::Equal, &atom, &operand),
                (CompareRelation::Equal, &operand, &atom),
            ] {
                let written = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    unsigned,
                    relation,
                    [left, right],
                );
                assert_eq!(
                    written.written_comparison_operands(),
                    Some((unsigned, relation, [left, right]))
                );
            }
        }
    }

    #[test]
    fn stored_machine_comparison_preserves_cast_spelling_and_carriers() {
        use MachineCastSpelling as S;
        use MachineIntegerType as T;
        let _session = crate::kernel::VerificationSession::enter();
        for spelling in [
            S::Generic,
            S::Int64From32,
            S::UInt64From32,
            S::UInt32From64,
            S::Int64FromUInt32,
            S::UInt64FromInt32,
            S::UInt64FromInt64,
        ] {
            let (from, to) = spelling.legacy_formats().unwrap_or((T::Int8, T::UInt32));
            let operand = OldMachineTerm::cast_node(
                spelling,
                from,
                to,
                OldMachineTerm::var(Variable(10994005)),
            );
            let condition = |value| {
                crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    T::Int64,
                    CompareRelation::Equal,
                    [&value, &OldMachineTerm::int64_constant(3)],
                )
            };
            for value in [
                operand.clone(),
                OldMachineTerm::cast_node(S::Generic, to, T::UInt64, operand),
            ] {
                let written = condition(value.clone());
                let stored = written.clone();
                let root = stored.root().expect("shared cast comparison");
                assert_eq!(
                    root,
                    &KernelTermImport::for_exact_field_inputs().stored_condition(&written)
                );
                assert_eq!(written.written_comparison_operands().unwrap().2[0], &value);
            }
            if spelling.legacy_formats().is_some() {
                let cast = OldMachineTerm::Cast {
                    spelling,
                    from: T::UInt8,
                    to,
                    value: Box::new(OldMachineTerm::constant(3)),
                };
                let written = condition(cast.clone());
                assert_eq!(written.written_comparison_operands().unwrap().2[0], &cast);
            }
        }
    }

    #[test]
    fn nested_machine_equality_preserves_registered_load_names() {
        let _session = crate::kernel::VerificationSession::enter();
        for (format, kind, one) in [
            (
                MachineIntegerType::Int32,
                LoadKind::Int32,
                OldMachineTerm::constant(1),
            ),
            (
                MachineIntegerType::Int64,
                LoadKind::Bits64,
                OldMachineTerm::int64_constant(1),
            ),
        ] {
            let read = OldMachineTerm::read_named(
                ProgramPoint::at(&intern_memory(SymbolicMemory::new())),
                Address::symbolic(Variable(10994000)),
                kind,
            );
            let (name, _) = crate::kernel::eval::load_variable_for_term(&read).unwrap();
            let operand = OldMachineTerm::written_binary(
                format,
                MachineBinaryOp::Add,
                OldMachineTerm::written_unary(
                    format,
                    MachineUnaryOp::BitwiseNot,
                    OldMachineTerm::var(name),
                ),
                one,
            );
            let written = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                format,
                CompareRelation::Equal,
                [&operand, &OldMachineTerm::var(Variable(10994001))],
            );
            let stored = written.clone();
            let _root = stored.root().expect("shared equality");
            assert_eq!(stored.written_comparison_operands().unwrap().2[0], &operand);

            let numeric = SharedMachineIntegerTerm::import_arithmetic(format, &operand).unwrap();
            assert!(numeric.shared_operand().unwrap().has_machine_reads());
        }
    }

    #[test]
    fn stored_shallow_machine_comparisons_preserve_written_format_relation_and_operands() {
        let _session = crate::kernel::VerificationSession::enter();
        let signed = OldMachineTerm::constant(1);
        let unsigned = OldMachineTerm::uint32_constant(u32::MAX);
        let wide = OldMachineTerm::uint64_constant(u64::MAX);
        for (format, relation, left, right) in [
            (
                MachineIntegerType::Int32,
                CompareRelation::GreaterEqual,
                OldMachineTerm::written_unary(
                    MachineIntegerType::Int32,
                    MachineUnaryOp::BitwiseNot,
                    unsigned.clone(),
                ),
                OldMachineTerm::written_binary(
                    MachineIntegerType::UInt32,
                    MachineBinaryOp::Divide,
                    OldMachineTerm::var(Variable(10993895)),
                    signed.clone(),
                ),
            ),
            (
                MachineIntegerType::UInt32,
                CompareRelation::Equal,
                unsigned.clone(),
                OldMachineTerm::var(Variable(10993893)),
            ),
            (
                MachineIntegerType::UInt64,
                CompareRelation::GreaterThan,
                OldMachineTerm::var(Variable(10993894)),
                wide.clone(),
            ),
            (
                MachineIntegerType::UInt64,
                CompareRelation::LessEqual,
                OldMachineTerm::var(Variable(10993892)),
                OldMachineTerm::var(Variable(10993891)),
            ),
            (
                MachineIntegerType::UInt64,
                CompareRelation::Equal,
                wide.clone(),
                wide,
            ),
            (
                MachineIntegerType::Int32,
                CompareRelation::GreaterThan,
                unsigned.clone(),
                signed.clone(),
            ),
            (
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                signed,
                unsigned,
            ),
        ] {
            let written = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                format,
                relation,
                [&left, &right],
            );
            let fresh = StoredConditionTerm::written_machine_comparison(
                format,
                relation,
                [&left, &right].map(MachineOperandView::Old),
            );
            for field in [&fresh, &written] {
                assert_eq!(
                    field.written_comparison_operands(),
                    Some((format, relation, [&left, &right]))
                );
                let root = field.root().unwrap();

                assert!(!root.has_cached_native_argument());
            }
            assert_eq!(hash(&fresh), hash(&written));
        }
    }

    #[test]
    fn a_stored_comparison_reuses_its_conditional_operand_without_exports() {
        let _session = crate::kernel::VerificationSession::enter();
        let value = OldMachineTerm::if_then_else_stored(
            crate::kernel::StoredConditionTerm::variable(Variable(10993740)),
            OldMachineTerm::var(Variable(10993741)),
            OldMachineTerm::constant(3),
        );
        let native = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::LessEqual,
            [&value, &OldMachineTerm::constant(9)],
        );
        let exports = KernelTermExport::machine_export_count();
        let (_, relation, [left, right]) = native.written_comparison_operands().unwrap();
        assert_eq!(relation, CompareRelation::LessEqual);
        assert_eq!(left, &value);
        assert_eq!(right, &OldMachineTerm::constant(9));

        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn condition_proposition_storage_keeps_roots_and_native_fact_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        for condition in [
            crate::kernel::StoredConditionTerm::constant(false),
            crate::kernel::StoredConditionTerm::constant(true),
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                [
                    &OldMachineTerm::var(Variable(10993712)),
                    &OldMachineTerm::constant(9),
                ],
            ),
            StoredConditionTerm::variable(Variable(10993711)),
        ] {
            let root = condition.kernel_operand();
            for truth in [false, true] {
                let native = Proposition::condition_is(condition.clone(), truth);
                let shared = Proposition::condition_is(
                    StoredConditionTerm::from_root(root.clone()).unwrap(),
                    truth,
                );
                let Proposition::ConditionIs(stored, actual_truth) = shared.clone() else {
                    unreachable!();
                };
                assert_eq!(stored.root(), Some(&root));
                assert_eq!(actual_truth, truth);
                assert_eq!(shared, native);
                assert_eq!(shared.cmp(&native), std::cmp::Ordering::Equal);
                assert_eq!(hash(&shared), hash(&native));
                assert_eq!(format!("{shared:?}"), format!("{native:?}"));
            }
        }
    }

    #[test]
    fn condition_proposition_visitors_keep_shared_substitution_and_native_scope() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = Variable(10993713);
        let condition = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            [&OldMachineTerm::var(variable), &OldMachineTerm::constant(3)],
        );
        let root = KernelTermImport::for_exact_field_inputs().stored_condition(&condition);
        let native = Proposition::condition_is(condition, false);
        let shared =
            Proposition::condition_is(StoredConditionTerm::from_root(root).unwrap(), false);
        for capture in [false, true] {
            let mut expected = Default::default();
            let mut actual = Default::default();
            if capture {
                crate::kernel::reasoning::collect_proposition_capture_variables(
                    &native,
                    &mut expected,
                );
                crate::kernel::reasoning::collect_proposition_capture_variables(
                    &shared,
                    &mut actual,
                );
            } else {
                crate::kernel::reasoning::collect_proposition_bitvector_variables(
                    &native,
                    &mut expected,
                );
                crate::kernel::reasoning::collect_proposition_bitvector_variables(
                    &shared,
                    &mut actual,
                );
            }
            assert_eq!(actual, expected);
            assert!(actual.contains(&variable));
        }
        let replacement = OldMachineTerm::var(Variable(10993714));
        let expected = crate::kernel::reasoning::substitute_bitvector_variable_in_proposition(
            &native,
            variable,
            &replacement,
        );
        let actual = crate::kernel::reasoning::substitute_bitvector_variable_in_proposition(
            &shared,
            variable,
            &replacement,
        );
        let Proposition::ConditionIs(stored, _) = &actual else {
            unreachable!();
        };
        assert!(stored.root().is_some());
        assert_eq!(actual, expected);
    }

    mod scaling_tests {
        use super::*;
        include!("../../scaling_tests/kernel/primitives/descriptor_values.rs");
    }
}

// Selected native DTO view for existing output assertions. Production stores
// and value visitors retain their common operands.
#[cfg(test)]
impl ExpressionOutcome<StoredProgramValue> {
    pub(crate) fn old_form(&self) -> ExpressionOutcome {
        self.clone().map_value(Into::into)
    }
}

#[cfg(test)]
mod proposition_outcome_tests {
    use super::*;
    #[test]
    fn expression_theorem_output_keeps_the_evaluators_common_root() {
        let _session = crate::kernel::VerificationSession::enter();
        let root =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(10993661));
        let state = ExecutionState::new().with_retained_local("result", root.clone().into());
        let exports = KernelTermExport::machine_export_count();
        let theorem = crate::kernel::prove_program_expression_evaluation(
            state,
            ProgramExpression::Variable("result".into()),
        )
        .unwrap();
        let Proposition::ProgramExpressionEvaluates {
            outcome: ExpressionOutcome::Value(value),
            ..
        } = theorem.proposition()
        else {
            panic!("value");
        };
        assert_eq!(value.root(), Some(&root));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[cfg(test)]
mod loadable_count_tests {
    use super::*;
    use std::hash::{Hash, Hasher};
    #[test]
    fn loadable_count_inputs_keep_exact_native_format_and_hash() {
        let _session = crate::kernel::VerificationSession::enter();
        let debug = |value: &dyn std::fmt::Debug| format!("{value:?}");
        for wide in [false, true] {
            for bytes in [
                OldMachineTerm::constant(7),
                OldMachineTerm::uint32_constant(7),
                OldMachineTerm::uint64_constant(7),
                OldMachineTerm::var(Variable(10993681)),
            ] {
                let stored = StoredMachineTerm::new(
                    if wide {
                        MachineIntegerType::UInt64
                    } else {
                        MachineIntegerType::Int32
                    },
                    bytes.clone(),
                );
                let fact = Proposition::MemoryLoadable {
                    point: Default::default(),
                    memory: SymbolicMemory::new(),
                    base: Address::symbolic(Variable(10993682)),
                    bytes: stored,
                    wide,
                };
                let Proposition::MemoryLoadable {
                    bytes: stored,
                    wide: actual,
                    ..
                } = &fact
                else {
                    unreachable!()
                };
                assert_eq!(*actual, wide);
                assert_eq!(stored.old_form(), &bytes);
                assert_eq!(debug(stored), debug(&bytes));
                let mut a = std::collections::hash_map::DefaultHasher::new();
                let mut b = std::collections::hash_map::DefaultHasher::new();
                stored.hash(&mut a);
                bytes.hash(&mut b);
                assert_eq!(a.finish(), b.finish());
            }
        }
    }
}

#[cfg(test)]
mod term_payload_contract_tests {
    use super::*;
    use crate::kernel::VerificationSession;
    use std::hash::{Hash, Hasher};

    fn hash(value: &impl Hash) -> u64 {
        let mut state = std::collections::hash_map::DefaultHasher::new();
        value.hash(&mut state);
        state.finish()
    }

    fn algebraic(pointer: Pointer) -> AlgebraicTerm {
        let mut value = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(
            ProgramType::Int32Pointer,
        )]);
        value.node = AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields: vec![AlgebraicValue::Program(ProgramValue::Pointer(pointer))],
        };
        value
    }

    #[test]
    fn integer_and_algebraic_carriers_preserve_exact_native_identity() {
        let _session = VerificationSession::enter();
        let integers = [
            IntegerTerm::constant_i64(7),
            IntegerTerm::Variable(Variable(991700)),
            IntegerTerm::Add(
                IntegerTerm::Variable(Variable(991700)).into(),
                IntegerTerm::constant_i64(0).into(),
            ),
        ];
        for value in &integers {
            let stored = StoredIntegerTerm::from(value.clone());
            assert!(
                stored
                    .root()
                    .is_some_and(KernelTerm::is_mathematical_integer)
            );
            assert_eq!(stored.old_form(), value);
            assert_eq!(hash(&stored), hash(value));
            assert_eq!(format!("{stored:?}"), format!("{value:?}"));
            for other in &integers {
                let other_stored = StoredIntegerTerm::from(other.clone());
                assert_eq!(stored == other_stored, value == other);
                assert_eq!(stored.cmp(&other_stored), value.cmp(other));
            }
            let retained = StoredIntegerTerm::from_root(
                KernelTermImport::for_exact_field_inputs().integer(&value.clone().into()),
            )
            .unwrap();
            assert_eq!(retained.old_form(), value);
            assert_eq!(retained, stored);
            assert_eq!(hash(&retained), hash(value));
            assert_eq!(stored.into_native_compat(), *value);
        }
        let pointer = Pointer::new(
            Address::symbolic(Variable(991701)),
            ProgramType::Int32Pointer,
        );
        let values = [
            algebraic(pointer.clone()),
            algebraic(pointer.with_declared_object_class(Some(
                crate::kernel::effective_type::CAccessClass::Scalar(
                    crate::kernel::effective_type::CScalarClass::Int,
                ),
            ))),
        ];
        for value in &values {
            let input = StoredAlgebraicTerm::from(value.clone());
            let root = KernelTermImport::for_exact_field_inputs().algebraic(value);
            let retained = StoredAlgebraicTerm::from_root(root).unwrap();
            assert!(input.root().is_none());
            // Equal stored terms hash alike, input or retained; the hash is the
            // storage key's, not the native term's.
            assert_eq!(hash(&input), hash(&retained));
            for stored in [&input, &retained] {
                assert_eq!(stored.old_form(), value);
                assert_eq!(format!("{stored:?}"), format!("{value:?}"));
                for other in &values {
                    let other = StoredAlgebraicTerm::from(other.clone());
                    assert_eq!(stored == &other, value == other.old_form());
                    assert_eq!(stored.cmp(&other), value.cmp(other.old_form()));
                }
            }
            let pointer = |value: &AlgebraicTerm| {
                let AlgebraicTermNode::Constructor { fields, .. } = &value.node else {
                    unreachable!()
                };
                let AlgebraicValue::Program(ProgramValue::Pointer(pointer)) = &fields[0] else {
                    unreachable!()
                };
                pointer.object_class()
            };
            assert_eq!(pointer(retained.old_form()), pointer(value));
        }
    }

    #[test]
    fn machine_descriptor_admission_preserves_word32_format_and_rejects_nonmachine_sorts() {
        let _session = VerificationSession::enter();
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
            let variables = [Variable(991710), Variable(991711)];
            let root = KernelTerm::arithmetic_binary(
                format,
                MachineBinaryOp::Add,
                variables.map(|variable| {
                    KernelTerm::variable(KernelType::Program(format.program_type()), variable)
                }),
            )
            .unwrap();
            let stored =
                StoredMachineTerm::from_value(ExecutionValue::Shared(root.clone())).unwrap();
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(stored.clone().root().map(KernelTerm::id), Some(root.id()));
            assert!(!root.has_cached_native_argument());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            let native = OldMachineTerm::written_binary(
                format,
                MachineBinaryOp::Add,
                OldMachineTerm::var(variables[0]),
                OldMachineTerm::var(variables[1]),
            );
            let input = StoredMachineTerm::from(native.clone());
            assert_eq!(stored.old_form(), &native);
            assert_eq!(stored, input);
            assert_eq!(hash(&stored), hash(&native));
        }
        for ty in [KernelType::Bool, KernelType::Program(ProgramType::Float32)] {
            let root = KernelTerm::variable(ty, Variable(991712));
            assert!(StoredMachineTerm::from_value(ExecutionValue::Shared(root.clone())).is_none());
            assert!(!root.has_cached_native_argument());
        }
    }

    #[test]
    fn retained_and_native_payload_clones_keep_growing_prefixes_unmaterialized() {
        let _session = VerificationSession::enter();
        let ty = KernelMatch::test_scrutinee(Vec::new()).algebraic_type;
        for size in [16, 64, 256] {
            let mut integer = KernelTerm::variable(KernelType::Integer, Variable(991720));
            let mut algebraic =
                KernelTerm::variable(KernelType::Algebraic(ty.clone()), Variable(991721));
            for _ in 0..size {
                integer = KernelTerm::integer_operation(
                    KernelIntegerOperator::Add,
                    vec![integer.clone(), integer],
                )
                .unwrap();
                algebraic = KernelTerm::algebraic_call(
                    ty.clone(),
                    "stored_shared_dag".into(),
                    vec![(algebraic.clone(), None), (algebraic, None)],
                );
            }
            let exports = (
                KernelTermExport::machine_export_count(),
                KernelTermExport::algebraic_export_count(),
            );
            let integers = StoredIntegerTerm::from_root(integer.clone()).unwrap();
            let algebraics = StoredAlgebraicTerm::from_root(algebraic.clone()).unwrap();
            for _ in 0..32 {
                assert_eq!(
                    integers.clone().root().map(KernelTerm::id),
                    Some(integer.id())
                );
                assert_eq!(
                    algebraics.clone().root().map(KernelTerm::id),
                    Some(algebraic.id())
                );
                assert!(!integer.has_cached_native_argument());
                assert!(!algebraic.has_cached_native_argument());
            }
            assert_eq!(
                (
                    KernelTermExport::machine_export_count(),
                    KernelTermExport::algebraic_export_count()
                ),
                exports
            );
            let native = StoredIntegerTerm::from(IntegerTerm::Variable(Variable(991722)));
            assert!(std::ptr::eq(native.old_form(), native.clone().old_form()));
        }
    }

    #[test]
    fn consuming_program_storage_moves_an_owned_native_address_prefix() {
        for size in [16, 64, 256] {
            let mut offset = AddressOffset::constant(0);
            for index in 0..size {
                offset = AddressOffset::raw_add(
                    offset,
                    AddressOffset::variable(Variable(991730 + index)),
                );
            }
            let value = ProgramValue::pointer(Address::new(
                AddressBase::Symbolic(Variable(991729)),
                offset,
            ));
            let ProgramValue::Pointer(pointer) = &value else {
                unreachable!()
            };
            let OffsetView::Add(left, right) = pointer.address().offset.view() else {
                unreachable!()
            };
            let allocations = [std::ptr::from_ref(left), std::ptr::from_ref(right)];
            let value = ProgramValue::from(StoredProgramValue::from(value));
            let ProgramValue::Pointer(pointer) = value else {
                unreachable!()
            };
            let address = pointer.into_pointer();
            let OffsetView::Add(left, right) = address.offset.view() else {
                unreachable!()
            };
            assert_eq!(
                [std::ptr::from_ref(left), std::ptr::from_ref(right)],
                allocations
            );
        }
    }
}

#[test]
fn exact_written_read_names_only_a_registered_load() {
    let _session = crate::kernel::VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
    let kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
    let point = crate::kernel::ExecutionState::new()
        .begin_function_entry_memory()
        .program_point()
        .for_exact_read();
    let address = Address::symbolic(Variable(997_658));
    crate::kernel::eval::record_read_access_width(&point, &address, kind, 16);
    let read = WrittenMachineRead::named(point.clone(), Box::new(address.clone()), kind);
    let root = KernelTerm::from_owned_machine_read(format, read.clone());
    let raw = KernelTerm::scalar_read_descriptor(format, &point, &address, kind).unwrap();
    let exports = KernelTermExport::machine_export_count();
    for stored in [
        StoredMachineTerm(RetainedProgramValue::from_machine_read(
            format,
            read.clone(),
        )),
        StoredMachineTerm::from_root(root.clone()).unwrap(),
    ] {
        let (carrier, held) = stored.exact_written_read().unwrap();
        let (written_point, written_address, written_kind) = held.written_read_parts();
        assert_eq!(carrier, format);
        assert_eq!(held.identity(), read.identity());
        assert!(written_point.written_read_key() == point.written_read_key());
        assert_eq!((written_address, written_kind), (&address, kind));
        assert_eq!(
            crate::kernel::eval::read_access_width(written_point, written_address, written_kind),
            Some(16)
        );
        assert!(!stored.has_written_output());
    }
    assert!(
        matches!(
            root.integer_read_form(),
            Some(crate::kernel::IntegerReadForm::Descriptor { .. })
        ) && !root.has_cached_machine_leaf()
    );
    // A descriptor at the registered load names that same read.
    let stored = StoredMachineTerm::from_root(raw.clone()).unwrap();
    let (carrier, held) = stored.exact_written_read().expect("registered load");
    assert_eq!(carrier, format);
    assert_eq!(held.identity(), read.identity());
    assert!(!raw.has_cached_machine_leaf());
    // A descriptor at a cell no read has registered owns no read.
    let unregistered = Address::symbolic(Variable(997_659));
    let cold = KernelTerm::scalar_read_descriptor(format, &point, &unregistered, kind).unwrap();
    let loads = crate::kernel::interned_load_contents();
    let cold = StoredMachineTerm::from_root(cold).unwrap();
    assert!(cold.exact_written_read().is_none());
    assert_eq!(crate::kernel::interned_load_contents(), loads);
    let wrong_carrier =
        StoredMachineTerm::from_root(root.with_machine_observation_type(MachineIntegerType::Int32))
            .unwrap();
    assert!(wrong_carrier.exact_written_read().is_none());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert!(raw.machine_read_leaf().is_some());
}

#[test]
fn retained_uint64_program_value_loans_the_same_read_to_modular_casts() {
    let _session = crate::kernel::VerificationSession::enter();
    let state = crate::kernel::ExecutionState::new().begin_function_entry_memory();
    let point = state.program_point();
    let address = Address::symbolic(Variable(997_662));
    let input =
        crate::kernel::eval::symbolic_load_value(&point, &address, ProgramType::UInt64).unwrap();
    let exports = KernelTermExport::machine_export_count();
    let (carrier, MachineOperandView::Shared(root)) = input.written_integer_operand().unwrap()
    else {
        panic!("the public field lends its admitted read");
    };
    assert_eq!(carrier, MachineIntegerType::UInt64);
    let read = root
        .owned_integer_read()
        .expect("expected the owned read")
        .into_owned();
    let identity = read.identity();
    let root = root.clone();
    let value = ExecutionValue::Native(input);
    assert_eq!(
        crate::kernel::spec::execution_machine_cast(&value, carrier, IntegerCastMode::Modulo)
            .as_ref(),
        Some(&root)
    );
    for dest in [MachineIntegerType::UInt32, MachineIntegerType::Int16] {
        let result =
            crate::kernel::spec::execution_machine_cast(&value, dest, IntegerCastMode::Modulo)
                .unwrap();
        let KernelTermNode::MachineCast { operand, .. } = result.node() else {
            panic!("expected a typed cast");
        };
        assert_eq!(operand, &root);
    }
    let signed = ProgramValue::Int64(crate::kernel::RetainedInt64::from_test_word(
        RetainedUInt64::from_exact_root(&root)
            .and_then(|word| word.written_read().cloned())
            .expect("an admitted read")
            .into_word(),
    ));
    let Some(ProgramValue::UInt64(converted)) =
        crate::kernel::machine_integer::conversion::convert_value(signed, carrier)
    else {
        panic!("the owned unsigned conversion should admit the signed read's cast");
    };
    let KernelTermNode::MachineCast { operand, .. } = converted.operand_root().node() else {
        panic!("the signed-to-unsigned conversion supplies a written cast");
    };
    // The signed read is an owned Int64 read: its typed descriptor.
    assert!(matches!(
        operand.integer_read_form(),
        Some(crate::kernel::IntegerReadForm::Descriptor { .. })
    ));
    assert!(operand.owned_integer_read().unwrap().identity() == identity);
    assert!(!operand.has_cached_machine_leaf());
    assert!(matches!(
        root.integer_read_form(),
        Some(crate::kernel::IntegerReadForm::Descriptor { .. })
    ));
    assert!(root.owned_integer_read().unwrap().identity() == identity);
    assert!(!root.has_cached_machine_leaf());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[cfg(test)]
mod checked_uint64_constructor_tests {
    use super::*;
    use crate::kernel::{ExecutionState, VerificationSession};
    use std::hash::{DefaultHasher, Hash, Hasher};

    fn hash(value: &impl Hash) -> u64 {
        let mut hasher = DefaultHasher::new();
        value.hash(&mut hasher);
        hasher.finish()
    }

    #[test]
    fn public_unsigned_word_and_address_admission_use_the_selected_read() {
        let _session = VerificationSession::enter();
        let site = ExecutionState::new().program_point().for_exact_read();
        let address = Address::symbolic(Variable(994_600));
        let carrier = MachineIntegerType::UInt64;
        let kind = LoadKind::of_type(carrier.program_type()).unwrap();
        let read = KernelMemoryRead::at(site.clone(), &address).written_read(kind);
        let word = read.clone().into_word();
        let exports = KernelTermExport::machine_export_count();
        let ProgramValue::UInt64(value) = crate::kernel::uint64(word.clone()).unwrap() else {
            panic!("UInt64 admission");
        };
        assert_eq!(value.written_read().unwrap().identity(), read.identity());
        let decoded = Address::from_integer_address(word).unwrap();
        assert_eq!(decoded, Address::from_registered_word_address(value));
        assert_eq!(
            Address::from_integer_address(OldMachineTerm::uint64_constant(0)),
            Some(Address::null())
        );
        let float_read = KernelMemoryRead::at(site, &address).written_read(LoadKind::Float64);
        let unsupported = float_read.into_word();
        assert_eq!(
            crate::kernel::uint64(unsupported.clone()),
            Err(unsupported.clone())
        );
        assert!(Address::from_integer_address(unsupported).is_none());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn actual_uint64_numeric_address_keeps_raw_declared_load_name() {
        let _session = VerificationSession::enter();
        let cell = Address::symbolic(Variable(994_603));
        let point = ExecutionState::new().program_point().for_exact_read();
        let variable =
            crate::kernel::eval::load_variable_for_exact_cell(&point, &cell, LoadKind::Bits64, 8);
        let word = OldMachineTerm::var(variable);
        assert_eq!(crate::kernel::uint64(word.clone()), Err(word.clone()));

        let exports = KernelTermExport::machine_export_count();
        let decoded = Address::from_integer_address(word.clone()).expect("raw numeric address");
        let root = KernelTerm::integer_pointer_word(&decoded);
        let operand = MachineOperandView::Shared(&root);
        assert_eq!(operand.variable(), Some(&variable));
        assert!(operand.written_read_point().is_none());
        assert!(!root.has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(decoded.integer_address_bits(), Some(&word));
    }

    #[test]
    fn reconstructing_retained_address_arithmetic_preserves_the_written_word() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let literal = |bits| KernelTerm::machine_word(format, bits);
        let variable =
            KernelTerm::variable(KernelType::Program(ProgramType::UInt64), Variable(994_608));
        let variable_add =
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [variable, literal(8)]);
        let zero = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Subtract,
            [literal(7), literal(7)],
        );
        for root in [variable_add, zero] {
            let value = RetainedUInt64::from_written_operator(root.clone()).unwrap();
            let legacy =
                Address::from_integer_address(value.export_written_word().unwrap()).unwrap();
            let exports = KernelTermExport::machine_export_count();
            let actual = Address::from_numeric_program_word(&ProgramValue::UInt64(value)).unwrap();
            assert_eq!(actual, legacy);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            if let Some(slot) = actual.shared().integer_address_operand() {
                assert_eq!(slot.written_operand_root(), Some(&root));
                assert!(!slot.has_written_machine_output());
            } else {
                assert_eq!(actual, Address::null());
            }
        }
    }

    #[test]
    fn actual_uint64_boxed_complete_word_returns_its_original_pointer_record() {
        let _session = VerificationSession::enter();
        let origin = Address::symbolic(Variable(994_610));
        let source = ProgramValue::uint64_literal(u64::MAX).complete_word(origin.clone());
        let argument = PureFunctionArgument::Value(source.clone());
        let term = KernelTermImport::default().argument(&argument);

        let exports = KernelTermExport::machine_export_count();
        assert!(RetainedUInt64::from_exact_root(&term).is_none());
        assert_eq!(ExecutionValue::Shared(term.clone()).into_native(), source);
        assert!(source.written_integer_operand().is_none());
        assert!(!term.has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let ProgramValue::PointerInteger(record) = source else {
            panic!("complete pointer record");
        };
        assert_eq!(record.pointer.address(), &origin);
        assert_eq!(record.numeric.program_type(), ProgramType::UInt64);
    }

    #[test]
    fn actual_uint64_allocation_token_keeps_symbolic_mathematical_size() {
        let _session = VerificationSession::enter();
        let base = Address::symbolic(Variable(994_604));
        let old_word = |variable, destination| OldMachineTerm::IntegerToMachine {
            value: IntegerTerm::Variable(Variable(variable)).into(),
            destination,
        };
        let word = old_word(994_605, MachineIntegerType::UInt64);
        let other = old_word(994_606, MachineIntegerType::UInt64);
        let wrong = old_word(994_605, MachineIntegerType::Int64);
        assert_eq!(crate::kernel::uint64(wrong.clone()), Err(wrong));

        let size = AllocationSize::new(word.clone(), AllocationSizeKind::UInt64);
        let exports = KernelTermExport::machine_export_count();
        let Some(ProgramValue::UInt64(token)) = size.token_value() else {
            panic!("symbolic mathematical size");
        };
        let admitted = RetainedUInt64::from_exact_word(word.clone()).unwrap();
        let other_token = RetainedUInt64::from_exact_word(other.clone()).unwrap();
        assert_eq!(token, admitted);
        assert_eq!(hash(&token), hash(&word));
        assert_eq!(token.cmp(&other_token), word.cmp(&other));
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        let resource = ResourceFact::own_heap_allocation(base.clone(), &size);
        let (actual_base, round_trip) = resource.allocation_size().expect("wide allocation");
        assert_eq!(actual_base.address(), &base);
        assert_eq!(round_trip, size);
        assert_eq!(round_trip.token_value(), Some(ProgramValue::UInt64(token)));
    }

    #[test]
    fn checked_uint64_constructor_spelling_and_carrier() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let raw = OldMachineTerm::uint32_constant(19);
        let OldMachineTerm::RetainedLiteral(leaf) = &raw else {
            panic!("unsigned literal");
        };
        let shared = OldMachineTerm::SharedLeaf(leaf.clone());
        let exports = KernelTermExport::machine_export_count();
        let exact_key = RetainedUInt64::from_exact_word(raw.clone()).unwrap();
        let shared_key = RetainedUInt64::from_exact_word(shared.clone()).unwrap();
        assert_eq!(hash(&exact_key), hash(&raw));
        assert_eq!(hash(&shared_key), hash(&shared));
        assert_eq!(exact_key.cmp(&shared_key), raw.cmp(&shared));
        assert_ne!(exact_key, shared_key);

        let exact =
            super::super::kernel_term::wrap_exact_machine_value(format, raw.clone()).unwrap();
        let normalized = format.value_from_term(raw.clone()).unwrap();
        let (carrier, exact_view) = exact.written_integer_operand().unwrap();
        let (normalized_carrier, normalized_view) = normalized.written_integer_operand().unwrap();
        assert_eq!((carrier, normalized_carrier), (format, format));
        assert_eq!(
            exact_view.written_literal_bits(),
            Some((MachineIntegerType::UInt32, 19))
        );
        assert_eq!(
            normalized_view.written_literal_bits(),
            Some((MachineIntegerType::Int32, 19))
        );
        assert_ne!(exact, normalized);
        let complete = exact.complete_word(Address::symbolic(Variable(1_033_918)));
        assert!(complete.written_integer_operand().is_none());
        assert_eq!(
            complete
                .numeric_value()
                .written_integer_operand()
                .unwrap()
                .0,
            format
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        let wide = OldMachineTerm::machine_constant(
            MachineIntegerConstant::from_bits(MachineIntegerType::UInt128.format(), 19).unwrap(),
        );
        assert!(
            super::super::kernel_term::wrap_exact_machine_value(format, wide.clone()).is_none()
        );
        assert!(format.value_from_term(wide).is_none());
    }

    #[test]
    fn signed_registered_read_stays_selected_through_stored_program_value() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int64;
        let kind = LoadKind::of_type(format.program_type()).unwrap();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point()
            .for_indexed_cell_read();
        let address = Address::symbolic(Variable(1_033_918));
        crate::kernel::eval::record_read_access_width(&point, &address, kind, 8);
        let read = WrittenMachineRead::named(point.clone(), Box::new(address.clone()), kind);
        let exports = KernelTermExport::machine_export_count();
        let payload = RetainedInt64::from_read(read.clone()).unwrap();
        let stored = RetainedProgramValue::from(ProgramValue::Int64(payload.clone()));
        let Some(ProgramValue::Int64(output)) = stored.registered_read_value() else {
            panic!("a registered signed read should rewrap as Int64");
        };
        assert_eq!(output, payload);
        let written = output.written_read().unwrap();
        let (selected, written_address, written_kind) = written.written_read_parts();
        assert!(selected.written_read_key() == point.written_read_key());
        assert_eq!(written_address, &address);
        assert_eq!(written_kind, kind);
        assert_eq!(written.identity(), read.identity());
        assert_eq!(
            crate::kernel::eval::read_access_width(selected, written_address, written_kind),
            Some(8),
        );
        assert!(!stored.has_written_machine_output());
        assert!(!output.operand_root().has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn checked_uint64_constructor_keeps_existing_selected_read() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let kind = LoadKind::of_type(format.program_type()).unwrap();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let exact = point.clone().for_exact_read();
        let indexed = point.for_indexed_cell_read();
        let address = Address::symbolic(Variable(1_033_915));
        for selected in [&exact, &indexed] {
            crate::kernel::eval::record_read_access_width(selected, &address, kind, 16);
        }
        let exact_read = WrittenMachineRead::named(exact.clone(), Box::new(address.clone()), kind);
        let indexed_read =
            WrittenMachineRead::named(indexed.clone(), Box::new(address.clone()), kind);
        let indexed_read_identity = indexed_read.identity();
        let exports = KernelTermExport::machine_export_count();
        let first = RetainedUInt64::from_exact_word(exact_read.clone().into_word()).unwrap();
        let second = RetainedUInt64::from_exact_word(indexed_read.clone().into_word()).unwrap();
        assert_eq!(first, second);
        let written_cast = OldMachineTerm::Cast {
            spelling: MachineCastSpelling::UInt64FromInt64,
            value: Box::new(indexed_read.clone().into_word()),
            from: MachineIntegerType::Int64,
            to: format,
        };
        let retained_cast = RetainedUInt64::from_exact_word(written_cast.clone()).unwrap();
        assert_eq!(hash(&retained_cast), hash(&written_cast));

        for (selected, read, producer) in [
            (exact, exact_read, first),
            (indexed.clone(), indexed_read, second),
        ] {
            let stored = producer.clone().into_stored();
            let (outer, held) = stored.exact_written_read().unwrap();
            let (actual, actual_address, actual_kind) = held.written_read_parts();
            assert_eq!(outer, format);
            assert_eq!(held.identity(), read.identity());
            assert!(actual.written_read_key() == selected.written_read_key());
            assert_eq!(actual.is_exact_read(), selected.is_exact_read());
            assert_eq!(actual_address, &address);
            assert_eq!(actual_kind, kind);
            assert_eq!(
                crate::kernel::eval::read_access_width(actual, actual_address, actual_kind),
                Some(16)
            );
            assert!(
                matches!(
                    producer.operand_root().integer_read_form(),
                    Some(crate::kernel::IntegerReadForm::Descriptor { .. })
                ) && !producer.operand_root().has_cached_machine_leaf()
            );
            assert!(!producer.operand_root().has_cached_native_argument());
        }
        // A descriptor at the registered load is that read.
        let descriptor =
            KernelTerm::scalar_read_descriptor(format, &indexed, &address, kind).unwrap();
        let admitted = RetainedUInt64::from_operator_result(descriptor.clone())
            .ok()
            .and_then(|word| word.written_read().cloned())
            .expect("registered load");
        assert_eq!(admitted.identity(), indexed_read_identity);
        assert!(KernelTermExport::default().argument(&descriptor).is_ok());
        // A descriptor at a cell no read has registered is refused.
        let unregistered = Address::symbolic(Variable(1_033_917));
        let cold =
            KernelTerm::scalar_read_descriptor(format, &indexed, &unregistered, kind).unwrap();
        assert!(RetainedUInt64::from_operator_result(cold.clone()).is_err());
        assert!(KernelTermExport::default().argument(&cold).is_err());
        assert!(!cold.has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        let wrong = WrittenMachineRead::named(
            indexed,
            Box::new(address),
            LoadKind::of_type(ProgramType::UInt32).unwrap(),
        );
        assert!(format.value_from_term(wrong.into_word()).is_none());
    }

    #[test]
    fn checked_owned_rewrap_preserves_the_registered_selection_and_refuses_unregistered_reads() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point()
            .for_indexed_cell_read();
        let address = Address::symbolic(Variable(1_044_397));
        let kind = LoadKind::Bits64;
        crate::kernel::eval::record_read_access_width(&point, &address, kind, 16);
        let read = WrittenMachineRead::named(point.clone(), Box::new(address.clone()), kind);
        let legacy = RetainedUInt64::from_exact_word(read.clone().into_word()).unwrap();
        let root = legacy.operand_root().clone();
        let stored = StoredMachineTerm::from_root(root.clone()).unwrap();
        let exports = KernelTermExport::machine_export_count();
        let admitted = RetainedUInt64::from_stored(&stored).unwrap();
        assert_eq!(root, *admitted.operand_root());
        assert_eq!(legacy, admitted);
        assert_eq!(legacy.cmp(&admitted), std::cmp::Ordering::Equal);
        assert_eq!(hash(&legacy), hash(&admitted));
        let held = admitted.written_read().unwrap();
        let (at, cell, actual_kind) = held.written_read_parts();
        assert_eq!(held.identity(), read.identity());
        assert_eq!(cell, &address);
        assert_eq!(actual_kind, kind);
        assert!(at.written_read_key() == point.written_read_key());
        assert_eq!(
            crate::kernel::eval::read_access_width(at, cell, kind),
            Some(16)
        );

        // A descriptor at the registered load is admitted as that read.
        let descriptor =
            KernelTerm::scalar_read_descriptor(format, &point, &address, kind).unwrap();
        let descriptor_input = StoredMachineTerm::from_root(descriptor.clone()).unwrap();
        let rewrapped = RetainedUInt64::from_stored(&descriptor_input).expect("registered load");
        assert_eq!(
            rewrapped.written_read().map(WrittenMachineRead::identity),
            Some(read.identity())
        );
        assert!(!descriptor.has_cached_native_argument());
        // A descriptor at a cell no read has registered is refused.
        let unregistered = Address::symbolic(Variable(1_044_398));
        let cold = KernelTerm::scalar_read_descriptor(format, &point, &unregistered, kind).unwrap();
        let cold_input = StoredMachineTerm::from_root(cold.clone()).unwrap();
        assert!(RetainedUInt64::from_stored(&cold_input).is_none());
        assert_eq!(cold_input.root(), Some(&cold));
        let signed = StoredMachineTerm::from_written_read(MachineIntegerType::Int64, read);
        assert!(RetainedUInt64::from_stored(&signed).is_none());
        assert!(!cold.has_cached_native_argument());
        assert!(
            matches!(
                root.integer_read_form(),
                Some(crate::kernel::IntegerReadForm::Descriptor { .. })
            ) && !root.has_cached_machine_leaf()
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn checked_uint64_constructor_preserves_arithmetic_child_order() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let a = KernelTerm::variable(
            KernelType::Program(ProgramType::UInt64),
            Variable(1_033_916),
        );
        let b = KernelTerm::machine_word(format, 9);
        let subtract = |children| {
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Subtract, children)
                .written_operator()
                .unwrap()
        };
        let left = subtract([a.clone(), b.clone()]);
        let right = subtract([b, a]);
        let exports = KernelTermExport::machine_export_count();
        let retained_left = RetainedUInt64::from_exact_word(left.clone()).unwrap();
        let retained_right = RetainedUInt64::from_exact_word(right.clone()).unwrap();
        assert_ne!(retained_left, retained_right);
        assert_eq!(hash(&retained_left), hash(&left));
        assert_eq!(retained_left.cmp(&retained_right), left.cmp(&right));
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        let address_word = KernelTerm::written_object_pointer_word(
            format,
            &Address::symbolic(Variable(1_033_917)),
            None,
        );
        let projected = RetainedUInt64::from_exact_word(address_word.clone())
            .expect("already projected numeric word");
        assert_eq!(hash(&projected), hash(&address_word));
        assert_eq!(projected.export_written_word(), Some(address_word));
    }
}

#[cfg(test)]
mod leaf_identity_tests {
    use super::*;
    use crate::kernel::VerificationSession;
    use std::hash::{DefaultHasher, Hash, Hasher};

    /// A stored comparison of literal and variable sides orders and hashes
    /// as its written operands do, and reading its identity never builds
    /// those operands.
    #[test]
    fn a_leaf_comparison_orders_and_hashes_as_its_written_operands() {
        use CompareRelation as Rel;
        use MachineIntegerType as Ty;
        let _session = VerificationSession::enter();
        let x = || OldMachineTerm::var(Variable(10_994_100));
        let y = || OldMachineTerm::var(Variable(10_994_101));
        let samples = [
            (Ty::Int32, Rel::LessThan, x(), OldMachineTerm::constant(5)),
            (Ty::Int32, Rel::LessThan, y(), OldMachineTerm::constant(5)),
            (Ty::Int32, Rel::LessEqual, OldMachineTerm::constant(6), x()),
            (Ty::Int32, Rel::Equal, x(), y()),
            (Ty::UInt32, Rel::Equal, y(), x()),
            (
                Ty::UInt32,
                Rel::LessThan,
                x(),
                OldMachineTerm::uint32_constant(9),
            ),
            (Ty::UInt32, Rel::GreaterEqual, y(), x()),
        ];
        let conditions = samples.map(|(format, relation, left, right)| {
            StoredConditionTerm::from_written_machine_comparison(format, relation, [&left, &right])
        });
        let hash = |condition: &StoredConditionTerm| {
            let mut state = DefaultHasher::new();
            condition.hash(&mut state);
            state.finish()
        };
        let roots = conditions
            .each_ref()
            .map(|condition| condition.root().expect("comparison root").clone());
        assert!(roots.iter().all(|root| !root.has_machine_leaf_output()));
        let orders = conditions
            .each_ref()
            .map(|left| conditions.each_ref().map(|right| left.cmp(right)));
        let hashes = conditions.each_ref().map(hash);
        assert!(roots.iter().all(|root| !root.has_machine_leaf_output()));
        let written = conditions.each_ref().map(|condition| {
            let (operator, operands) = condition
                .written_machine_predicate_operands()
                .expect("machine predicate");
            ConditionIdentity::machine_predicate(operator, operands)
        });
        for (index, identity) in written.iter().enumerate() {
            let mut state = DefaultHasher::new();
            identity.hash(&mut state);
            assert_eq!(hashes[index], state.finish());
            for (other, expected) in written.iter().zip(orders[index]) {
                assert_eq!(identity.cmp(other), expected);
            }
        }
    }

    /// A comparison of an operator side over compound children with a
    /// variable or literal side reads its identity through the views without
    /// a conversion, and orders and hashes as its written operands do.
    #[test]
    fn a_compound_side_against_a_keyed_side_reads_its_identity_without_export() {
        use CompareRelation as Rel;
        use MachineBinaryOp::{Add, Multiply};
        use MachineIntegerType as Ty;
        let _session = VerificationSession::enter();
        let x = || OldMachineTerm::var(Variable(10_994_200));
        let y = || OldMachineTerm::var(Variable(10_994_201));
        let wide = || OldMachineTerm::var(Variable(10_994_202));
        let binary = |op, left, right| OldMachineTerm::written_binary(Ty::Int32, op, left, right);
        let narrow = || OldMachineTerm::Cast {
            spelling: crate::kernel::MachineCastSpelling::Generic,
            from: Ty::Int64,
            to: Ty::Int32,
            value: Box::new(wide()),
        };
        let product = || binary(Add, binary(Multiply, x(), y()), OldMachineTerm::constant(1));
        let not =
            || OldMachineTerm::written_unary(Ty::Int32, MachineUnaryOp::BitwiseNot, product());
        let samples = [
            (Rel::LessThan, product(), x()),
            (Rel::LessThan, product(), y()),
            (Rel::Equal, product(), OldMachineTerm::constant(4)),
            (
                Rel::LessEqual,
                OldMachineTerm::constant(4),
                binary(Add, narrow(), x()),
            ),
            (Rel::Equal, binary(Add, narrow(), x()), y()),
            (Rel::GreaterEqual, not(), x()),
        ];
        let conditions = samples.map(|(relation, left, right)| {
            StoredConditionTerm::from_written_machine_comparison(
                Ty::Int32,
                relation,
                [&left, &right],
            )
        });
        let hash = |condition: &StoredConditionTerm| {
            let mut state = DefaultHasher::new();
            condition.hash(&mut state);
            state.finish()
        };
        let roots = conditions
            .each_ref()
            .map(|condition| condition.root().expect("comparison root").clone());
        let before = crate::omt_census::conversion_count();
        let orders = conditions
            .each_ref()
            .map(|left| conditions.each_ref().map(|right| left.cmp(right)));
        let hashes = conditions.each_ref().map(hash);
        assert_eq!(crate::omt_census::conversion_count(), before);
        assert!(roots.iter().all(|root| !root.has_machine_leaf_output()));
        let written = conditions.each_ref().map(|condition| {
            let (operator, operands) = condition
                .written_machine_predicate_operands()
                .expect("machine predicate");
            ConditionIdentity::machine_predicate(operator, operands)
        });
        for (index, identity) in written.iter().enumerate() {
            let mut state = DefaultHasher::new();
            identity.hash(&mut state);
            assert_eq!(hashes[index], state.finish(), "{index}");
            for (other, expected) in written.iter().zip(orders[index]) {
                assert_eq!(identity.cmp(other), expected, "{index}");
            }
        }
    }
}

#[cfg(test)]
mod stored_algebraic_order_tests {
    use super::*;

    /// A stored algebraic term orders, compares and hashes by its storage
    /// key: an input and a shared root of one value are equal and hash
    /// alike, and distinct values keep their native order.
    #[test]
    fn input_and_shared_algebraic_terms_order_by_native_order() {
        use std::hash::{Hash, Hasher};
        let _session = crate::kernel::VerificationSession::enter();
        let hash = |term: &StoredAlgebraicTerm| {
            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            term.hash(&mut hasher);
            hasher.finish()
        };
        let mut natives = (0..3)
            .map(|index| {
                let mut term = KernelMatch::test_scrutinee(vec![]);
                term.node = AlgebraicTermNode::Variable(Variable(997_400 + index));
                term
            })
            .collect::<Vec<_>>();
        natives.sort();
        let stored = |term: &AlgebraicTerm| {
            let input = StoredAlgebraicTerm::from(term.clone());
            let shared = StoredAlgebraicTerm::from_root(
                KernelTermImport::for_exact_field_inputs().algebraic(term),
            )
            .expect("algebraic root");
            (input, shared)
        };
        for (index, left) in natives.iter().enumerate() {
            let (input, shared) = stored(left);
            assert_eq!(input, shared);
            assert_eq!(hash(&input), hash(&shared));
            for right in &natives[index + 1..] {
                let (other_input, other_shared) = stored(right);
                assert!(input < other_shared && shared < other_input);
            }
        }
    }
}
