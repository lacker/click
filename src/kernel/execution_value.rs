//! Values retained between evaluation and execution boundaries.
//! Compatibility reads are explicit; a shared value owns only its common root.
use super::prelude::*;
use super::primitives::RetainedInt64;
pub(in crate::kernel) mod storage_keys;
use storage_keys::ProgramStorageKey;

#[derive(Clone, Debug, Eq)]
pub enum ExecutionValue {
    Native(ProgramValue),
    Shared(KernelTerm),
}

impl PartialEq for ExecutionValue {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Native(a), Self::Native(b)) => a == b,
            (Self::Shared(a), Self::Shared(b)) => {
                a == b
                    || (matches!(a.ty(), KernelType::Algebraic(_))
                        && a.ty() == b.ty()
                        && a.algebraic_syntax_equal(b))
                    || matches!((FloatOperandView::from_shared(a), FloatOperandView::from_shared(b)), (Some(a), Some(b)) if a.syntax_equal(b))
                    || (a.ty() == &KernelType::Bool
                        && b.ty() == &KernelType::Bool
                        && BooleanOperandView::Shared(a)
                            .syntax_equal(BooleanOperandView::Shared(b)))
                    || matches!((a.pointer_payload(), b.pointer_payload()),
                        (Some(a), Some(b)) if a.same_source_payload(b))
                    || match (a.old_pointer_value(), b.old_pointer_value()) {
                        (Some(a), Some(b)) => a == b,
                        _ => false,
                    }
                    || (a.ty() == b.ty()
                        && (a.has_machine_matches() || b.has_machine_matches())
                        && crate::kernel::shared_machine_syntax_equal(a, b))
            }
            _ => false,
        }
    }
}

impl ProgramValue {
    /// The `int32` value of the declared variable `variable`.
    pub(in crate::kernel) fn int32_variable(variable: Variable) -> Self {
        Self::Int32(crate::kernel::RetainedInt32::variable(variable))
    }

    /// The `int32` value of the literal `bits`.
    pub(in crate::kernel) fn int32_literal(bits: u32) -> Self {
        Self::Int32(crate::kernel::RetainedInt32::literal(bits.into()))
    }

    pub(in crate::kernel) fn from_word32_read(read: WrittenMachineRead) -> Option<Self> {
        match read.borrowed_identity().1 {
            LoadKind::Int32 => crate::kernel::RetainedInt32::from_read(read).map(Self::Int32),
            LoadKind::UInt32 => crate::kernel::RetainedUInt32::from_read(read).map(Self::UInt32),
            _ => None,
        }
    }

    pub(in crate::kernel) fn from_narrow_root(root: &KernelTerm) -> Option<Self> {
        match root.ty() {
            KernelType::Program(ProgramType::Int8) => {
                crate::kernel::RetainedInt8::from_exact_root(root).map(Self::Int8)
            }
            KernelType::Program(ProgramType::UInt8) => {
                crate::kernel::RetainedUInt8::from_exact_root(root).map(Self::UInt8)
            }
            KernelType::Program(ProgramType::Int16) => {
                crate::kernel::RetainedInt16::from_exact_root(root).map(Self::Int16)
            }
            KernelType::Program(ProgramType::UInt16) => {
                crate::kernel::RetainedUInt16::from_exact_root(root).map(Self::UInt16)
            }
            _ => None,
        }
    }

    pub(in crate::kernel) fn from_word32_root(root: &KernelTerm) -> Option<Self> {
        match root.ty() {
            KernelType::Program(ProgramType::Int32) => {
                crate::kernel::RetainedInt32::from_exact_root(root).map(Self::Int32)
            }
            KernelType::Program(ProgramType::UInt32) => {
                crate::kernel::RetainedUInt32::from_exact_root(root).map(Self::UInt32)
            }
            _ => None,
        }
    }

    pub(in crate::kernel) fn from_wide_root(root: &KernelTerm) -> Option<Self> {
        match root.ty() {
            KernelType::Program(ProgramType::Int128) => {
                crate::kernel::RetainedInt128::from_exact_root(root).map(Self::Int128)
            }
            KernelType::Program(ProgramType::UInt128) => {
                crate::kernel::RetainedUInt128::from_exact_root(root).map(Self::UInt128)
            }
            _ => None,
        }
    }

    pub(crate) fn int64_literal(value: i64) -> Self {
        Self::Int64(RetainedInt64::literal(value as u64))
    }

    pub(crate) fn uint64_literal(bits: u64) -> Self {
        Self::UInt64(RetainedUInt64::literal(bits))
    }

    /// Move the exact integer producer and its carrier. Non-integers,
    /// including complete pointer records, are returned intact.
    pub(in crate::kernel) fn into_written_integer(self) -> Result<StoredMachineTerm, Self> {
        Ok(match self {
            Self::UInt64(value) => value.into_stored(),
            Self::Int64(value) => value.into_stored(),
            Self::Int128(word) => word.into_stored(),
            Self::UInt128(word) => word.into_stored(),
            Self::Int16(word) => word.into_stored(),
            Self::UInt16(word) => word.into_stored(),
            Self::Int8(word) => word.into_stored(),
            Self::UInt8(word) => word.into_stored(),
            Self::Int32(word) => word.into_stored(),
            Self::UInt32(word) => word.into_stored(),
            value => return Err(value),
        })
    }
}

impl From<ProgramValue> for ExecutionValue {
    fn from(value: ProgramValue) -> Self {
        Self::Native(value)
    }
}
impl From<KernelTerm> for ExecutionValue {
    fn from(value: KernelTerm) -> Self {
        Self::Shared(value)
    }
}

impl LoadKind {
    /// Decode a terminal integer cell through 64 bits without opening its word.
    /// A symbolic sign cast, complete pointer word, or compound value needs
    /// its existing decoding path.
    pub(in crate::kernel) fn read_retained_integer_cell(
        self,
        stored: &ExecutionValue,
    ) -> Option<KernelTerm> {
        if stored.is_pointer_integer() {
            return None;
        }
        let (source, MachineOperandView::Shared(operand)) = stored.written_machine()? else {
            return None;
        };
        if stored.program_type() != source.program_type() || source.format().bits() > 64 {
            return None;
        }
        let decoding = if Self::of_type(source.program_type()) == Some(self) {
            // Bits64 reads preserve the signedness of the stored carrier.
            source
        } else if matches!(
            self,
            Self::Int8 | Self::UInt8 | Self::Int16 | Self::UInt16 | Self::Int32 | Self::UInt32
        ) {
            let destination = self.written_integer_format()?;
            if source.format().width() != destination.format().width() {
                return None;
            }
            destination
        } else {
            return None;
        };
        match operand.node() {
            KernelTermNode::MachineLiteral(_) if source == decoding => Some(operand.clone()),
            KernelTermNode::MachineLiteral(_) => crate::kernel::spec::execution_machine_cast(
                stored,
                decoding,
                crate::kernel::IntegerCastMode::Modulo,
            ),
            KernelTermNode::Variable(variable)
                if source == decoding && !crate::kernel::is_load_variable(variable) =>
            {
                Some(operand.clone())
            }
            _ => None,
        }
    }
}

impl ExecutionValue {
    pub fn shared(&self) -> Option<&KernelTerm> {
        match self {
            Self::Shared(root) => Some(root),
            Self::Native(_) => None,
        }
    }
    /// Test the selected complete word without assembling a retained scalar.
    pub(in crate::kernel) fn is_pointer_integer(&self) -> bool {
        match self {
            Self::Native(value) => matches!(value, ProgramValue::PointerInteger(_)),
            Self::Shared(root) => {
                if let Some(slot) = root.written_scalar_slot() {
                    return slot.is_pointer_integer();
                }
                matches!(
                    root.written_argument(),
                    Some(PureFunctionArgument::Value(ProgramValue::PointerInteger(_)))
                )
            }
        }
    }

    pub fn native_payload(&self) -> Option<&ProgramValue> {
        match self {
            Self::Native(value) => Some(value),
            Self::Shared(root) => root
                .old_pointer_value()
                .or_else(|| root.old_boolean_value())
                .or_else(|| {
                    matches!(root.node(), KernelTermNode::ImportedScalar(_))
                        .then(|| root.float_native_value())
                        .flatten()
                })
                .or_else(|| {
                    matches!(root.node(), KernelTermNode::Variable(_))
                        .then(|| root.algebraic_native_value())
                        .flatten()
                }),
        }
    }
    /// Store a borrowed output that refers to its root on the owning cell or
    /// descriptor. Caching it on the root would create an ownership cycle.
    #[cfg_attr(feature = "omt-census", track_caller)]
    fn stored_native<'a>(
        &'a self,
        output: &'a std::sync::OnceLock<Box<ProgramValue>>,
    ) -> &'a ProgramValue {
        match self {
            Self::Native(value) => value,
            Self::Shared(root)
                if matches!(
                    root.ty(),
                    KernelType::Program(
                        ProgramType::Int32
                            | ProgramType::UInt32
                            | ProgramType::UInt64
                            | ProgramType::Float32
                            | ProgramType::Float64
                    )
                ) || root.is_machine_variable()
                    || matches!(
                        root.node(),
                        KernelTermNode::ThreadHandle(_) | KernelTermNode::MachineLiteral(_)
                    ) =>
            {
                let _conversion = crate::omt_census::enter_if(output.get().is_none(), "old_form");
                output.get_or_init(|| Box::new(self.clone().into_native()))
            }
            Self::Shared(root) if root.requires_stored_boolean() => {
                let _conversion = crate::omt_census::enter_if(output.get().is_none(), "old_form");
                output.get_or_init(|| Box::new(root.boolean_value().expect("logical Bool")))
            }
            Self::Shared(root) => root
                .program_value_native_compat()
                .expect("stored program value"),
        }
    }
    /// The pointer this value holds. A shared handle whose export is itself
    /// is borrowed as its written pointer ([`SharedPointer::written_view`]).
    pub fn pointer(&self) -> Option<&Pointer> {
        let value = match self {
            Self::Native(value) => value,
            Self::Shared(root) => {
                if let Some(pointer) = root.pointer_payload().and_then(SharedPointer::written_view)
                {
                    return Some(pointer);
                }
                // Transitional: a handle whose export rebuilds it is read
                // through its compatibility export; it goes with the export.
                root.old_pointer_value()?
            }
        };
        match value {
            ProgramValue::Pointer(pointer) => Some(pointer),
            _ => None,
        }
    }
    /// The type of the pointer this value holds, read without exporting it.
    pub(crate) fn pointer_type(&self) -> Option<ProgramType> {
        self.shared_pointer()
            .map(|pointer| pointer.node().program_type)
    }
    pub(in crate::kernel) fn shared_pointer(&self) -> Option<&SharedPointer> {
        match self {
            Self::Native(ProgramValue::Pointer(pointer)) => Some(pointer.shared()),
            Self::Shared(root) => root.pointer_payload(),
            _ => None,
        }
    }

    /// Read the pointer's class without exporting its address, bounds or count.
    pub(crate) fn pointer_object_class(
        &self,
    ) -> Option<crate::kernel::effective_type::CAccessClass> {
        if let Some(pointer) = self.shared_pointer() {
            return pointer
                .retained_nonaddress_metadata()
                .object_class()
                .cloned();
        }
        let Self::Shared(root) = self else {
            return None;
        };
        let Some(PureFunctionArgument::Value(ProgramValue::Pointer(pointer))) =
            root.written_argument()
        else {
            return None;
        };
        pointer.object_class()
    }

    /// The defining cell of an undisplaced pointer read at an outcome boundary.
    pub(crate) fn pointer_read_cell(&self) -> Option<KernelMemoryRead> {
        let pointer = self.shared_pointer()?;
        if pointer.element_count_operand().is_some() {
            return None;
        }
        if let Some(KernelTermNode::PointerRead { point, address, .. }) =
            self.shared().map(KernelTerm::node)
        {
            return Some(KernelMemoryRead::new(point.clone(), address.clone()));
        }
        let address = pointer.node().address.written().ok()?;
        match (&address.base, address.offset.view()) {
            (AddressBase::Load(_) | AddressBase::FunctionSymbolic(_), OffsetView::Constant(0)) => {
                crate::kernel::equality_graph::logical_pointer_read_cell(address)
            }
            (AddressBase::ExternalArgument, OffsetView::Int32Scaled { index, .. }) => {
                let read = crate::kernel::scalar_read_observation(index.operand_view())?;
                Some(KernelMemoryRead::at(read.point, &read.pointer))
            }
            _ => None,
        }
    }

    pub(in crate::kernel) fn slice_length(&self) -> Option<Self> {
        let count = self.shared_pointer()?.selected_element_count_operand()?;
        Some(match count {
            MachineOperandView::Shared(root) => Self::Shared(root.clone()),
            MachineOperandView::Old(word) => Self::Native(wrap_exact_machine_value(
                MachineIntegerType::UInt64,
                word.clone(),
            )?),
        })
    }

    /// The word as the producing execution value presents it at a program
    /// boundary. Imported arguments can retain their own carrier and spelling.
    pub(crate) fn written_machine(&self) -> Option<(MachineIntegerType, MachineOperandView<'_>)> {
        if let Self::Shared(root) = self {
            if let Some(slot) = root.written_machine_slot()
                && let Some(producer) = slot.root()
            {
                let format = MachineIntegerType::from_program_type(slot.program_type())?;
                return Some((format, MachineOperandView::Shared(producer)));
            }
            if let Some(PureFunctionArgument::Value(value)) = root.written_argument() {
                return value.written_integer_operand();
            }
            if let KernelTermNode::ImportedScalar(input) = root.node() {
                return Some((
                    MachineIntegerType::from_program_type(input.carrier())?,
                    MachineOperandView::Old(input.value()),
                ));
            }
        }
        self.machine()
    }

    pub(in crate::kernel) fn same_written_value(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Native(left), Self::Native(right)) => left == right,
            (Self::Shared(left), Self::Shared(right)) if left == right => true,
            (Self::Shared(root), Self::Native(native))
            | (Self::Native(native), Self::Shared(root))
                if let Some(written) = ProgramValue::from_word32_root(root) =>
            {
                written == *native
            }
            (Self::Shared(left), Self::Shared(right))
                if let (Some(left), Some(right)) = (
                    ProgramValue::from_word32_root(left),
                    ProgramValue::from_word32_root(right),
                ) =>
            {
                left == right
            }
            _ => ProgramStorageKey::for_value(self) == ProgramStorageKey::for_value(other),
        }
    }

    /// Whether this execution result has the exact integer spelling named by
    /// the frontend, including the numeric part of a pointer-sized integer.
    pub(crate) fn matches_written_integer(&self, term: &OldMachineTerm) -> bool {
        match self {
            Self::Native(value) => match value.numeric_value() {
                ProgramValue::Bool(word) => word.matches_written(term),
                value => match value.written_integer_operand() {
                    Some((_, MachineOperandView::Old(word))) => word == term,
                    Some((_, MachineOperandView::Shared(root))) => {
                        Self::Shared(root.clone()).matches_written_integer(term)
                    }
                    None => false,
                },
            },
            Self::Shared(_) if self.program_type() == ProgramType::Bool => {
                ProgramStorageKey::for_value(self)
                    == ProgramStorageKey::Boolean(storage_keys::BooleanStorageKey::native(term))
            }
            Self::Shared(_)
                if MachineIntegerType::from_program_type(self.program_type()).is_some() =>
            {
                matches!(ProgramStorageKey::for_value(self), ProgramStorageKey::Scalar(_, key)
                    if key == storage_keys::ScalarStorageKey::native(term))
            }
            Self::Shared(_) => false,
        }
    }

    pub fn byte_width(&self) -> u32 {
        self.program_type().byte_width()
    }
    /// Retain supported numeric, algebraic and producer-defined pointer reads
    /// at their execution boundary, preserving exact payload syntax.
    pub(in crate::kernel) fn retain_native(value: ProgramValue) -> Self {
        if let Some(view) = FloatOperandView::from_value(&value) {
            return view.retained_operand().into();
        }
        if let ProgramValue::Parameter(term) = &value {
            return KernelTermImport::default().algebraic(term).into();
        }
        if let ProgramValue::Pointer(pointer) = &value
            && let Some(root) = KernelTerm::retained_pointer_read(pointer)
        {
            return Self::Shared(root);
        }
        if let Some((format, operand)) = value.written_integer_operand() {
            match operand {
                MachineOperandView::Shared(root) => return Self::Shared(root.clone()),
                MachineOperandView::Old(term) => {
                    if let Some(root) = KernelTermImport::default().machine_arithmetic(format, term)
                    {
                        return Self::Shared(root);
                    }
                }
            }
        }
        Self::Native(value)
    }

    /// Admit a completed address formation or cast. Load roots keep their
    /// definitions; other pointer producers are activated by their own slices.
    pub(in crate::kernel) fn retain_formed_pointer(value: ProgramValue) -> Self {
        let value = Self::retain_native(value);
        match value {
            Self::Native(ProgramValue::Pointer(pointer)) => {
                KernelTerm::shared_pointer_value(pointer.shared().clone()).into()
            }
            value => value,
        }
    }

    /// A branch handoff retains an existing producer root or admits its
    /// selected complete pointer value without changing any other carrier.
    pub(in crate::kernel) fn retain_pointer_result(self) -> Self {
        match self {
            Self::Native(value @ ProgramValue::Pointer(_)) => Self::retain_formed_pointer(value),
            value => value,
        }
    }

    pub(crate) fn resource_argument_at_type(self, expected: ProgramType) -> Self {
        let actual = self.program_type();
        if actual != expected && actual.is_pointer() && actual.pointer_types_compatible(expected) {
            self.with_pointer_binding(expected)
        } else {
            self
        }
    }

    pub(in crate::kernel) fn with_pointer_binding(self, program_type: ProgramType) -> Self {
        if !self.program_type().is_pointer() {
            return self;
        }
        if let Self::Shared(root) = &self
            && let Some(pointer) = root.pointer_payload()
        {
            return root
                .with_pointer_payload(pointer.with_binding_type(program_type))
                .into();
        }
        Self::retain_formed_pointer(self.into_native().retag_pointer(program_type))
    }

    /// Preserve the selected producer after an existing native conversion or
    /// entry-metadata operation. A changed address/type forms a new value.
    pub(in crate::kernel) fn retain_checked_pointer(&self, value: ProgramValue) -> Self {
        if let (Some(root), ProgramValue::Pointer(pointer)) = (self.shared(), &value) {
            return root.refined_pointer_argument(pointer).into();
        }
        if value.program_type().is_pointer() {
            Self::retain_formed_pointer(value)
        } else {
            Self::Native(value).retain_float_result()
        }
    }

    /// Same-type Boolean, algebraic and float coercions keep their source root.
    /// Other conversions retain the newly formed result.
    pub(in crate::kernel) fn retain_coerced_argument(&self, value: ProgramValue) -> Self {
        if self.shared().is_some_and(|root| {
            root.ty() == &KernelType::Bool
                || matches!(root.ty(), KernelType::Algebraic(_))
                || FloatOperandView::from_shared(root).is_some()
        }) && self.program_type() == value.program_type()
        {
            self.clone()
        } else {
            self.retain_checked_pointer(value)
        }
    }

    /// Retain one selected operand before crossing a native checking boundary.
    pub(in crate::kernel) fn common_operand(&self) -> KernelTerm {
        match self {
            Self::Shared(root) => root.clone(),
            Self::Native(ProgramValue::Pointer(pointer)) => {
                KernelTerm::retained_pointer_read(pointer)
                    .unwrap_or_else(|| KernelTerm::shared_pointer_value(pointer.shared().clone()))
            }
            Self::Native(value) => {
                KernelTermImport::default().argument(&PureFunctionArgument::Value(value.clone()))
            }
        }
    }

    /// Read the logical truth carried by a Bool value. Raw C words keep the
    /// existing nonzero test; already logical roots remain shared.
    pub(in crate::kernel) fn boolean(&self) -> Option<KernelTerm> {
        match self {
            Self::Shared(root) if root.ty() == &KernelType::Bool => Some(root.clone()),
            Self::Shared(root) => root.boolean_match_truth(),
            Self::Native(ProgramValue::Bool(word)) => Some(word.truth()),
            _ => None,
        }
    }

    pub(in crate::kernel) fn algebraic(&self) -> Option<KernelTerm> {
        match self {
            Self::Shared(root)
                if matches!(root.node(), KernelTermNode::ProgramParameter { .. }) =>
            {
                let KernelTermNode::ProgramParameter { operand } = root.node() else {
                    unreachable!()
                };
                Some(operand.clone())
            }
            Self::Shared(root) if matches!(root.ty(), KernelType::Algebraic(_)) => {
                Some(root.clone())
            }
            Self::Native(ProgramValue::Parameter(value)) => {
                Some(KernelTermImport::default().algebraic(value))
            }
            _ => None,
        }
    }

    pub(crate) fn float(&self) -> Option<FloatOperandView<'_>> {
        match self {
            Self::Shared(root) => FloatOperandView::from_shared(root),
            Self::Native(value) => FloatOperandView::from_value(value),
        }
    }

    /// Classify an evaluated float. Boxed program values can select a written
    /// conditional arm, while logical producers only fold closed arithmetic.
    pub(in crate::kernel) fn classify_float(
        &self,
        classification: crate::kernel::FloatClassification,
    ) -> Option<KernelTerm> {
        let operand = self.float()?;
        Some(match self {
            Self::Native(_) => operand.program_classification(classification),
            Self::Shared(_) => operand.evaluated_classification(classification),
        })
    }

    /// Retain only the argument importer's exact logical Boolean carriers.
    /// Raw C words, widths and variable carriers retain their native spelling.
    pub(in crate::kernel) fn retain_boolean_result(self) -> Self {
        let Self::Native(ProgramValue::Bool(_)) = &self else {
            return self;
        };
        let root = self.common_operand();
        if root.ty() == &KernelType::Bool {
            Self::Shared(root)
        } else {
            self
        }
    }

    pub(in crate::kernel) fn retain_float_result(self) -> Self {
        match self {
            Self::Native(value) if FloatOperandView::from_value(&value).is_some() => {
                Self::retain_native(value)
            }
            value => value,
        }
    }

    pub(in crate::kernel) fn retain_algebraic_result(self) -> Self {
        match self {
            Self::Native(ProgramValue::Parameter(value)) => {
                KernelTermImport::default().algebraic(&value).into()
            }
            value => value,
        }
    }

    #[cfg_attr(feature = "omt-census", track_caller)]
    pub fn into_native(self) -> ProgramValue {
        self.try_into_native().expect("machine expression result")
    }

    /// [`Self::into_native`], with the export's refusal for a shared term
    /// whose written word has no native carrier.
    #[cfg_attr(feature = "omt-census", track_caller)]
    pub(crate) fn try_into_native(self) -> Result<ProgramValue, &'static str> {
        match self {
            Self::Native(value) => Ok(value),
            Self::Shared(term) => {
                // The algebraic, boolean, pointer and 32-bit branches hand
                // back a retained value or wrap the root; their first builds
                // count under their own kinds. The call and export branches
                // below count as `into_native`, except a float root, whose
                // export only wraps the root.
                if let Some(value) = term.algebraic_native_term() {
                    return Ok(ProgramValue::Parameter(Box::new(value.clone())));
                }
                if let Some(value) = term.boolean_value() {
                    return Ok(value);
                }
                if let Some(value) = term.old_pointer_value() {
                    return Ok(value.clone());
                }
                if let Some(value) = ProgramValue::from_word32_root(&term) {
                    return Ok(value);
                }
                // An 8-, 16- or 64-bit literal, variable or thread-handle root
                // is its own native carrier: the export would wrap it in a
                // retained leaf and unwrap the same root, or (at 64 bits)
                // reach the same `from_exact_root`.
                if matches!(
                    term.node(),
                    KernelTermNode::MachineLiteral(_)
                        | KernelTermNode::ThreadHandle(_)
                        | KernelTermNode::Variable(_)
                ) && let Some(value) =
                    ProgramValue::from_narrow_root(&term).or_else(|| match term.ty() {
                        KernelType::Program(ProgramType::Int64) => {
                            crate::kernel::RetainedInt64::from_exact_root(&term)
                                .map(ProgramValue::Int64)
                        }
                        KernelType::Program(ProgramType::UInt64) => {
                            crate::kernel::RetainedUInt64::from_exact_root(&term)
                                .map(ProgramValue::UInt64)
                        }
                        _ => None,
                    })
                {
                    return Ok(value);
                }
                let _conversion = crate::omt_census::enter_if(
                    FloatOperandView::from_shared(&term).is_none(),
                    "into_native",
                );
                if term.ty() != &KernelType::Program(ProgramType::UInt64)
                    && matches!(term.node(), KernelTermNode::Call { .. })
                {
                    let KernelType::Program(ty) = term.ty() else {
                        unreachable!()
                    };
                    let format = MachineIntegerType::from_program_type(*ty)
                        .expect("machine call result type");
                    // The native result carrier needs only this call root.
                    // Keep numeric argument DAGs shared across the handoff;
                    // explicit KernelTermExport remains the structural export.
                    return Ok(format
                        .value_from_term(
                            term.machine_conversion_leaf()
                                .expect("machine call root")
                                .clone(),
                        )
                        .expect("call result carrier outside retained UInt64"));
                }
                let PureFunctionArgument::Value(value) =
                    KernelTermExport::default().argument(&term)?
                else {
                    unreachable!()
                };
                Ok(value)
            }
        }
    }
    pub fn native(&self) -> std::borrow::Cow<'_, ProgramValue> {
        match self {
            Self::Native(value) => std::borrow::Cow::Borrowed(value),
            Self::Shared(_) => std::borrow::Cow::Owned(self.clone().into_native()),
        }
    }
    pub fn program_type(&self) -> ProgramType {
        match self {
            Self::Native(value) => value.program_type(),
            Self::Shared(term) => match term.ty() {
                KernelType::Program(ty) => *ty,
                KernelType::Bool => ProgramType::Bool,
                KernelType::Algebraic(ty) => ProgramType::Parameter(TypeParameterName::of(ty)),
                _ => unreachable!(),
            },
        }
    }
    /// Transfer a scalar into a consumer that can keep its selected producer.
    pub(in crate::kernel) fn into_written_integer(self) -> Result<StoredMachineTerm, Self> {
        match self {
            Self::Native(value) => value.into_written_integer().map_err(Self::Native),
            value @ Self::Shared(_) if value.is_pointer_integer() => Err(value),
            Self::Shared(root) => {
                let KernelType::Program(program_type) = root.ty() else {
                    return Err(Self::Shared(root));
                };
                if MachineIntegerType::from_program_type(*program_type).is_none() {
                    return Err(Self::Shared(root));
                }
                Ok(StoredMachineTerm::from_root(root).expect("integer producer"))
            }
        }
    }

    pub(in crate::kernel) fn machine(
        &self,
    ) -> Option<(MachineIntegerType, MachineOperandView<'_>)> {
        match self {
            Self::Native(value) => value.machine_operand(),
            // A complete pointer-integer is no plain operand, retained or
            // native: its readers project its numeric word explicitly.
            Self::Shared(_) if self.is_pointer_integer() => None,
            Self::Shared(term) => Some((
                MachineIntegerType::from_program_type(self.program_type())?,
                MachineOperandView::Shared(term),
            )),
        }
    }
}

impl<V> ExpressionPath<V> {
    pub(in crate::kernel) fn map_value<W>(self, map: impl FnOnce(V) -> W) -> ExpressionPath<W> {
        ExpressionPath {
            outcome: self.outcome.map_value(map),
            facts: self.facts,
            obligations: self.obligations,
        }
    }
}

impl ExpressionPath<ExecutionValue> {
    pub(in crate::kernel) fn into_native(self) -> ExpressionPath {
        self.map_value(ExecutionValue::into_native)
    }
}

impl From<ExpressionPath> for ExpressionPath<ExecutionValue> {
    fn from(path: ExpressionPath) -> Self {
        path.map_value(ExecutionValue::retain_native)
    }
}

/// A memory cell retains its producer and native structural equality/order.
/// Shared family keys cache structural fingerprints instead of exporting an
/// enclosing native value.
#[derive(Clone)]
pub struct StoredMemoryValue(std::sync::Arc<StoredMemoryData>);
#[derive(Debug)]
struct StoredMemoryData {
    word_output: std::sync::OnceLock<Box<ProgramValue>>,
    value: StoredProgramPayload,
    key: std::sync::OnceLock<ProgramStorageKey>,
    /// Whether the cell records a value the verifier observed rather than
    /// one a write left. Part of the cell's identity.
    observed: bool,
}
impl std::fmt::Debug for StoredMemoryValue {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(self.native(), f)
    }
}
impl StoredMemoryValue {
    /// The outer carrier of an exact narrow read that this cell can hold.
    pub(in crate::kernel) fn narrow_read_carrier(
        &self,
        read: &WrittenMachineRead,
    ) -> Option<MachineIntegerType> {
        let carrier = MachineIntegerType::from_program_type(self.program_type())?;
        let (point, address, kind) = read.written_read_parts();
        (carrier.format().bits() <= 32
            && kind.written_integer_format() == Some(carrier)
            && point.read_version_id().is_some()
            && read.identity().0.is_interned()
            && crate::kernel::load_term_access_width_at(point, address, kind) == self.byte_width())
        .then_some(carrier)
    }

    /// Store a checked memo result without opening the read's written output.
    pub(in crate::kernel) fn with_memoized_narrow_read(
        &self,
        read: &WrittenMachineRead,
    ) -> Option<Self> {
        let carrier = self.narrow_read_carrier(read)?;
        Some(Self(std::sync::Arc::new(StoredMemoryData {
            word_output: Default::default(),
            value: StoredProgramPayload::from_written_read(carrier, read.clone()),
            key: Default::default(),
            observed: self.is_observed(),
        })))
    }

    fn identity(&self) -> &ProgramStorageKey {
        self.0.key.get_or_init(|| self.0.value.key())
    }
    fn same_retained_value(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.0, &other.0)
            || (self.0.observed == other.0.observed
                && matches!((self.0.value.root(), other.0.value.root()), (Some(a), Some(b)) if a == b))
    }
    pub(in crate::kernel) fn keeps_written_machine_producer(&self) -> bool {
        match &self.0.value {
            StoredProgramPayload::Machine {
                written: WrittenMachineProducer::Word(word),
                ..
            } => word.has_written_source(),
            StoredProgramPayload::Machine { written, .. } => {
                matches!(
                    written,
                    WrittenMachineProducer::Read { .. }
                        | WrittenMachineProducer::Address(..)
                        | WrittenMachineProducer::MixedCall(_)
                        | WrittenMachineProducer::IntegerConversion(..)
                )
            }
            StoredProgramPayload::Value(ExecutionValue::Shared(root)) => {
                root.retains_written_arithmetic_source()
                    || root.has_machine_reads()
                    || root.has_machine_control_terms()
                    || matches!(
                        root.node(),
                        KernelTermNode::ImportedScalar(input)
                            if KernelFloatType::from_program_type(input.carrier()).is_some()
                    )
                    || matches!(
                        root.node(),
                        KernelTermNode::Match(_)
                            | KernelTermNode::IntegerAddress { .. }
                            | KernelTermNode::IntegerToMachine { .. }
                            | KernelTermNode::ApplicationCount(_)
                            | KernelTermNode::FloatRead(_)
                            | KernelTermNode::FloatCall(_)
                            | KernelTermNode::FloatConvert { .. }
                    )
            }
            StoredProgramPayload::PointerInteger { .. } => true,
            StoredProgramPayload::Value(ExecutionValue::Native(_)) => false,
        }
    }

    /// A cell holding `value` as an observation: what reading the cell gives,
    /// recorded without a write.
    pub(crate) fn observed(value: impl Into<ExecutionValue>) -> Self {
        Self::labeled(value.into(), true)
    }
    /// Whether the cell records an observation rather than a write.
    pub(crate) fn is_observed(&self) -> bool {
        self.0.observed
    }
    /// This value with `observed` as its label.
    pub(crate) fn with_observed(self, observed: bool) -> Self {
        if self.0.observed == observed {
            return self;
        }
        Self::labeled(self.into_value(), observed)
    }
    /// The cell owns the defining load and the selected read spelling.
    pub(in crate::kernel) fn written_machine_read(&self) -> Option<&WrittenMachineRead> {
        match &self.0.value {
            StoredProgramPayload::Machine {
                written: WrittenMachineProducer::Read { read, .. },
                ..
            } => Some(read),
            _ => None,
        }
    }
    #[cfg_attr(feature = "omt-census", track_caller)]
    pub fn native(&self) -> &ProgramValue {
        self.value().stored_native(&self.0.word_output)
    }
    pub(crate) fn value(&self) -> &ExecutionValue {
        self.0.value.value()
    }
    pub(crate) fn with_native_value(&self, value: ProgramValue) -> Self {
        let stored: Self = if self.value().shared().is_some() {
            self.value().retain_checked_pointer(value).into()
        } else {
            value.into()
        };
        stored.with_observed(self.is_observed())
    }
    pub(in crate::kernel) fn from_registered_signed_read(value: &ExecutionValue) -> Option<Self> {
        let root = value.shared()?;
        if root.ty() != &KernelType::Program(ProgramType::Int64) {
            return None;
        }
        let read = root.owned_integer_read()?;
        let carrier = MachineIntegerType::Int64;
        if !read.is_registered_at_format(carrier) {
            return None;
        }
        Some(Self(std::sync::Arc::new(StoredMemoryData {
            word_output: Default::default(),
            value: StoredProgramPayload::Machine {
                carrier,
                written: WrittenMachineProducer::Read {
                    read: read.into_owned(),
                    root: std::sync::OnceLock::from(Some(root.clone())),
                },
                output: Default::default(),
            },
            key: Default::default(),
            observed: false,
        })))
    }

    pub(in crate::kernel) fn registered_signed_read_root(&self) -> Option<&KernelTerm> {
        let StoredProgramPayload::Machine {
            carrier: MachineIntegerType::Int64,
            written: WrittenMachineProducer::Read { root, .. },
            ..
        } = &self.0.value
        else {
            return None;
        };
        root.get()?.as_ref()
    }

    pub(in crate::kernel) fn with_checked_machine_read(
        &self,
        producer: &StoredMachineTerm,
    ) -> Option<Self> {
        let (source, read) = producer.exact_written_read()?;
        let carrier = MachineIntegerType::from_program_type(self.program_type())?;
        // The memo keys a read by its load and kind. Bits64 carries either
        // signedness, so the destination cell supplies the outer carrier.
        let same_wide_word = matches!(
            source,
            MachineIntegerType::Int64 | MachineIntegerType::UInt64
        ) && matches!(
            carrier,
            MachineIntegerType::Int64 | MachineIntegerType::UInt64
        ) && LoadKind::of_type(carrier.program_type())
            == Some(read.written_read_parts().2);
        (source == carrier || same_wide_word).then(|| {
            Self(std::sync::Arc::new(StoredMemoryData {
                word_output: Default::default(),
                value: StoredProgramPayload::from_written_read(carrier, read.into_owned()),
                key: Default::default(),
                observed: self.is_observed(),
            }))
        })
    }
    pub(crate) fn into_value(self) -> ExecutionValue {
        match std::sync::Arc::try_unwrap(self.0) {
            Ok(data) => data.value.into_value(),
            Err(data) => data.value.value().clone(),
        }
    }
    pub(crate) fn into_native(self) -> ProgramValue {
        self.into_value().into_native()
    }
    pub(crate) fn program_type(&self) -> ProgramType {
        self.0.value.program_type()
    }

    /// The registered read this cell already holds, keeping its selected
    /// point and load kind. A descriptor supplies one only as an owned read
    /// ([`KernelTerm::owned_integer_read`]); complete pointer words do not.
    pub(in crate::kernel) fn exact_written_read(
        &self,
    ) -> Option<(MachineIntegerType, std::borrow::Cow<'_, WrittenMachineRead>)> {
        use std::borrow::Cow;
        let (carrier, read) = match self.0.value.written_machine_read() {
            Some((carrier, read)) => (carrier, Cow::Borrowed(read)),
            None => {
                let root = self.0.value.root()?;
                match root.node() {
                    KernelTermNode::ImportedScalar(input) => input
                        .exact_machine_read()
                        .map(|(carrier, read)| (carrier, Cow::Borrowed(read)))?,
                    KernelTermNode::WrittenMachine(_) | KernelTermNode::MemoryLoad { .. } => {
                        let KernelType::Program(ty) = root.ty() else {
                            return None;
                        };
                        (
                            MachineIntegerType::from_program_type(*ty)?,
                            root.owned_integer_read()?,
                        )
                    }
                    _ => return None,
                }
            }
        };
        let (point, _, kind) = read.written_read_parts();
        (self.program_type() == carrier.program_type()
            && read.is_registered()
            && point.read_version_id().is_some()
            && (LoadKind::of_type(carrier.program_type()) == Some(kind)
                || kind.written_integer_format() == Some(carrier)))
        .then_some((carrier, read))
    }

    /// Read the literal of a whole integer cell without exporting a symbolic
    /// producer. A pointer's integer representation is a different payload.
    pub(in crate::kernel) fn written_integer_constant(
        &self,
        expected: MachineIntegerType,
    ) -> Option<MachineIntegerConstant> {
        if self.program_type() != expected.program_type() {
            return None;
        }
        let Some(WrittenMachineLeaf::Literal(format, bits)) = self.0.value.written_leaf() else {
            // An explicit argument envelope can itself contain a literal.
            // Its written descriptor still belongs to the argument bridge.
            if self.0.value.root().is_some_and(|root| {
                root.requires_native_argument_input()
                    || matches!(root.node(), KernelTermNode::CallArgument(_))
            }) {
                return expected.constant_from_value(self.native());
            }
            return None;
        };
        if bits > format.format().mask() {
            return None;
        }
        KernelMachineLiteral::from_term_bits(format, bits).constant_at(expected)
    }

    /// Read the width implied by a producer that fixes its complete carrier.
    /// Compound terms and mismatches still go through the full width checker.
    pub(in crate::kernel) fn store_width_mismatch(&self) -> Option<String> {
        let width = match &self.0.value {
            StoredProgramPayload::Machine {
                written: WrittenMachineProducer::Read { read, .. },
                ..
            } => Some(CarrierWidth::of_load(read.written_read_parts().2)),
            StoredProgramPayload::Value(ExecutionValue::Shared(root)) => {
                match root.retained_observation_producer().node() {
                    KernelTermNode::Match(_) => return None,
                    // A slice's metadata already has a checked UInt64 type.
                    // The native scalar width checker has no rule for pointers.
                    KernelTermNode::Pointer(pointer)
                        if pointer.node().program_type.is_slice_pointer() =>
                    {
                        return None;
                    }
                    KernelTermNode::MemoryLoad { kind, .. } => Some(CarrierWidth::of_load(*kind)),
                    KernelTermNode::ApplicationCount(_) | KernelTermNode::ThreadHandle(_) => {
                        Some(CarrierWidth::Bits64)
                    }
                    KernelTermNode::MachineLiteral(literal) => {
                        Some(CarrierWidth::of_machine_type(literal.written_bits().0))
                    }
                    KernelTermNode::IntegerToMachine { destination, .. } => {
                        Some(CarrierWidth::of_machine_type(*destination))
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some(width) = width
            && MachineIntegerType::from_program_type(self.program_type())
                .is_some_and(|format| CarrierWidth::of_machine_type(format) == width)
        {
            return None;
        }
        if let StoredProgramPayload::Value(ExecutionValue::Shared(root)) = &self.0.value
            && let Some(mismatch) = crate::kernel::retained_word64_width_mismatch(root)
        {
            return mismatch.map(|mismatch| mismatch.to_string());
        }
        crate::kernel::value_mismatch(self.native())
    }

    pub(in crate::kernel) fn is_pointer_integer(&self) -> bool {
        matches!(self.0.value, StoredProgramPayload::PointerInteger { .. })
    }

    /// The complete payload may hold a pointer word through a shared slot.
    pub(in crate::kernel) fn has_pointer_integer_payload(&self) -> bool {
        match &self.0.value {
            StoredProgramPayload::PointerInteger { .. } => true,
            StoredProgramPayload::Value(value) => value.is_pointer_integer(),
            StoredProgramPayload::Machine { .. } => false,
        }
    }

    pub(in crate::kernel) fn pointer_integer(&self) -> Option<&ProgramValue> {
        match &self.0.value {
            StoredProgramPayload::PointerInteger { .. } => Some(self.native()),
            StoredProgramPayload::Value(value) if value.is_pointer_integer() => Some(self.native()),
            _ => None,
        }
    }

    pub(crate) fn byte_width(&self) -> u32 {
        self.program_type().byte_width()
    }

    /// Width of the cell's complete written representation, read from storage.
    pub(in crate::kernel) fn physical_cell_width(&self) -> u32 {
        match &self.0.value {
            StoredProgramPayload::PointerInteger { .. } => crate::kernel::C_POINTER_BYTE_WIDTH,
            StoredProgramPayload::Value(ExecutionValue::Native(value)) => value.byte_width(),
            StoredProgramPayload::Value(value) if value.is_pointer_integer() => {
                crate::kernel::C_POINTER_BYTE_WIDTH
            }
            _ => self.byte_width(),
        }
    }
}
impl From<ProgramValue> for StoredMemoryValue {
    fn from(value: ProgramValue) -> Self {
        Self::from(ExecutionValue::Native(value))
    }
}
impl From<ExecutionValue> for StoredMemoryValue {
    fn from(value: ExecutionValue) -> Self {
        Self::labeled(value, false)
    }
}
impl StoredMemoryValue {
    fn labeled(value: ExecutionValue, observed: bool) -> Self {
        let exact_read = value.shared().and_then(|root| match root.node() {
            KernelTermNode::ImportedScalar(input) => input.exact_machine_read(),
            _ => None,
        });
        let value = if let Some((carrier, read)) = exact_read {
            // The imported descriptor already owns the load and its selected
            // spelling. Admit it without asking for the native argument.
            StoredProgramPayload::from_written_read(carrier, read.clone())
        } else if value.shared().is_some_and(|root| {
            root.pointer_payload().is_none()
                && !root.is_shared_machine_operand()
                && !matches!(
                    root.ty(),
                    KernelType::Bool | KernelType::Program(ProgramType::Bool)
                )
                && !matches!(root.ty(), KernelType::Algebraic(_))
                && FloatOperandView::from_shared(root).is_none()
        }) {
            StoredProgramPayload::new(value.into_native().into())
        } else {
            StoredProgramPayload::new(value)
        };
        Self(std::sync::Arc::new(StoredMemoryData {
            word_output: Default::default(),
            value,
            key: Default::default(),
            observed,
        }))
    }
}
impl PartialEq for StoredMemoryValue {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}
impl Eq for StoredMemoryValue {}
impl std::hash::Hash for StoredMemoryValue {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        if self.0.observed {
            std::hash::Hash::hash(&true, state);
        }
        // Native scalar cells can be visited for the first time while a
        // memory view is hashed. Keep their existing one-word identity.
        if let Some((carrier, leaf)) = self.0.value.machine_leaf() {
            std::hash::Hash::hash(
                &isize::from(storage_keys::scalar_carrier_rank(carrier)),
                state,
            );
            return std::hash::Hash::hash(&storage_keys::ScalarAtom::written(leaf), state);
        }
        if let StoredProgramPayload::Machine {
            carrier,
            written: WrittenMachineProducer::Read { read, .. },
            ..
        } = &self.0.value
        {
            std::hash::Hash::hash(
                &isize::from(storage_keys::scalar_carrier_rank(carrier.program_type())),
                state,
            );
            let (load, kind) = read.identity();
            return std::hash::Hash::hash(&storage_keys::ScalarAtom::Read(load, kind), state);
        }
        if let StoredProgramPayload::Machine {
            carrier,
            written: WrittenMachineProducer::Binary(operation),
            ..
        } = &self.0.value
            && !matches!(
                carrier,
                MachineIntegerType::Int32 | MachineIntegerType::UInt32
            )
        {
            std::hash::Hash::hash(
                &isize::from(storage_keys::scalar_carrier_rank(carrier.program_type())),
                state,
            );
            return operation.hash_native(state);
        }
        // Historical memory IDs include the complete C pointer word's raw hash.
        let complete_word = match &self.0.value {
            StoredProgramPayload::PointerInteger { word, .. } => return word.hash_native(state),
            StoredProgramPayload::Value(ExecutionValue::Native(value)) => Some(value),
            StoredProgramPayload::Value(ExecutionValue::Shared(root)) => {
                match root.written_argument() {
                    Some(PureFunctionArgument::Value(value)) => Some(value),
                    _ => None,
                }
            }
            StoredProgramPayload::Machine { .. } => None,
        };
        if let Some(value @ ProgramValue::PointerInteger(_)) = complete_word {
            return std::hash::Hash::hash(value, state);
        }
        self.identity().hash_memory(state);
    }
}
impl PartialOrd for StoredMemoryValue {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for StoredMemoryValue {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        if self.same_retained_value(other) {
            return std::cmp::Ordering::Equal;
        }
        self.0.observed.cmp(&other.0.observed).then_with(|| {
            if let (Some((lt, left)), Some((rt, right))) =
                (self.0.value.machine_leaf(), other.0.value.machine_leaf())
            {
                return storage_keys::scalar_carrier_rank(lt)
                    .cmp(&storage_keys::scalar_carrier_rank(rt))
                    .then_with(|| left.cmp(&right));
            }
            if let (
                StoredProgramPayload::Value(ExecutionValue::Native(left)),
                StoredProgramPayload::Value(ExecutionValue::Native(right)),
            ) = (&self.0.value, &other.0.value)
            {
                return left.cmp(right);
            }
            self.identity().cmp(other.identity())
        })
    }
}
impl PartialEq<ProgramValue> for StoredMemoryValue {
    fn eq(&self, other: &ProgramValue) -> bool {
        match &self.0.value {
            StoredProgramPayload::Value(ExecutionValue::Native(value)) => value == other,
            _ => &ProgramStorageKey::native(other) == self.identity(),
        }
    }
}
impl PartialEq<StoredMemoryValue> for ProgramValue {
    fn eq(&self, other: &StoredMemoryValue) -> bool {
        other == self
    }
}

/// A local or outcome value keeps its exact producer payload. Stored identity observes the
/// same native machine key across native and retained storage representations;
/// specification producer equality remains exact on ExecutionValue itself.
#[derive(Clone, Debug)]
pub struct StoredExecutionValue(std::sync::Arc<StoredValueData>);
#[derive(Debug)]
struct StoredValueData {
    word_output: std::sync::OnceLock<Box<ProgramValue>>,
    value: StoredProgramPayload,
    held_word_fingerprint: Option<u64>,
    identity: std::sync::OnceLock<StoredKey>,
}
#[derive(Eq, PartialEq, Hash, Ord, PartialOrd)]
enum StoredIdentity<'a> {
    Machine(&'a SharedMachineIntegerTerm),
    Native(&'a ProgramStorageKey),
}
/// Local machine identity retains numeric observation handles. Other values
/// use the exact storage identity shared with memory cells.
#[derive(Debug)]
enum StoredKey {
    Machine(SharedMachineIntegerTerm),
    Native(ProgramStorageKey),
}

impl StoredKey {
    fn for_payload(payload: &StoredProgramPayload) -> Self {
        use crate::kernel::primitives::WrittenWordSlot;

        if matches!(payload, StoredProgramPayload::PointerInteger { .. }) {
            return Self::Native(payload.key());
        }

        let StoredProgramPayload::Machine {
            carrier, written, ..
        } = payload
        else {
            return Self::for_value(payload.value());
        };
        let root = match written {
            WrittenMachineProducer::Word(slot) => match slot.as_ref() {
                WrittenWordSlot::Read(read, _) => read.producer(*carrier),
                WrittenWordSlot::Count(application, _) => Some(
                    KernelTerm::application_count(application)
                        .with_machine_observation_type(*carrier),
                ),
                _ => None,
            },
            _ => None,
        };
        if let Some(root) = root {
            return Self::Machine(
                SharedMachineIntegerTerm::observe_shared(*carrier, root)
                    .expect("stored machine operand"),
            );
        }
        match written {
            WrittenMachineProducer::Word(slot) => Self::Machine(SharedMachineIntegerTerm::intern(
                *carrier,
                slot.written().clone(),
            )),
            _ => Self::for_value(payload.value()),
        }
    }

    fn for_value(value: &ExecutionValue) -> Self {
        if let Some(root) = value.algebraic() {
            return Self::Native(ProgramStorageKey::Algebraic(
                storage_keys::algebraic_for_root(&root),
            ));
        }
        let Some((format, view)) = value.machine() else {
            return Self::Native(ProgramStorageKey::for_value(value));
        };
        Self::Machine(match view {
            MachineOperandView::Shared(root) => {
                SharedMachineIntegerTerm::observe_shared(format, root.clone())
                    .expect("retained machine storage")
            }
            MachineOperandView::Old(term) => SharedMachineIntegerTerm::intern(format, term.clone()),
        })
    }
}

impl StoredExecutionValue {
    pub fn shared(&self) -> Option<&KernelTerm> {
        self.0.value.root()
    }

    pub fn program_type(&self) -> ProgramType {
        self.0.value.program_type()
    }

    pub(in crate::kernel) fn shared_pointer(&self) -> Option<&SharedPointer> {
        match &self.0.value {
            StoredProgramPayload::Value(value) => value.shared_pointer(),
            StoredProgramPayload::Machine { .. } | StoredProgramPayload::PointerInteger { .. } => {
                None
            }
        }
    }

    pub fn pointer(&self) -> Option<&Pointer> {
        match &self.0.value {
            StoredProgramPayload::Value(value) => value.pointer(),
            StoredProgramPayload::Machine { .. } | StoredProgramPayload::PointerInteger { .. } => {
                None
            }
        }
    }

    pub(in crate::kernel) fn held_word_fingerprint(&self) -> Option<u64> {
        self.0.held_word_fingerprint
    }

    pub(in crate::kernel) fn written_machine_leaf(&self) -> Option<WrittenMachineLeaf> {
        self.0.value.written_leaf()
    }

    #[cfg_attr(feature = "omt-census", track_caller)]
    pub fn native_payload(&self) -> Option<&ProgramValue> {
        if self.0.value.root().is_some_and(|root| {
            root.requires_stored_boolean()
                || (matches!(root.node(), KernelTermNode::ImportedScalar(_))
                    && FloatOperandView::from_shared(root).is_some())
        }) {
            return Some(self.0.value.value().stored_native(&self.0.word_output));
        }
        self.0.value.value().native_payload()
    }

    pub(crate) fn same_retained_root(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.0, &other.0)
            || matches!((self.0.value.root(), other.0.value.root()), (Some(a), Some(b)) if a == b)
    }
    fn identity(&self) -> StoredIdentity<'_> {
        match self
            .0
            .identity
            .get_or_init(|| StoredKey::for_payload(&self.0.value))
        {
            StoredKey::Machine(identity) => StoredIdentity::Machine(identity),
            StoredKey::Native(key) => StoredIdentity::Native(key),
        }
    }
    /// Preserve an exact native-payload comparison at a compatibility consumer.
    /// Storage equality can identify different machine spellings of one word;
    /// an outcome refresh must retain the earlier, stricter payload contract.
    pub(crate) fn same_native_value(&self, other: &Self) -> bool {
        self.same_retained_root(other)
            || self
                .0
                .value
                .value()
                .same_written_value(other.0.value.value())
    }

    pub fn matches_native(&self, value: &ProgramValue) -> bool {
        self == &Self::from(value.clone())
    }
    pub fn into_value(self) -> ExecutionValue {
        match std::sync::Arc::try_unwrap(self.0) {
            Ok(data) => data.value.into_value(),
            Err(data) => data.value.value().clone(),
        }
    }
    pub fn into_native(self) -> ProgramValue {
        self.into_value().into_native()
    }
}
impl std::ops::Deref for StoredExecutionValue {
    type Target = ExecutionValue;
    fn deref(&self) -> &Self::Target {
        self.0.value.value()
    }
}
impl From<ExecutionValue> for StoredExecutionValue {
    fn from(value: ExecutionValue) -> Self {
        let value = if value.shared().is_some_and(|root| {
            !root.is_shared_machine_operand()
                && root.pointer_payload().is_none()
                && !matches!(
                    root.ty(),
                    KernelType::Bool | KernelType::Program(ProgramType::Bool)
                )
                && !matches!(root.ty(), KernelType::Algebraic(_))
                && FloatOperandView::from_shared(root).is_none()
        }) {
            ExecutionValue::Native(value.into_native())
        } else {
            value
        };
        let held_word_fingerprint = match &value {
            ExecutionValue::Native(value) => match value.numeric_value() {
                ProgramValue::UInt64(word) if word.written_read().is_some() => {
                    Some(crate::kernel::held_read_fingerprint())
                }
                ProgramValue::UInt64(word) => word.written_leaf().map(|leaf| {
                    use std::hash::{Hash, Hasher};
                    let mut state = std::hash::DefaultHasher::new();
                    leaf.hash(&mut state);
                    state.finish()
                }),
                ProgramValue::Int32(word) => {
                    crate::kernel::primitives::held_kernel_term_fingerprint(word.operand_root())
                }
                ProgramValue::UInt32(word) => {
                    crate::kernel::primitives::held_kernel_term_fingerprint(word.operand_root())
                }
                numeric => match numeric.written_integer_operand() {
                    Some((_, MachineOperandView::Old(word))) => {
                        Some(crate::kernel::held_term_fingerprint(word))
                    }
                    _ => None,
                },
            },
            ExecutionValue::Shared(_) => None,
        };
        Self(std::sync::Arc::new(StoredValueData {
            word_output: Default::default(),
            value: StoredProgramPayload::local(value),
            held_word_fingerprint,
            identity: Default::default(),
        }))
    }
}
impl From<ProgramValue> for StoredExecutionValue {
    fn from(value: ProgramValue) -> Self {
        ExecutionValue::from(value).into()
    }
}
impl From<StoredExecutionValue> for ExecutionValue {
    fn from(value: StoredExecutionValue) -> Self {
        value.into_value()
    }
}
impl PartialEq for StoredExecutionValue {
    fn eq(&self, other: &Self) -> bool {
        self.same_retained_root(other) || self.identity() == other.identity()
    }
}
impl Eq for StoredExecutionValue {}
impl std::hash::Hash for StoredExecutionValue {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::hash::Hash::hash(&self.identity(), state);
    }
}
impl PartialOrd for StoredExecutionValue {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for StoredExecutionValue {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        if self.same_retained_root(other) {
            std::cmp::Ordering::Equal
        } else {
            self.identity().cmp(&other.identity())
        }
    }
}

#[cfg(test)]
mod storage_contract_tests;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn machine_operand_keeps_outer_carrier_and_casts_selected_read() {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new().begin_function_entry_memory();
        let point = state.program_point();
        let cell = Address::symbolic(Variable(997_567));
        for selected in [
            point.clone().for_exact_read(),
            point.for_indexed_cell_read(),
        ] {
            let value = ExecutionValue::Native(ProgramValue::Int64(
                crate::kernel::RetainedInt64::from_test_word(OldMachineTerm::Cast {
                    spelling: MachineCastSpelling::Generic,
                    from: MachineIntegerType::Int32,
                    to: MachineIntegerType::UInt64,
                    value: Box::new(OldMachineTerm::read_named(
                        selected.clone(),
                        cell.clone(),
                        LoadKind::Int32,
                    )),
                }),
            ));
            let (outer, operand) = value.machine().unwrap();
            assert_eq!(outer, MachineIntegerType::Int64);
            let (spelling, from, to, read) = operand.cast().unwrap();
            assert_eq!(spelling, MachineCastSpelling::Generic);
            assert_eq!(from, MachineIntegerType::Int32);
            assert_eq!(to, MachineIntegerType::UInt64);
            let (at, address, kind) = read.written_read_point().unwrap();
            assert!(at.written_read_key() == selected.written_read_key());
            assert_eq!((address, kind), (cell.clone(), LoadKind::Int32));
        }
    }

    #[test]
    fn machine_operand_requires_explicit_numeric_projection_for_complete_pointer_words() {
        let _session = crate::kernel::VerificationSession::enter();
        let address = Address::symbolic(Variable(997_568));
        let provenance = Address::symbolic(Variable(997_569));
        let pointer = Pointer::new(address.clone(), ProgramType::Int32Pointer)
            .with_provenance(provenance.clone());
        let kind = PointerIntegerKind::Word {
            changed_bits: 4,
            unchecked: vec![WordTagCheck {
                operand: KernelTerm::variable(
                    KernelType::Program(ProgramType::UInt64),
                    Variable(997_570),
                ),
                mask: 3,
                kind: WordTagCheckKind::CarryFree,
            }],
        };
        let value = ExecutionValue::Native(ProgramValue::PointerInteger(PointerIntegerValue {
            numeric: Box::new(ProgramValue::uint64_literal(17)),
            pointer: Box::new(pointer),
            kind: kind.clone(),
        }));
        assert_eq!(value.program_type(), ProgramType::UInt64);
        assert!(value.machine().is_none());
        let (format, operand) = value
            .native_payload()
            .unwrap()
            .numeric_value()
            .machine_operand()
            .unwrap();
        assert_eq!(format, MachineIntegerType::UInt64);
        assert_eq!(operand.written_literal_bits(), Some((format, 17)));
        let ProgramValue::PointerInteger(record) = value.into_native() else {
            panic!("complete pointer word");
        };
        assert_eq!(record.pointer.program_type(), ProgramType::Int32Pointer);
        assert_eq!(record.pointer.address(), &address);
        assert_eq!(record.pointer.provenance(), &provenance);
        assert_eq!(record.kind, kind);
    }

    #[test]
    fn local_machine_leaf_keys_leave_written_output_cold() {
        let _session = crate::kernel::VerificationSession::enter();
        let inputs = [
            (
                MachineIntegerType::Int32,
                OldMachineTerm::var(Variable(997562)),
            ),
            (
                MachineIntegerType::UInt64,
                OldMachineTerm::uint64_constant(0x8000_0000_0000_0001),
            ),
            (
                MachineIntegerType::UInt64,
                KernelTerm::thread_handle(ThreadHandleId(997563))
                    .retained_machine_leaf()
                    .unwrap(),
            ),
        ];
        for (format, word) in inputs {
            let root = KernelTermImport::default()
                .machine_arithmetic(format, &word)
                .unwrap();
            let fingerprint = crate::kernel::held_term_fingerprint(&word);
            let input = wrap_exact_machine_value(format, word).expect("written test value");
            let mut locals = crate::kernel::LocalEnvironment::new();
            locals.set("selected_word", input.clone());
            let first = locals.get("selected_word").expect("stored machine local");
            let shared = StoredExecutionValue::from(ExecutionValue::Shared(root));
            assert_eq!(first, &shared);
            assert_eq!(first.cmp(&shared), std::cmp::Ordering::Equal);
            assert_eq!(first.program_type(), format.program_type());
            assert_eq!(first.held_word_fingerprint(), Some(fingerprint));
            match (&first.0.value, format) {
                (
                    StoredProgramPayload::Value(ExecutionValue::Native(ProgramValue::UInt64(word))),
                    MachineIntegerType::UInt64,
                ) => {
                    assert!(first.0.word_output.get().is_none());
                    assert!(!word.operand_root().has_cached_native_argument());
                }
                (
                    StoredProgramPayload::Value(ExecutionValue::Native(ProgramValue::Int32(word))),
                    MachineIntegerType::Int32,
                ) => {
                    assert!(first.0.word_output.get().is_none());
                    assert!(!word.operand_root().has_cached_native_argument());
                }
                _ => panic!("stored machine local"),
            }
            assert_eq!(first.native_payload(), Some(&input));
        }
    }

    #[test]
    fn algebraic_storage_preserves_roots_and_native_key_contracts() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = TypeParameterName::intern("StoredAlgebraicT").algebraic_type();
        let roots = [
            KernelTerm::variable(KernelType::Algebraic(ty.clone()), Variable(999764)),
            KernelTerm::algebraic_read(
                ty.clone(),
                crate::kernel::ProgramPoint::at(&intern_memory(SymbolicMemory::new())),
                Address::symbolic(Variable(999765)).shared().clone(),
            ),
        ];
        fn hash(value: &impl std::hash::Hash) -> u64 {
            use std::hash::Hasher;
            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            std::hash::Hash::hash(value, &mut hasher);
            hasher.finish()
        }
        for root in roots {
            let value = ExecutionValue::Shared(root.clone());
            let native = value.clone().into_native();
            let stored = StoredExecutionValue::from(value.clone());
            let expected = StoredExecutionValue::from(native.clone());
            assert_eq!(stored, expected);
            assert_eq!(stored.cmp(&expected), std::cmp::Ordering::Equal);
            assert_eq!(hash(&stored), hash(&expected));
            assert_eq!(stored.clone().into_value().shared(), Some(&root));
            assert_eq!(
                value.retain_coerced_argument(native.clone()).shared(),
                Some(&root)
            );
            let cell = StoredMemoryValue::from(value);
            assert_eq!(cell.native(), &native);
            assert_eq!(hash(&cell), hash(&StoredMemoryValue::from(native.clone())));
            assert_eq!(cell.into_value().shared(), Some(&root));
        }
    }
    #[test]
    fn boolean_storage_preserves_roots_and_native_keys() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = KernelTerm::variable(KernelType::Bool, Variable(999500));
        let roots = [
            KernelTerm::boolean_literal(false),
            variable.clone(),
            KernelTerm::boolean_if([
                variable.clone(),
                KernelTerm::variable(KernelType::Bool, Variable(999501)),
                KernelTerm::boolean_literal(true),
            ]),
            KernelTermImport::default()
                .boolean_call(&SharedPureApplication::intern("stored_bool".into(), vec![])),
        ];
        fn hash(value: &impl std::hash::Hash) -> u64 {
            use std::hash::Hasher;
            let mut h = std::collections::hash_map::DefaultHasher::new();
            std::hash::Hash::hash(value, &mut h);
            h.finish()
        }
        for root in roots {
            let native = ExecutionValue::Shared(root.clone()).into_native();
            let stored = StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
            let native_stored = StoredExecutionValue::from(native.clone());
            assert_eq!(stored, native_stored);
            assert_eq!(hash(&stored), hash(&native_stored));
            assert_eq!(stored.clone().into_value().shared(), Some(&root));
            assert_eq!(stored.into_value().shared(), Some(&root));
            let cell = StoredMemoryValue::from(ExecutionValue::Shared(root.clone()));
            assert_eq!(cell.native(), &native);
            assert!(std::ptr::eq(cell.native(), cell.native()));
            if matches!(root.node(), KernelTermNode::Call { .. }) {
                let ProgramValue::Bool(word) = cell.native() else {
                    unreachable!()
                };
                assert_eq!(
                    word.cast_operand().map(|(_, condition)| condition),
                    Some(&root)
                );
            }
            assert_eq!(hash(&cell), hash(&StoredMemoryValue::from(native.clone())));
            for other in [
                ProgramValue::Void,
                ProgramValue::from_written_bool(OldMachineTerm::literal_word(
                    MachineIntegerType::UInt8,
                    2,
                )),
                native.clone(),
            ] {
                assert_eq!(
                    cell.cmp(&StoredMemoryValue::from(other.clone())),
                    native.cmp(&other)
                );
                assert_eq!(
                    StoredExecutionValue::from(ExecutionValue::Shared(root.clone()))
                        .cmp(&StoredExecutionValue::from(other.clone())),
                    native_stored.cmp(&StoredExecutionValue::from(other))
                );
            }
            let address = SymbolicMemory::local_pointer("stored_bool");
            let memory = SymbolicMemory::new()
                .with_block(address.base.clone(), 1)
                .store_retained(address.clone(), cell.into_value());
            assert_eq!(
                memory.known_retained_value(&address).unwrap().shared(),
                Some(&root)
            );
            assert_eq!(memory.known_value(&address), Some(native));
        }
        let raw = ProgramValue::from_written_bool(OldMachineTerm::literal_word(
            MachineIntegerType::UInt8,
            2,
        ));
        let cell = StoredMemoryValue::from(raw.clone());
        assert_eq!(cell.native(), &raw);
        assert!(cell.value().shared().is_none());
    }

    /// Calls over the two forms of one word argument are one native value
    /// and one stored value, so refresh may keep either payload.
    #[test]
    fn calls_over_the_two_word_argument_forms_are_one_native_value() {
        let _session = crate::kernel::VerificationSession::enter();
        let argument = OldMachineTerm::var(Variable(998319));
        let call = |argument| {
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                OldMachineTerm::ClickFunctionApplication {
                    name: "payload_identity".into(),
                    arguments: vec![argument],
                    declared: crate::kernel::DeclaredResultType::int32(),
                },
            ))
        };
        let native_argument = call(PureFunctionArgument::Value(ProgramValue::UInt32(
            crate::kernel::RetainedUInt32::from_written_word(argument.clone()),
        )));
        let shared_argument = call(PureFunctionArgument::SharedMachine(
            SharedMachineIntegerTerm::intern(MachineIntegerType::UInt32, argument),
        ));
        assert_eq!(native_argument, shared_argument);
        let native = StoredExecutionValue::from(native_argument.clone());
        let retained = StoredExecutionValue::from(shared_argument.clone());
        assert_eq!(
            native, retained,
            "storage observes the same typed call argument"
        );
        assert!(
            native.same_native_value(&retained),
            "the two argument forms are one native value"
        );
        assert!(retained.same_native_value(&native));
        assert!(native.same_native_value(&native.clone()));
        let ProgramValue::UInt32(term) = &native_argument else {
            unreachable!()
        };
        let root = KernelTermImport::default().machine(
            MachineIntegerType::UInt32,
            &term.export_written_word().unwrap(),
        );
        let shared = StoredExecutionValue::from(ExecutionValue::Shared(root));
        let exported = shared.clone().into_native();
        for (stored, native) in [(native, native_argument), (retained, shared_argument)] {
            assert_eq!(shared.same_native_value(&stored), exported == native);
            assert_eq!(stored.same_native_value(&shared), native == exported);
        }
    }

    #[test]
    fn local_storage_identity_matches_native_without_changing_producer_equality() {
        let _session = crate::kernel::VerificationSession::enter();
        let term = OldMachineTerm::machine_binary(
            MachineIntegerType::UInt32,
            MachineBinaryOp::Multiply,
            OldMachineTerm::var(Variable(998320)),
            OldMachineTerm::uint32_constant(3),
        );
        let native = ExecutionValue::from(ProgramValue::UInt32(
            crate::kernel::RetainedUInt32::from_written_word(term.clone()),
        ));
        let root = KernelTermImport::default().machine(MachineIntegerType::UInt32, &term);
        let shared = ExecutionValue::from(root.clone());
        assert_ne!(native, shared, "producer equality stays exact");
        let exports = KernelTermExport::machine_export_count();
        let native = StoredExecutionValue::from(native);
        let shared = StoredExecutionValue::from(shared);
        assert_eq!(native, shared);
        assert_eq!(native.cmp(&shared), std::cmp::Ordering::Equal);
        let hash = |value: &StoredExecutionValue| {
            use std::hash::{Hash, Hasher};
            let mut hash = std::collections::hash_map::DefaultHasher::new();
            value.hash(&mut hash);
            hash.finish()
        };
        assert_eq!(hash(&native), hash(&shared));
        assert_eq!(shared.shared(), Some(&root));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn pointer_local_storage_retains_root_and_native_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Pointer::new(
            Address::symbolic(Variable(1027000)),
            ProgramType::Int32Pointer,
        );
        let root = KernelTerm::shared_pointer_call(
            KernelTerm::checked_call(
                KernelType::Program(ProgramType::Int32Pointer),
                "local_source".into(),
                vec![],
            ),
            pointer.shared().clone(),
        );
        let stored = StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
        let native = StoredExecutionValue::from(ProgramValue::Pointer(pointer.clone()));
        assert_eq!(stored, native);
        assert_eq!(stored.cmp(&native), std::cmp::Ordering::Equal);
        let hash = |value: &StoredExecutionValue| {
            use std::hash::{Hash, Hasher};
            let mut h = std::collections::hash_map::DefaultHasher::new();
            value.hash(&mut h);
            h.finish()
        };
        assert_eq!(hash(&stored), hash(&native));
        assert_eq!(stored.shared(), Some(&root));
        let mut state = ExecutionState::new();
        state.locals.set_retained_typed_with_all_qualifiers(
            "p",
            stored,
            ProgramType::Int32Pointer,
            false,
            false,
            false,
            false,
        );
        assert_eq!(state.locals.get("p").unwrap().shared(), Some(&root));
        {
            let value = ExecutionValue::Shared(root.clone())
                .with_pointer_binding(ProgramType::Int32Pointer);
            assert!(matches!(
                value.shared().unwrap().node(),
                KernelTermNode::PointerCall { .. }
            ));
            let expected = pointer.clone();
            assert!(
                value
                    .shared()
                    .unwrap()
                    .pointer_payload()
                    .unwrap()
                    .same_source_payload(expected.shared())
            );
        }
        let retagged = ExecutionValue::Shared(root).with_pointer_binding(ProgramType::VoidPointer);
        assert_eq!(retagged.program_type(), ProgramType::VoidPointer);
        assert!(matches!(
            retagged.shared().unwrap().node(),
            KernelTermNode::Pointer { .. }
        ));
    }

    #[test]
    fn pointer_memory_cells_keep_roots_and_the_previous_native_key() {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Pointer::new(
            Address::symbolic(Variable(1027500)),
            ProgramType::Int32Pointer,
        );
        let native = ProgramValue::Pointer(pointer.clone());
        let root = KernelTerm::shared_pointer_value(pointer.shared().clone());
        let retained = StoredMemoryValue::from(ExecutionValue::Shared(root.clone()));
        let native_cell = StoredMemoryValue::from(native.clone());
        assert_eq!(retained, native_cell);
        assert_eq!(retained.cmp(&native_cell), std::cmp::Ordering::Equal);
        fn hash(value: &impl std::hash::Hash) -> u64 {
            use std::hash::Hasher;
            let mut hash = std::collections::hash_map::DefaultHasher::new();
            std::hash::Hash::hash(value, &mut hash);
            hash.finish()
        }
        assert_eq!(hash(&retained), hash(&native_cell));
        assert_eq!(format!("{retained:?}"), format!("{native:?}"));
        let address = Address::symbolic(Variable(1027501));
        let mut cells = CellStore::new();
        cells.insert_retained(address.clone(), retained);
        assert_eq!(cells.get_retained(&address).unwrap().shared(), Some(&root));
        assert_eq!(cells.get(&address), Some(native.clone()));
        assert_eq!(cells.iter().next().unwrap().1, &native);
    }

    #[test]
    fn execution_outcomes_preserve_native_values_and_refusals() {
        let value = crate::kernel::test_terms::int32_literal_value(7);
        let outcome = ExpressionOutcome::Value(value.clone()).map_value(ExecutionValue::from);
        assert_eq!(
            outcome.map_value(ExecutionValue::into_native),
            ExpressionOutcome::Value(value)
        );
        let undefined =
            ExpressionOutcome::<ProgramValue>::UndefinedBehavior(UndefinedBehavior::SignedOverflow);
        assert_eq!(
            undefined
                .clone()
                .map_value(ExecutionValue::from)
                .map_value(ExecutionValue::into_native),
            undefined
        );
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../scaling_tests/kernel/execution_value.rs");
}

#[cfg(test)]
mod float_handoff_tests {
    use super::*;
    #[test]
    fn float_execution_storage_retains_roots_and_exact_native_keys() {
        let _session = crate::kernel::VerificationSession::enter();
        fn hash(value: &impl std::hash::Hash) -> u64 {
            use std::hash::Hasher;
            let mut hash = std::collections::hash_map::DefaultHasher::new();
            std::hash::Hash::hash(value, &mut hash);
            hash.finish()
        }
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let roots = [
                KernelTerm::float_call(format, "stored_float".into(), vec![]),
                KernelTermImport::default().float(
                    format,
                    &match format {
                        KernelFloatType::Float32 => OldMachineTerm::uint32_constant(0x7fc00123),
                        KernelFloatType::Float64 => {
                            OldMachineTerm::uint64_constant(0x8000000000000000)
                        }
                    },
                ),
            ];
            for root in roots {
                let source = ExecutionValue::Shared(root.clone());
                let native = source.clone().into_native();
                let exports = KernelTermExport::float_export_count();
                let stored = StoredExecutionValue::from(source.clone());
                assert_eq!(stored.shared(), Some(&root));
                assert_eq!(stored.clone().into_value().shared(), Some(&root));
                assert_eq!(
                    source.retain_coerced_argument(native.clone()).shared(),
                    Some(&root)
                );
                assert_eq!(KernelTermExport::float_export_count(), exports);
                let expected = StoredExecutionValue::from(native.clone());
                assert_eq!(stored, expected);
                assert_eq!(stored.cmp(&expected), std::cmp::Ordering::Equal);
                assert_eq!(hash(&stored), hash(&expected));
                assert_eq!(ExecutionValue::retain_native(native).shared(), Some(&root));
            }
        }
    }
}

#[cfg(test)]
mod float_cell_key_tests {
    use super::*;
    #[test]
    fn float_memory_keys_match_native_bits_and_ordering() {
        let _session = crate::kernel::VerificationSession::enter();
        fn hash(value: &impl std::hash::Hash) -> u64 {
            use std::hash::Hasher;
            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            value.hash(&mut hasher);
            hasher.finish()
        }
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let roots = [
                KernelTerm::float_call(format, "float_cell_key".into(), vec![]),
                KernelTermImport::default().float(
                    format,
                    &match format {
                        KernelFloatType::Float32 => OldMachineTerm::uint32_constant(0x7fc00123),
                        KernelFloatType::Float64 => {
                            OldMachineTerm::uint64_constant(0x8000000000000000)
                        }
                    },
                ),
            ];
            for root in roots {
                let value = ExecutionValue::Shared(root.clone());
                let native = value.clone().into_native();
                let cell = StoredMemoryValue::from(value);
                assert_eq!(cell.value().shared(), Some(&root));
                assert_eq!(cell.native(), &native);
                assert_eq!(hash(&cell), hash(&StoredMemoryValue::from(native.clone())));
                for other in [
                    ProgramValue::Void,
                    native.clone(),
                    crate::kernel::float64(OldMachineTerm::uint64_constant(0)),
                ] {
                    let expected = native.cmp(&other);
                    let other = StoredMemoryValue::from(other);
                    assert_eq!(cell.cmp(&other), expected);
                    assert_eq!(cell == other, expected == std::cmp::Ordering::Equal);
                }
                assert_eq!(cell.into_value().shared(), Some(&root));
            }
        }
    }
}

/// Immutable program-value storage. Native inputs remain explicit compatibility
/// inputs; producer roots survive every clone and handoff without exporting.
/// Equality follows native syntax, separately from execution observation keys.
#[derive(Clone, Debug)]
pub(crate) struct RetainedProgramValue(std::sync::Arc<RetainedProgramData>);

#[derive(Debug)]
struct RetainedProgramData {
    word_output: std::sync::OnceLock<Box<ProgramValue>>,
    legacy_word64_output: std::sync::OnceLock<Option<Box<OldMachineTerm>>>,
    value: StoredProgramPayload,
    key: std::sync::OnceLock<ProgramStorageKey>,
}

/// Keep each selected producer beside its exact C carrier. An explicit
/// compatibility read reconstructs the word from this value's own fields.
#[derive(Debug)]
enum StoredProgramPayload {
    Machine {
        carrier: MachineIntegerType,
        written: WrittenMachineProducer,
        output: std::sync::OnceLock<ExecutionValue>,
    },
    PointerInteger {
        word: WrittenPointerInteger,
        output: std::sync::OnceLock<ExecutionValue>,
    },
    Value(ExecutionValue),
}

#[derive(Debug)]
struct WrittenPointerInteger {
    numeric: RetainedProgramValue,
    pointer: Box<Pointer>,
    kind: PointerIntegerKind,
}

impl WrittenPointerInteger {
    fn output(&self) -> ExecutionValue {
        ProgramValue::PointerInteger(PointerIntegerValue {
            numeric: Box::new(self.numeric.old_form().clone()),
            pointer: self.pointer.clone(),
            kind: self.kind.clone(),
        })
        .into()
    }

    fn hash_native(&self, state: &mut impl std::hash::Hasher) {
        use std::hash::Hash;
        // Memory identity uses the native complete-word discriminant and fields.
        0isize.hash(state);
        self.numeric.old_form().hash(state);
        self.pointer.hash(state);
        self.kind.hash(state);
    }
}

#[derive(Debug)]
enum WrittenMachineProducer {
    Read {
        read: WrittenMachineRead,
        root: std::sync::OnceLock<Option<KernelTerm>>,
    },
    Address(Box<Address>, AddressObjectClass),
    MixedCall(SharedPureApplication),
    Binary(WrittenLeafBinary),
    Word(Box<crate::kernel::primitives::WrittenWordSlot>),
    IntegerConversion(SharedIntegerTerm, MachineIntegerType),
}

/// A retained scalar's written identity, borrowed from its payload: its
/// shared root, or its carrier and written producer, or a pointer-integer's
/// numeric part and pointer. A written leaf's key compares these instead of
/// the scalar's storage key, which does not keep the written spelling.
pub(in crate::kernel) enum RetainedScalarKey<'a> {
    Root(&'a KernelTerm),
    Machine(MachineIntegerType, WrittenProducerView<'a>),
    PointerInteger(
        &'a RetainedProgramValue,
        &'a Pointer,
        &'a PointerIntegerKind,
    ),
    Value(&'a ExecutionValue, &'a ProgramStorageKey),
}

/// The written producer of a retained machine scalar.
pub(in crate::kernel) enum WrittenProducerView<'a> {
    Read(&'a WrittenMachineRead),
    Address(&'a Address, &'a AddressObjectClass),
    MixedCall(&'a SharedPureApplication),
    Binary(&'a WrittenLeafBinary),
    Word(&'a crate::kernel::primitives::WrittenWordSlot),
    IntegerConversion(&'a SharedIntegerTerm, MachineIntegerType),
}

/// The written root a retained C number keeps beside its value: the
/// producer its own spelling names, which its value equality ignores.
fn retained_operand_root(value: &ProgramValue) -> Option<&KernelTerm> {
    Some(match value {
        ProgramValue::Int8(word) => word.operand_root(),
        ProgramValue::Int16(word) => word.operand_root(),
        ProgramValue::Int32(word) => word.operand_root(),
        ProgramValue::UInt8(word) => word.operand_root(),
        ProgramValue::UInt16(word) => word.operand_root(),
        ProgramValue::UInt32(word) => word.operand_root(),
        ProgramValue::Int64(word) => word.operand_root(),
        ProgramValue::UInt64(word) => word.operand_root(),
        ProgramValue::Int128(word) => word.operand_root(),
        ProgramValue::UInt128(word) => word.operand_root(),
        ProgramValue::Float32(word) => word.root(),
        ProgramValue::Float64(word) => word.root(),
        _ => return None,
    })
}

impl RetainedProgramValue {
    pub(in crate::kernel) fn scalar_key(&self) -> RetainedScalarKey<'_> {
        if let Some(root) = self.root() {
            return RetainedScalarKey::Root(root);
        }
        match &self.0.value {
            StoredProgramPayload::Machine {
                carrier, written, ..
            } => RetainedScalarKey::Machine(
                *carrier,
                match written {
                    WrittenMachineProducer::Read { read, .. } => WrittenProducerView::Read(read),
                    WrittenMachineProducer::Address(address, class) => {
                        WrittenProducerView::Address(address, class)
                    }
                    WrittenMachineProducer::MixedCall(call) => WrittenProducerView::MixedCall(call),
                    WrittenMachineProducer::Binary(binary) => WrittenProducerView::Binary(binary),
                    WrittenMachineProducer::Word(slot) => WrittenProducerView::Word(slot),
                    WrittenMachineProducer::IntegerConversion(value, format) => {
                        WrittenProducerView::IntegerConversion(value, *format)
                    }
                },
            ),
            StoredProgramPayload::PointerInteger { word, .. } => {
                RetainedScalarKey::PointerInteger(&word.numeric, &word.pointer, &word.kind)
            }
            StoredProgramPayload::Value(value) => match value {
                ExecutionValue::Native(native) => match retained_operand_root(native) {
                    Some(root) => RetainedScalarKey::Root(root),
                    None => RetainedScalarKey::Value(value, self.storage_key()),
                },
                _ => RetainedScalarKey::Value(value, self.storage_key()),
            },
        }
    }
}

/// An exact binary spelling whose two selected operands are machine leaves.
#[derive(Clone, Debug)]
pub(crate) struct WrittenLeafBinary {
    op: MachineBinaryOp,
    format: MachineIntegerType,
    operands: [WrittenOperandLeaf; 2],
}

/// The exact identity of a written machine leaf, independent of its carrier.
/// The discriminants match the corresponding written machine constructors.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
#[repr(isize)]
pub(crate) enum WrittenOperandLeaf {
    Literal(SharedMachineLeaf) = 0,
    Variable(super::RetainedMachineVariable) = 1,
    Shared(SharedMachineLeaf) = 18,
}

impl WrittenOperandLeaf {
    pub(in crate::kernel) fn from_word(word: &OldMachineTerm) -> Option<Self> {
        Some(match word {
            OldMachineTerm::RetainedVariable(variable) => Self::Variable(variable.clone()),
            OldMachineTerm::RetainedLiteral(leaf) => Self::Literal(leaf.clone()),
            OldMachineTerm::SharedLeaf(leaf) => Self::Shared(leaf.clone()),
            _ => return None,
        })
    }

    pub(in crate::kernel) fn leaf(&self) -> WrittenMachineLeaf {
        match self {
            Self::Variable(variable) => WrittenMachineLeaf::Variable(*variable.variable()),
            Self::Literal(leaf) | Self::Shared(leaf) => leaf.written(),
        }
    }

    pub(in crate::kernel) fn argument(
        &self,
    ) -> (Option<MachineIntegerType>, MachineOperandView<'_>) {
        match self {
            // A bare variable has a declaration, but its slot supplies no format.
            Self::Variable(variable) => (None, MachineOperandView::Shared(variable.root())),
            Self::Literal(leaf) | Self::Shared(leaf) => leaf.word_argument(),
        }
    }

    pub(in crate::kernel) fn word(&self) -> OldMachineTerm {
        match self {
            Self::Variable(variable) => OldMachineTerm::RetainedVariable(variable.clone()),
            Self::Literal(leaf) => OldMachineTerm::RetainedLiteral(leaf.clone()),
            Self::Shared(leaf) => OldMachineTerm::SharedLeaf(leaf.clone()),
        }
    }

    fn word32_constant(&self) -> Option<u32> {
        let Self::Literal(leaf) = self else {
            return None;
        };
        let WrittenMachineLeaf::Literal(
            MachineIntegerType::Int32 | MachineIntegerType::UInt32,
            bits,
        ) = leaf.written()
        else {
            return None;
        };
        Some(bits as u32)
    }
}

impl WrittenLeafBinary {
    /// The operator, format and both operand leaves: the binary's own key.
    pub(in crate::kernel) fn parts(
        &self,
    ) -> (
        MachineBinaryOp,
        MachineIntegerType,
        &[WrittenOperandLeaf; 2],
    ) {
        (self.op, self.format, &self.operands)
    }

    pub(in crate::kernel) fn from_word(word: &OldMachineTerm) -> Option<Self> {
        let OldMachineTerm::RetainedBinary {
            op,
            format,
            left,
            right,
        } = word
        else {
            return None;
        };
        Some(Self {
            op: *op,
            format: *format,
            operands: [
                WrittenOperandLeaf::from_word(&left.root().retained_machine_leaf()?)?,
                WrittenOperandLeaf::from_word(&right.root().retained_machine_leaf()?)?,
            ],
        })
    }

    /// The captured machine leaves already own the written operands.
    pub(in crate::kernel) fn operator_root(&self) -> KernelTerm {
        KernelTerm::machine_binary_shared(
            self.format,
            self.op,
            self.operands.each_ref().map(|operand| match operand {
                WrittenOperandLeaf::Variable(variable) => variable.root().clone(),
                WrittenOperandLeaf::Literal(leaf) | WrittenOperandLeaf::Shared(leaf) => {
                    leaf.root().clone()
                }
            }),
        )
    }

    pub(in crate::kernel) fn key(&self) -> storage_keys::ScalarStorageKey {
        storage_keys::ScalarStorageKey::word_binary_leaves(
            self.op,
            self.format,
            self.operands.each_ref().map(WrittenOperandLeaf::leaf),
        )
    }

    pub(in crate::kernel) fn word(&self) -> OldMachineTerm {
        let [left, right] = self.operands.each_ref().map(WrittenOperandLeaf::word);
        OldMachineTerm::written_binary(self.format, self.op, left, right)
    }

    pub(in crate::kernel) fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.op
            .cmp(&other.op)
            .then_with(|| self.format.cmp(&other.format))
            .then_with(|| {
                self.operands
                    .each_ref()
                    .map(WrittenOperandLeaf::leaf)
                    .cmp(&other.operands.each_ref().map(WrittenOperandLeaf::leaf))
            })
    }

    pub(in crate::kernel) fn word32_constant(&self) -> Option<u32> {
        if !matches!(
            self.format,
            MachineIntegerType::Int32 | MachineIntegerType::UInt32
        ) {
            return None;
        }
        let [left, right] = &self.operands;
        self.op.evaluate_word32(
            self.format,
            left.word32_constant()?,
            right.word32_constant()?,
        )
    }

    fn hash_native(&self, state: &mut impl std::hash::Hasher) {
        storage_keys::ScalarStorageKey::hash_written_binary(
            self.op,
            self.format,
            self.operands.each_ref().map(WrittenOperandLeaf::leaf),
            state,
        );
    }
}

impl WrittenMachineProducer {
    fn registered_output(
        carrier: MachineIntegerType,
        read: &WrittenMachineRead,
    ) -> Option<ProgramValue> {
        match carrier {
            MachineIntegerType::Int8 => {
                return crate::kernel::RetainedInt8::from_read(read.clone())
                    .map(ProgramValue::Int8);
            }
            MachineIntegerType::UInt8 => {
                return crate::kernel::RetainedUInt8::from_read(read.clone())
                    .map(ProgramValue::UInt8);
            }
            MachineIntegerType::Int32 | MachineIntegerType::UInt32 => {
                return ProgramValue::from_word32_read(read.clone())
                    .filter(|value| value.program_type() == carrier.program_type());
            }
            MachineIntegerType::Int64 => {
                return RetainedInt64::from_read(read.clone())
                    .ok()
                    .map(ProgramValue::Int64);
            }
            MachineIntegerType::UInt64 => {
                return RetainedUInt64::from_read(read.clone())
                    .ok()
                    .map(ProgramValue::UInt64);
            }
            MachineIntegerType::Int128 => {
                return crate::kernel::RetainedInt128::from_read(read.clone())
                    .map(ProgramValue::Int128);
            }
            MachineIntegerType::UInt128 => {
                return crate::kernel::RetainedUInt128::from_read(read.clone())
                    .map(ProgramValue::UInt128);
            }
            _ => {}
        }
        if !read.is_registered_at_format(carrier) {
            return None;
        }
        wrap_exact_machine_value(carrier, read.clone().into_word())
    }

    fn legacy_word(&self) -> OldMachineTerm {
        match self {
            Self::Binary(operation) => operation.word(),
            Self::Word(slot) => slot.word().clone(),
            Self::MixedCall(call) => call.native_call().clone(),
            Self::IntegerConversion(value, destination) => OldMachineTerm::IntegerToMachine {
                value: value.clone(),
                destination: *destination,
            },
            Self::Read { read, .. } => read.clone().into_word(),
            Self::Address(address, class) => {
                OldMachineTerm::IntegerAddress(address.clone(), class.clone())
            }
        }
    }

    fn output(&self, carrier: MachineIntegerType) -> ExecutionValue {
        let retained_wide = matches!(
            carrier,
            MachineIntegerType::Int64
                | MachineIntegerType::UInt64
                | MachineIntegerType::Int128
                | MachineIntegerType::UInt128
        );
        if (retained_wide
            || matches!(
                carrier,
                MachineIntegerType::Int32 | MachineIntegerType::UInt32
            ))
            && let Self::Read { read, .. } = self
        {
            return Self::registered_output(carrier, read).map_or_else(
                || KernelTerm::from_owned_machine_read(carrier, read.clone()).into(),
                ExecutionValue::Native,
            );
        }
        let word = self.legacy_word();
        if retained_wide {
            return wrap_exact_machine_value(carrier, word.clone()).map_or_else(
                || KernelTerm::owned_written_machine_operand(carrier, word).into(),
                ExecutionValue::Native,
            );
        }
        wrap_exact_machine_value(carrier, word)
            .expect("legacy machine carrier")
            .into()
    }

    fn key(&self) -> storage_keys::ScalarStorageKey {
        use storage_keys::{ScalarAtom, ScalarStorageKey};
        match self {
            Self::Read { read, .. } => {
                let (load, kind) = read.identity();
                ScalarStorageKey::from_atom(ScalarAtom::Read(load, kind))
            }
            Self::Address(address, _) => ScalarStorageKey::integer_address(address),
            Self::Binary(operation) => operation.key(),
            Self::Word(slot) => ScalarStorageKey::for_written_slot(slot),
            Self::MixedCall(call) => ScalarStorageKey::mixed_call(call),
            Self::IntegerConversion(value, destination) => {
                ScalarStorageKey::integer_conversion(value, *destination)
            }
        }
    }
}

impl StoredProgramPayload {
    fn local(value: ExecutionValue) -> Self {
        let ExecutionValue::Native(value) = value else {
            return Self::Value(value);
        };
        if FloatOperandView::from_value(&value).is_some() {
            return Self::new(value.into());
        }
        let value = match value {
            ProgramValue::PointerInteger(word) => return Self::pointer_integer(word),
            value => value,
        };
        match value {
            scalar @ (ProgramValue::Int32(_)
            | ProgramValue::UInt32(_)
            | ProgramValue::Int64(_)
            | ProgramValue::UInt64(_)) => Self::from_retained_word(scalar),
            ProgramValue::Int8(word) => Self::from_retained_integer(word),
            ProgramValue::UInt8(word) => Self::from_retained_integer(word),
            ProgramValue::Int16(word) => Self::from_retained_integer(word),
            ProgramValue::UInt16(word) => Self::from_retained_integer(word),
            ProgramValue::Int128(word) => Self::from_retained_integer(word),
            ProgramValue::UInt128(word) => Self::from_retained_integer(word),
            value => Self::Value(value.into()),
        }
    }

    fn pointer_integer(word: PointerIntegerValue) -> Self {
        Self::PointerInteger {
            word: WrittenPointerInteger {
                numeric: RetainedProgramValue::from_payload(Self::new((*word.numeric).into())),
                pointer: word.pointer,
                kind: word.kind,
            },
            output: Default::default(),
        }
    }

    fn new(value: ExecutionValue) -> Self {
        let ExecutionValue::Native(native) = value else {
            return Self::Value(value);
        };
        let native = match native {
            ProgramValue::PointerInteger(word) => return Self::pointer_integer(word),
            native => native,
        };
        if let Some(float) = FloatOperandView::from_value(&native) {
            return Self::Value(float.retained_operand().into());
        }
        match native {
            scalar @ (ProgramValue::Int64(_) | ProgramValue::UInt64(_)) => {
                Self::from_retained_word(scalar)
            }
            ProgramValue::Int8(word) => Self::from_retained_integer(word),
            ProgramValue::UInt8(word) => Self::from_retained_integer(word),
            ProgramValue::Int16(word) => Self::from_retained_integer(word),
            ProgramValue::UInt16(word) => Self::from_retained_integer(word),
            ProgramValue::Int32(word) => Self::from_retained_integer(word),
            ProgramValue::UInt32(word) => Self::from_retained_integer(word),
            ProgramValue::Int128(word) => Self::from_retained_integer(word),
            ProgramValue::UInt128(word) => Self::from_retained_integer(word),
            other => Self::Value(other.into()),
        }
    }

    fn from_retained_integer<const SIGNED: bool, const BITS: u8>(
        word: crate::kernel::primitives::RetainedWrittenInteger<SIGNED, BITS>,
    ) -> Self {
        match word.written_read() {
            Some(read) => Self::from_written_read(
                crate::kernel::primitives::RetainedWrittenInteger::<SIGNED, BITS>::FORMAT,
                read.into_owned(),
            ),
            None => Self::Value(ExecutionValue::Shared(word.operand_root().clone())),
        }
    }

    fn from_retained_word(value: ProgramValue) -> Self {
        let (carrier, read) = match &value {
            ProgramValue::Int32(word) => (
                MachineIntegerType::Int32,
                word.written_read().map(std::borrow::Cow::into_owned),
            ),
            ProgramValue::UInt32(word) => (
                MachineIntegerType::UInt32,
                word.written_read().map(std::borrow::Cow::into_owned),
            ),
            ProgramValue::Int64(word) => (MachineIntegerType::Int64, word.written_read().cloned()),
            ProgramValue::UInt64(word) => {
                (MachineIntegerType::UInt64, word.written_read().cloned())
            }
            _ => unreachable!("retained 32- or 64-bit integer"),
        };
        match read {
            Some(read) => Self::from_written_read(carrier, read),
            None => Self::Value(value.into()),
        }
    }

    fn from_written_read(carrier: MachineIntegerType, read: WrittenMachineRead) -> Self {
        Self::Machine {
            carrier,
            written: WrittenMachineProducer::Read {
                read,
                root: Default::default(),
            },
            output: Default::default(),
        }
    }

    fn from_machine_word(carrier: MachineIntegerType, word: OldMachineTerm) -> Self {
        if let Some(root) = KernelTerm::from_written_machine_leaf(carrier, &word) {
            return Self::Value(root.into());
        }
        let written = match word {
            OldMachineTerm::RetainedUnary(unary) => {
                return Self::Value(unary.root().with_machine_observation_type(carrier).into());
            }
            OldMachineTerm::PureFunctionApplication { ref name, .. }
                if crate::kernel::primitives::float_conversion::numeric_float_conversion_types(
                    name,
                )
                .is_none() =>
            {
                // An unsized argument stays in its written slot. Only the call
                // result has the storage carrier supplied by the program value.
                let root = KernelTermImport::default()
                    .machine_arithmetic(carrier, &word)
                    .unwrap_or_else(|| KernelTerm::owned_written_machine_operand(carrier, word));
                return Self::Value(root.into());
            }
            OldMachineTerm::If {
                condition,
                then_term,
                else_term,
            } => {
                let condition = condition.kernel_operand();
                let [yes, no] = [then_term, else_term]
                    .map(|word| KernelTerm::owned_written_machine_operand(carrier, *word));
                return Self::Value(
                    KernelTerm::machine_if_shared(carrier, [condition, yes, no]).into(),
                );
            }
            OldMachineTerm::AlgebraicMatch { scrutinee, arms } => {
                let matched = KernelMatch::from_written_machine_arms(carrier, &scrutinee, arms);
                return Self::Value(matched.into_term().into());
            }
            OldMachineTerm::RangeFold {
                start,
                end,
                initial,
                accumulator,
                item,
                body,
            } => {
                // Fold inputs are written int32 words. Preserve a bound's spelling
                // even when a registered variable also names a read.
                let fold = KernelFold::from_owned_machine_parts(
                    accumulator,
                    item,
                    [start, end, initial, body].map(|word| *word),
                );
                return Self::Value(
                    fold.into_term()
                        .with_machine_observation_type(carrier)
                        .into(),
                );
            }
            OldMachineTerm::PureApplicationCount(application) => {
                let root = KernelTerm::application_count(&application)
                    .with_machine_observation_type(carrier);
                return Self::Value(root.into());
            }
            OldMachineTerm::ClickFunctionApplication {
                name,
                arguments,
                declared,
            } => WrittenMachineProducer::MixedCall(SharedPureApplication::intern_carried(
                name, arguments, declared,
            )),
            read @ OldMachineTerm::MemoryLoad(..) => {
                return Self::from_written_read(
                    carrier,
                    WrittenMachineRead::from_word(read).expect("matched read"),
                );
            }
            OldMachineTerm::IntegerToMachine { value, destination } => {
                WrittenMachineProducer::IntegerConversion(value, destination)
            }
            OldMachineTerm::IntegerAddress(address, class) => {
                WrittenMachineProducer::Address(address, class)
            }
            word @ OldMachineTerm::RetainedBinary { .. } => {
                match WrittenLeafBinary::from_word(&word) {
                    Some(operation) => WrittenMachineProducer::Binary(operation),
                    None => WrittenMachineProducer::Word(Box::new(word.into())),
                }
            }
            word => WrittenMachineProducer::Word(Box::new(word.into())),
        };
        Self::Machine {
            carrier,
            written,
            output: Default::default(),
        }
    }

    fn value(&self) -> &ExecutionValue {
        match self {
            Self::Machine {
                carrier,
                written,
                output,
            } => output.get_or_init(|| written.output(*carrier)),
            Self::PointerInteger { word, output } => output.get_or_init(|| word.output()),
            Self::Value(value) => value,
        }
    }

    fn into_value(self) -> ExecutionValue {
        match self {
            Self::Machine {
                carrier,
                written,
                output,
            } => output
                .into_inner()
                .unwrap_or_else(|| written.output(carrier)),
            Self::PointerInteger { word, output } => {
                output.into_inner().unwrap_or_else(|| word.output())
            }
            Self::Value(value) => value,
        }
    }

    fn root(&self) -> Option<&KernelTerm> {
        match self {
            Self::Machine { .. } | Self::PointerInteger { .. } => None,
            Self::Value(value) => value.shared(),
        }
    }

    fn written_machine_read(&self) -> Option<(MachineIntegerType, &WrittenMachineRead)> {
        match self {
            StoredProgramPayload::Machine {
                carrier,
                written: WrittenMachineProducer::Read { read, .. },
                ..
            } => Some((*carrier, read)),
            StoredProgramPayload::Value(ExecutionValue::Native(ProgramValue::UInt64(word))) => {
                Some((MachineIntegerType::UInt64, word.written_read()?))
            }
            _ => None,
        }
    }

    fn written_leaf(&self) -> Option<WrittenMachineLeaf> {
        match self {
            Self::Machine {
                written: WrittenMachineProducer::Word(slot),
                ..
            } => slot.written_leaf(),
            Self::Machine { .. } | Self::PointerInteger { .. } => None,
            Self::Value(ExecutionValue::Shared(root)) => {
                MachineOperandView::Shared(root.retained_observation_producer()).written_leaf()
            }
            Self::Value(ExecutionValue::Native(ProgramValue::UInt64(word))) => word.written_leaf(),
            Self::Value(ExecutionValue::Native(_)) => None,
        }
    }

    fn program_type(&self) -> ProgramType {
        match self {
            Self::Machine { carrier, .. } => carrier.program_type(),
            Self::PointerInteger { word, .. } => word.numeric.program_type(),
            Self::Value(value) => value.program_type(),
        }
    }

    fn machine_leaf(&self) -> Option<(ProgramType, WrittenMachineLeaf)> {
        let leaf = self.written_leaf()?;
        let carrier = self.program_type();
        MachineIntegerType::from_program_type(carrier)?;
        Some((carrier, leaf))
    }

    fn key(&self) -> ProgramStorageKey {
        match self {
            Self::Machine {
                carrier, written, ..
            } => ProgramStorageKey::Scalar(carrier.program_type(), written.key()),
            Self::PointerInteger { word, .. } => ProgramStorageKey::complete_pointer_word(
                word.numeric.storage_key().clone(),
                &word.pointer,
                &word.kind,
            ),
            Self::Value(value) => ProgramStorageKey::for_value(value),
        }
    }
}

impl From<ProgramValue> for RetainedProgramValue {
    fn from(value: ProgramValue) -> Self {
        Self::from(ExecutionValue::Native(value))
    }
}
impl From<ExecutionValue> for RetainedProgramValue {
    fn from(value: ExecutionValue) -> Self {
        Self::from_payload(StoredProgramPayload::new(value))
    }
}
impl RetainedProgramValue {
    /// A boxed 64-bit integer already owns its exact typed producer. Keep that root
    /// with the argument, independently of the application's numeric key.
    pub(in crate::kernel) fn boxed_scalar(value: ProgramValue) -> Self {
        match value {
            value @ (ProgramValue::Int64(_) | ProgramValue::UInt64(_)) => {
                Self::from_payload(StoredProgramPayload::Value(value.into()))
            }
            other => Self::from(other),
        }
    }

    fn from_payload(value: StoredProgramPayload) -> Self {
        Self(std::sync::Arc::new(RetainedProgramData {
            word_output: Default::default(),
            legacy_word64_output: Default::default(),
            value,
            key: Default::default(),
        }))
    }

    pub(in crate::kernel) fn from_machine_word(
        carrier: MachineIntegerType,
        word: OldMachineTerm,
    ) -> Self {
        Self::from_payload(StoredProgramPayload::from_machine_word(carrier, word))
    }

    pub(in crate::kernel) fn registered_read_value(&self) -> Option<ProgramValue> {
        let (carrier, read) = self.written_machine_read()?;
        WrittenMachineProducer::registered_output(carrier, read)
    }

    pub(in crate::kernel) fn from_machine_read(
        carrier: MachineIntegerType,
        read: WrittenMachineRead,
    ) -> Self {
        Self::from_payload(StoredProgramPayload::from_written_read(carrier, read))
    }

    pub(in crate::kernel) fn written_arithmetic(&self) -> Option<crate::kernel::PredicateWord<'_>> {
        use crate::kernel::PredicateWord;

        match &self.0.value {
            StoredProgramPayload::Machine {
                written: WrittenMachineProducer::Word(slot),
                ..
            } => PredicateWord::from_slot(slot),
            StoredProgramPayload::Value(ExecutionValue::Shared(root)) => {
                PredicateWord::from_view(MachineOperandView::Shared(root))
            }
            _ => None,
        }
    }

    pub(in crate::kernel) fn written_leaf_binary(&self) -> Option<&WrittenLeafBinary> {
        let StoredProgramPayload::Machine {
            written: WrittenMachineProducer::Binary(operation),
            ..
        } = &self.0.value
        else {
            return None;
        };
        Some(operation)
    }

    pub(in crate::kernel) fn is_pointer_integer(&self) -> bool {
        matches!(self.0.value, StoredProgramPayload::PointerInteger { .. })
    }

    pub(crate) fn value(&self) -> &ExecutionValue {
        self.0.value.value()
    }

    /// Naming a pointer-sized integer uses its numeric word. Other values
    /// keep the producer selected by the declaration or recorded point.
    pub(crate) fn numeric_value(&self) -> Self {
        let value = match &self.0.value {
            StoredProgramPayload::Value(value) => value,
            StoredProgramPayload::PointerInteger { word, .. } => {
                return word.numeric.numeric_value();
            }
            StoredProgramPayload::Machine { .. } => return self.clone(),
        };
        let written = match value {
            ExecutionValue::Native(value) => Some(value),
            ExecutionValue::Shared(root) if root.written_machine_slot().is_some() => {
                return self.clone();
            }
            ExecutionValue::Shared(root) => match root.written_argument() {
                Some(PureFunctionArgument::Value(value)) => Some(value),
                _ => None,
            },
        };
        match written {
            Some(value @ ProgramValue::PointerInteger(_)) => value.numeric_value().clone().into(),
            _ => self.clone(),
        }
    }

    pub(crate) fn program_type(&self) -> ProgramType {
        self.0.value.program_type()
    }

    pub(crate) fn pointer_address(&self) -> Option<Address> {
        let StoredProgramPayload::Value(value) = &self.0.value else {
            return None;
        };
        match value {
            ExecutionValue::Native(ProgramValue::Pointer(pointer)) => {
                Some(pointer.address().clone())
            }
            ExecutionValue::Shared(root) => Some(
                root.pointer_payload()?
                    .node()
                    .address
                    .export()
                    .expect("retained pointer address"),
            ),
            _ => None,
        }
    }

    pub(crate) fn pointer_object_class(
        &self,
    ) -> Option<crate::kernel::effective_type::CAccessClass> {
        match &self.0.value {
            StoredProgramPayload::Value(value) => value.pointer_object_class(),
            StoredProgramPayload::Machine { .. } | StoredProgramPayload::PointerInteger { .. } => {
                None
            }
        }
    }

    pub(crate) fn root(&self) -> Option<&KernelTerm> {
        self.0.value.root()
    }

    /// Borrow a boxed integer argument whose program carrier already owns
    /// its written operand.
    pub(in crate::kernel) fn boxed_integer_operand(
        &self,
    ) -> Option<(MachineIntegerType, MachineOperandView<'_>)> {
        let StoredProgramPayload::Value(ExecutionValue::Native(value)) = &self.0.value else {
            return None;
        };
        value.written_integer_operand()
    }

    /// The already admitted UInt64 payload of a boxed scalar, read directly
    /// from its storage without opening the scalar's compatibility output.
    pub(in crate::kernel) fn retained_uint64_payload(&self) -> Option<RetainedUInt64> {
        match &self.0.value {
            StoredProgramPayload::Value(ExecutionValue::Native(ProgramValue::UInt64(word))) => {
                Some(word.clone())
            }
            StoredProgramPayload::Machine {
                carrier: MachineIntegerType::UInt64,
                written: WrittenMachineProducer::Read { read, .. },
                ..
            } => RetainedUInt64::from_read(read.clone()).ok(),
            StoredProgramPayload::Machine {
                carrier: MachineIntegerType::UInt64,
                written:
                    WrittenMachineProducer::IntegerConversion(value, MachineIntegerType::UInt64),
                ..
            } => RetainedUInt64::from_integer_conversion(value),
            _ => None,
        }
    }

    pub(in crate::kernel) fn retained_uint64_operand(&self) -> Option<KernelTerm> {
        self.retained_uint64_payload()
            .map(RetainedUInt64::into_operator_root)
    }

    pub(in crate::kernel) fn written_machine_read(
        &self,
    ) -> Option<(MachineIntegerType, &WrittenMachineRead)> {
        self.0.value.written_machine_read()
    }

    /// The thin pointer's written address and whether it is also its provenance.
    pub(crate) fn written_thin_pointer_address(&self) -> Option<(Address, bool)> {
        let StoredProgramPayload::Value(value) = &self.0.value else {
            return None;
        };
        let pointer = value.shared_pointer()?.node();
        if pointer.metadata.is_some() {
            return None;
        }
        Some((
            pointer.address.export().ok()?,
            pointer.provenance == pointer.address,
        ))
    }

    pub(in crate::kernel) fn written_operand_root(&self) -> Option<&KernelTerm> {
        match &self.0.value {
            StoredProgramPayload::Value(ExecutionValue::Native(ProgramValue::Int64(word))) => {
                return Some(word.operand_root());
            }
            StoredProgramPayload::Value(ExecutionValue::Native(ProgramValue::UInt64(word))) => {
                return Some(word.operand_root());
            }
            _ => {}
        }
        if let StoredProgramPayload::Machine {
            carrier, written, ..
        } = &self.0.value
        {
            match written {
                WrittenMachineProducer::Read { read, root } => {
                    return root.get_or_init(|| read.producer(*carrier)).as_ref();
                }
                WrittenMachineProducer::Word(slot)
                    if let WrittenWordSlot::Produced(operand) = slot.as_ref() =>
                {
                    return operand.root();
                }
                _ => {}
            }
        }
        self.root()
    }

    /// Recover a captured root or construct the exact descriptor the input names.
    /// A declared variable may name a read elsewhere and still denotes that variable here.
    pub(crate) fn producer_root(&self) -> Option<KernelTerm> {
        match &self.0.value {
            StoredProgramPayload::Value(_) => self.written_operand_root().cloned(),
            StoredProgramPayload::PointerInteger { .. } => None,
            StoredProgramPayload::Machine {
                carrier, written, ..
            } => match written {
                WrittenMachineProducer::Read { .. } => self.written_operand_root().cloned(),
                WrittenMachineProducer::Word(_) => self
                    .written_operand_root()
                    .map(|root| root.with_machine_observation_type(*carrier)),
                // A common numeric call can erase the written value envelope.
                // The selected application slots supply the exact output.
                WrittenMachineProducer::MixedCall(_) | WrittenMachineProducer::Binary(_) => None,
                WrittenMachineProducer::IntegerConversion(value, destination) => {
                    KernelTerm::integer_to_machine(*destination, value.root().clone())
                        .ok()
                        .map(|root| root.with_machine_observation_type(*carrier))
                }
                WrittenMachineProducer::Address(address, class) => Some(
                    KernelTerm::numeric_address_term(*carrier, address, class.clone()),
                ),
            },
        }
    }

    /// The root a rewrite of a rootless machine payload starts from. Only
    /// integer conversions have one yet: a mixed call's root would carry a
    /// different storage key from its payload until the two forms key their
    /// arguments alike, so its rewrite stays on the written path.
    pub(in crate::kernel) fn rewrite_root(&self) -> Option<KernelTerm> {
        match &self.0.value {
            StoredProgramPayload::Machine {
                written: WrittenMachineProducer::IntegerConversion(..),
                ..
            } => self.producer_root(),
            _ => None,
        }
    }

    pub(in crate::kernel) fn written_machine_atom(&self) -> Option<storage_keys::ScalarAtom> {
        use storage_keys::ScalarAtom;
        if let Some((_, read)) = self.written_machine_read() {
            let (load, kind) = read.identity();
            return Some(ScalarAtom::Read(load, kind));
        }
        match &self.0.value {
            StoredProgramPayload::Value(ExecutionValue::Shared(root))
                if let KernelTermNode::ApplicationCount(count) = root.node() =>
            {
                Some(ScalarAtom::ApplicationCount(count.application.identity()))
            }
            _ => self.written_machine_leaf().map(ScalarAtom::written),
        }
    }

    #[cfg(test)]
    pub(crate) fn has_pointer_integer_output(&self) -> bool {
        matches!(
            &self.0.value,
            StoredProgramPayload::PointerInteger { output, .. } if output.get().is_some()
        )
    }

    /// The native value this producer stores, borrowed without building a
    /// compatibility value.
    pub(in crate::kernel) fn stored_native_value(&self) -> Option<&ProgramValue> {
        match &self.0.value {
            StoredProgramPayload::Value(ExecutionValue::Native(value)) => Some(value),
            _ => None,
        }
    }

    /// The numeric producer and pointer of a written pointer-sized integer,
    /// borrowed from its stored parts.
    pub(in crate::kernel) fn written_pointer_integer_parts(
        &self,
    ) -> Option<(&RetainedProgramValue, &Pointer)> {
        let StoredProgramPayload::PointerInteger { word, .. } = &self.0.value else {
            return None;
        };
        Some((&word.numeric, &word.pointer))
    }

    #[cfg(test)]
    pub(crate) fn has_written_machine_output(&self) -> bool {
        self.0
            .legacy_word64_output
            .get()
            .is_some_and(Option::is_some)
            || matches!(&self.0.value, StoredProgramPayload::Machine { output, .. } if output.get().is_some())
    }

    pub(in crate::kernel) fn written_machine_leaf(&self) -> Option<WrittenMachineLeaf> {
        self.0.value.written_leaf()
    }

    pub(in crate::kernel) fn storage_key(&self) -> &ProgramStorageKey {
        self.0.key.get_or_init(|| self.0.value.key())
    }

    pub(in crate::kernel) fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match (&self.0.value, &other.0.value) {
            (
                StoredProgramPayload::Value(ExecutionValue::Native(left)),
                StoredProgramPayload::Value(ExecutionValue::Native(right)),
            ) => left.cmp(right),
            (
                StoredProgramPayload::Value(ExecutionValue::Shared(left)),
                StoredProgramPayload::Value(ExecutionValue::Shared(right)),
            ) if left == right => std::cmp::Ordering::Equal,
            _ => self.storage_key().cmp(other.storage_key()),
        }
    }

    /// Explicit compatibility output from a selected retained integer descriptor.
    /// The cache belongs to the boundary, outside the typed producer DAG.
    pub(in crate::kernel) fn legacy_retained_word(&self) -> Option<&OldMachineTerm> {
        matches!(
            self.program_type(),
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
        )
        .then_some(())?;
        self.0
            .legacy_word64_output
            .get_or_init(|| {
                let word = match &self.0.value {
                    StoredProgramPayload::Machine { written, .. } => Some(written.legacy_word()),
                    StoredProgramPayload::Value(ExecutionValue::Native(ProgramValue::Int8(
                        word,
                    ))) => word.export_written_word(),
                    StoredProgramPayload::Value(ExecutionValue::Native(ProgramValue::UInt8(
                        word,
                    ))) => word.export_written_word(),
                    StoredProgramPayload::Value(ExecutionValue::Native(ProgramValue::Int16(
                        word,
                    ))) => word.export_written_word(),
                    StoredProgramPayload::Value(ExecutionValue::Native(ProgramValue::UInt16(
                        word,
                    ))) => word.export_written_word(),
                    StoredProgramPayload::Value(ExecutionValue::Native(ProgramValue::Int32(
                        word,
                    ))) => word.export_written_word(),
                    StoredProgramPayload::Value(ExecutionValue::Native(ProgramValue::UInt32(
                        word,
                    ))) => word.export_written_word(),
                    StoredProgramPayload::Value(ExecutionValue::Native(ProgramValue::Int64(
                        word,
                    ))) => word.export_written_word(),
                    StoredProgramPayload::Value(ExecutionValue::Native(ProgramValue::UInt64(
                        word,
                    ))) => word.export_written_word(),
                    StoredProgramPayload::Value(ExecutionValue::Native(ProgramValue::Int128(
                        word,
                    ))) => word.export_written_word(),
                    StoredProgramPayload::Value(ExecutionValue::Native(ProgramValue::UInt128(
                        word,
                    ))) => word.export_written_word(),
                    StoredProgramPayload::Value(ExecutionValue::Shared(root))
                        if !self.value().is_pointer_integer() =>
                    {
                        root.written_operator()
                            .or_else(|| KernelTermExport::condition_machine_operand(root).ok())
                    }
                    _ => None,
                };
                word.map(Box::new)
            })
            .as_deref()
    }

    #[cfg_attr(feature = "omt-census", track_caller)]
    pub(crate) fn old_form(&self) -> &ProgramValue {
        self.value().stored_native(&self.0.word_output)
    }
    pub(crate) fn into_native_compat(self) -> ProgramValue {
        self.into_value().into_native()
    }
    pub(crate) fn into_value(self) -> ExecutionValue {
        match std::sync::Arc::try_unwrap(self.0) {
            Ok(data) => data.value.into_value(),
            Err(data) => data.value.value().clone(),
        }
    }
}
impl PartialEq for RetainedProgramValue {
    fn eq(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.0, &other.0) || self.cmp(other).is_eq()
    }
}
impl Eq for RetainedProgramValue {}

#[cfg(test)]
mod owned_integer_tests {
    use super::*;

    #[test]
    fn registered_uint64_owner_keeps_selection_and_refuses_missing_stale_and_wrong_kind() {
        use crate::kernel::primitives::{
            capture_load_interner, clear_load_interner, restore_load_interner,
        };
        use std::hash::{DefaultHasher, Hash, Hasher};

        for indexed_first in [false, true] {
            let _session = crate::kernel::VerificationSession::enter();
            let point = ExecutionState::new()
                .begin_function_entry_memory()
                .program_point();
            let address = Address::symbolic(Variable(1_047_041));
            let format = MachineIntegerType::UInt64;
            let kind = LoadKind::Bits64;
            let mut selections = [
                point.clone().for_exact_read(),
                point.for_indexed_cell_read(),
            ];
            if indexed_first {
                selections.swap(0, 1);
            }
            let exports = KernelTermExport::machine_export_count();
            let reads = selections.each_ref().map(|selected| {
                KernelMemoryRead::at(selected.clone(), &address).written_read(kind)
            });
            assert_eq!(reads[0].identity(), reads[1].identity());
            let words = std::array::from_fn::<_, 2, _>(|index| {
                let owner = RetainedProgramValue::from_machine_read(format, reads[index].clone());
                let Some(ProgramValue::UInt64(word)) = owner.registered_read_value() else {
                    panic!("registered UInt64 output");
                };
                let exact_read = word.written_read().unwrap();
                let (selected, cell, actual_kind) = exact_read.written_read_parts();
                assert!(selected.written_read_key() == selections[index].written_read_key());
                assert_eq!((cell, actual_kind), (&address, kind));
                assert_eq!(exact_read.identity(), reads[index].identity());
                assert!(
                    matches!(
                        word.operand_root().integer_read_form(),
                        Some(crate::kernel::IntegerReadForm::Descriptor { .. })
                    ) && !word.operand_root().has_cached_machine_leaf()
                );
                let value = ProgramValue::UInt64(word.clone());
                assert_eq!(&ProgramStorageKey::native(&value), owner.storage_key());
                assert!(!owner.has_written_machine_output());
                let local = StoredExecutionValue::from(value.clone());
                assert_eq!(
                    local.held_word_fingerprint(),
                    Some(crate::kernel::held_term_fingerprint(
                        &reads[index].clone().into_word()
                    ))
                );
                let StoredProgramPayload::Machine { output, .. } = &local.0.value else {
                    panic!("selected local read");
                };
                assert!(output.get().is_none());

                let boxed = PureFunctionArgument::Value(value);
                let plain_identity =
                    SharedMachineIntegerTerm::intern(format, reads[index].clone().into_word());
                assert_eq!(boxed.machine_identity(), Some(plain_identity));
                word
            });
            assert_eq!(words[0], words[1]);
            assert!(words[0].cmp(&words[1]).is_eq());
            let hash = |word: &RetainedUInt64| {
                let mut state = DefaultHasher::new();
                word.hash(&mut state);
                state.finish()
            };
            assert_eq!(hash(&words[0]), hash(&words[1]));

            let point = &selections[0];
            let raw = KernelMemoryRead::at(point.clone(), &address).scalar_operand(format, kind);
            assert!(
                RetainedProgramValue::from(ExecutionValue::Shared(raw.clone()))
                    .registered_read_value()
                    .is_none()
            );
            assert!(!raw.has_cached_machine_leaf());
            for kind in [LoadKind::Int32, LoadKind::SliceCount] {
                let wrong_kind = KernelMemoryRead::at(point.clone(), &address).written_read(kind);
                assert!(
                    RetainedProgramValue::from_machine_read(format, wrong_kind)
                        .registered_read_value()
                        .is_none()
                );
            }

            let owner = RetainedProgramValue::from_machine_read(format, reads[0].clone());
            let registry = capture_load_interner();
            clear_load_interner();
            assert!(owner.registered_read_value().is_none());
            assert!(RetainedUInt64::from_operator_result(words[0].operand_root().clone()).is_err());
            let new_occupant = KernelMemoryRead::at(point.clone(), &address).written_read(kind);
            assert_eq!(new_occupant.identity(), reads[0].identity());
            assert!(owner.registered_read_value().is_none());
            restore_load_interner(&registry);
            assert!(owner.registered_read_value().is_some());
            assert!(!owner.has_written_machine_output());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn owned_integer_transfer_keeps_selected_reads_and_refuses_complete_words() {
        let _session = crate::kernel::VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let cell = Address::symbolic(Variable(1_047_040));
        let format = MachineIntegerType::UInt64;
        let kind = LoadKind::of_type(format.program_type()).unwrap();
        let exports = KernelTermExport::machine_export_count();
        for selected in [
            point.clone().for_exact_read(),
            point.for_indexed_cell_read(),
        ] {
            let read = KernelMemoryRead::at(selected.clone(), &cell);
            let root = read.scalar_operand(format, kind);
            let producer = ExecutionValue::Shared(root.clone())
                .into_written_integer()
                .unwrap();
            assert_eq!(producer.format(), format);
            assert!(!producer.has_written_output());
            let ExecutionValue::Shared(rebuilt) = producer.into_value() else {
                panic!("retained execution producer");
            };
            assert_eq!(rebuilt, root);
            let (point, address, read_kind) = MachineOperandView::Shared(&rebuilt)
                .written_read_point()
                .expect("selected read");
            assert!(point.written_read_key() == selected.written_read_key());
            assert_eq!((address, read_kind), (cell.clone(), kind));
            assert!(!root.has_cached_native_argument());
        }

        let complete = ProgramValue::uint64_literal(7).complete_word(cell);
        let input = ExecutionValue::from(complete);
        let Err(returned) = input.clone().into_written_integer() else {
            panic!("complete pointer words keep their envelope");
        };
        assert_eq!(returned, input);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn owned_native_integer_transfer_preserves_the_carrier_and_word() {
        use MachineIntegerType as Format;
        let _session = crate::kernel::VerificationSession::enter();
        for format in [
            Format::Int8,
            Format::UInt8,
            Format::Int16,
            Format::UInt16,
            Format::Int32,
            Format::UInt32,
            Format::Int64,
            Format::UInt64,
        ] {
            let word = OldMachineTerm::var(Variable(1_047_042));
            let raw = wrap_exact_machine_value(format, word.clone()).expect("written test value");
            let producer = raw.into_written_integer().unwrap();
            assert_eq!(producer.format(), format);
            assert!(!producer.has_written_output());
            assert_eq!(
                producer.operand_view().variable(),
                Some(&Variable(1_047_042))
            );
        }
    }
}
