use super::*;
use crate::kernel::MachineCastSpelling;
use crate::kernel::constant_u32;
use crate::kernel::{CompareRelation, MachineIntegerType};

macro_rules! qualifier_methods {
    () => {
        pub fn is_volatile(&self) -> bool {
            self.volatile
        }

        pub fn with_volatile(mut self, volatile: bool) -> Self {
            self.volatile = volatile;
            self
        }

        pub fn pointee_is_volatile(&self) -> bool {
            self.pointee_volatile
        }

        pub fn with_pointee_volatile(mut self, pointee_volatile: bool) -> Self {
            self.pointee_volatile = pointee_volatile;
            self
        }

        pub fn is_constant(&self) -> bool {
            self.constant
        }

        pub fn with_constant(mut self, constant: bool) -> Self {
            self.constant = constant;
            self
        }

        pub fn pointee_is_constant(&self) -> bool {
            self.pointee_constant
        }

        pub fn with_pointee_constant(mut self, pointee_constant: bool) -> Self {
            self.pointee_constant = pointee_constant;
            self
        }
    };
}

impl ProgramParameter {
    pub fn new(name: impl Into<BindingName>, program_type: ProgramType) -> Self {
        let name: BindingName = name.into();
        Self {
            name: name.into(),
            program_type,
            aggregate_layout: None,
            volatile: false,
            pointee_volatile: false,
            constant: false,
            pointee_constant: false,
            pointee_class: None,
            fixed_reference_bounds: None,
        }
    }

    pub fn name(&self) -> &str {
        self.name.source_name()
    }
    pub fn binding_name(&self) -> &BindingName {
        self.name.binding()
    }

    pub fn with_fixed_reference_bounds(mut self, bytes: impl Into<LayoutSize>) -> Self {
        self.fixed_reference_bounds = Some(bytes.into());
        self
    }

    pub fn program_type(&self) -> ProgramType {
        self.program_type
    }

    pub fn aggregate_layout(&self) -> Option<&AggregateLayout> {
        self.aggregate_layout.as_ref()
    }

    qualifier_methods!();

    /// The class of the object a pointer parameter designates
    /// (`design/effective-types.md`).
    pub fn with_pointee_class(
        mut self,
        pointee_class: Option<crate::kernel::effective_type::CAccessClass>,
    ) -> Self {
        self.pointee_class = pointee_class;
        self
    }

    pub fn pointee_class(&self) -> Option<crate::kernel::effective_type::CAccessClass> {
        self.pointee_class.clone()
    }

    pub fn with_aggregate_layout(mut self, layout: AggregateLayout) -> Self {
        self.aggregate_layout = Some(layout);
        self
    }
}

impl Global {
    pub fn supports_type(program_type: ProgramType) -> bool {
        StaticLocal::supports_type(program_type)
            || matches!(program_type, ProgramType::Int64 | ProgramType::UInt64)
    }

    pub fn new(
        name: impl Into<String>,
        program_type: ProgramType,
        initial_value: ProgramValue,
    ) -> Self {
        let name = name.into();
        Self::new_with_kernel_name(name.clone(), name, program_type, initial_value)
    }

    pub fn new_with_kernel_name(
        source_name: impl Into<String>,
        kernel_name: impl Into<BindingName>,
        program_type: ProgramType,
        initial_value: ProgramValue,
    ) -> Self {
        Self::with_stored_initializer(source_name, kernel_name, program_type, initial_value.into())
    }

    pub fn with_stored_initializer(
        source_name: impl Into<String>,
        kernel_name: impl Into<BindingName>,
        program_type: ProgramType,
        initial_value: StoredProgramValue,
    ) -> Self {
        assert!(
            Self::supports_type(program_type),
            "C globals currently support scalar integer, floating-point, and pointer types"
        );
        assert_eq!(
            initial_value.program_type(),
            program_type,
            "C global initializer must match its declared type"
        );
        Self {
            source_name: source_name.into(),
            kernel_name: BindingDeclaration::from(kernel_name.into()),
            program_type,
            initial_value,
            linked_library_value: false,
            volatile: false,
            pointee_volatile: false,
            constant: false,
            pointee_constant: false,
            declared_class: None,
        }
    }

    pub fn with_linked_library_value(mut self) -> Self {
        assert!(self.is_constant() && !self.is_volatile());
        self.linked_library_value = true;
        self
    }

    /// Records the class the frontend gives the object.
    pub fn with_declared_class(
        mut self,
        class: Option<crate::kernel::effective_type::CAccessClass>,
    ) -> Self {
        // A class the kernel type already gives is not stored, so a
        // declaration lowered with and without the frontend's knowledge
        // stays one declaration.
        let derived =
            crate::kernel::effective_type::CAccessClass::of_kernel_type(self.program_type);
        self.declared_class = class.filter(|class| derived.as_ref() != Some(class));
        self
    }

    /// The class the object's block records: the frontend's, or what the
    /// kernel type gives.
    pub fn declared_class(&self) -> Option<crate::kernel::effective_type::CAccessClass> {
        self.declared_class.clone().or_else(|| {
            crate::kernel::effective_type::CAccessClass::of_kernel_type(self.program_type)
        })
    }

    pub fn name(&self) -> &str {
        &self.source_name
    }

    pub fn kernel_name(&self) -> &BindingName {
        &self.kernel_name
    }

    pub fn program_type(&self) -> ProgramType {
        self.program_type
    }

    pub fn retained_initializer(&self) -> &StoredProgramValue {
        &self.initial_value
    }

    pub fn initial_value(&self) -> &ProgramValue {
        self.retained_initializer().old_form()
    }

    qualifier_methods!();
}

fn check_array_initializer(program_type: ProgramType, values: &ArrayContents) {
    let (element, count) = program_type
        .flat_array_parts()
        .expect("valid fixed array bounds");
    assert!(
        LoadKind::of_type(element).is_some(),
        "C arrays require supported scalar or pointer elements"
    );
    assert!(count > 0, "C arrays must have positive length");
    assert_eq!(
        values.length(),
        count,
        "array initializer must cover its declared length"
    );
    assert!(
        values.values().all(|value| value.program_type() == element),
        "array initializers must match their declared element type"
    );
}

impl GlobalArray {
    pub fn new_with_kernel_name(
        source_name: impl Into<String>,
        kernel_name: impl Into<BindingName>,
        element_type: ProgramType,
        length: u32,
        initial_values: impl Into<ArrayContents>,
    ) -> Self {
        let program_type = element_type.array(length);
        let initial_values = initial_values.into();
        check_array_initializer(program_type, &initial_values);
        Self {
            source_name: source_name.into(),
            kernel_name: BindingDeclaration::from(kernel_name.into()),
            program_type,
            initial_values,
            constant: false,
            declared_class: None,
        }
    }

    /// Records the class the frontend gives the object.
    pub fn with_declared_class(
        mut self,
        class: Option<crate::kernel::effective_type::CAccessClass>,
    ) -> Self {
        // A class the kernel type already gives is not stored, so a
        // declaration lowered with and without the frontend's knowledge
        // stays one declaration.
        let derived =
            crate::kernel::effective_type::CAccessClass::of_kernel_type(self.element_type());
        self.declared_class = class.filter(|class| derived.as_ref() != Some(class));
        self
    }

    /// The class the object's block records: the frontend's, or what the
    /// kernel type gives.
    pub fn declared_class(&self) -> Option<crate::kernel::effective_type::CAccessClass> {
        self.declared_class.clone().or_else(|| {
            crate::kernel::effective_type::CAccessClass::of_kernel_type(self.element_type())
        })
    }

    pub fn name(&self) -> &str {
        &self.source_name
    }

    pub fn kernel_name(&self) -> &BindingName {
        &self.kernel_name
    }

    pub fn program_type(&self) -> ProgramType {
        self.program_type
    }

    /// The element and count of the linearized initializer.
    pub fn element_type(&self) -> ProgramType {
        self.program_type
            .array_leaf_type()
            .expect("array declaration")
    }

    pub fn length(&self) -> u32 {
        self.initial_values.length()
    }

    pub fn initial_values(&self) -> &ArrayContents {
        &self.initial_values
    }

    pub fn is_constant(&self) -> bool {
        self.constant
    }

    pub fn with_constant(mut self, constant: bool) -> Self {
        self.constant = constant;
        self
    }
}

impl GlobalAggregate {
    pub fn new(
        source_name: impl Into<String>,
        kernel_name: impl Into<BindingName>,
        layout: AggregateLayout,
        initializers: Vec<AggregateInitializer>,
    ) -> Self {
        assert!(
            layout.size_bytes() > 0,
            "C global aggregates must have positive size"
        );
        assert!(
            !layout.fields().is_empty() || !layout.unions().is_empty(),
            "C global aggregates must have at least one modeled field or union"
        );
        Self {
            source_name: source_name.into(),
            kernel_name: BindingDeclaration::from(kernel_name.into()),
            layout,
            initializers,
            constant: false,
            declared_class: None,
        }
    }

    /// Records the class the frontend gives the object.
    pub fn with_declared_class(
        mut self,
        class: Option<crate::kernel::effective_type::CAccessClass>,
    ) -> Self {
        self.declared_class = class;
        self
    }

    pub fn source_name(&self) -> &str {
        &self.source_name
    }

    pub fn kernel_name(&self) -> &BindingName {
        &self.kernel_name
    }

    pub fn layout(&self) -> &AggregateLayout {
        &self.layout
    }

    pub fn initializers(&self) -> &[AggregateInitializer] {
        &self.initializers
    }

    pub fn is_constant(&self) -> bool {
        self.constant
    }

    pub fn with_constant(mut self, constant: bool) -> Self {
        self.constant = constant;
        self
    }
}

impl GlobalAggregateArray {
    pub fn new(
        source_name: impl Into<String>,
        kernel_name: impl Into<BindingName>,
        layout: AggregateLayout,
        length: u32,
        initializers: Vec<AggregateInitializer>,
    ) -> Self {
        assert!(
            length > 0,
            "C global aggregate arrays must have positive length"
        );
        assert!(
            layout.size_bytes() > 0,
            "C global aggregate arrays must have positive element size"
        );
        assert!(
            !layout.fields().is_empty() || !layout.unions().is_empty(),
            "C global aggregate arrays must have at least one modeled field or union"
        );
        Self {
            source_name: source_name.into(),
            kernel_name: BindingDeclaration::from(kernel_name.into()),
            layout,
            length,
            initializers,
            constant: false,
            declared_class: None,
        }
    }

    /// Records the class the frontend gives the object.
    pub fn with_declared_class(
        mut self,
        class: Option<crate::kernel::effective_type::CAccessClass>,
    ) -> Self {
        self.declared_class = class;
        self
    }

    pub fn source_name(&self) -> &str {
        &self.source_name
    }

    pub fn kernel_name(&self) -> &BindingName {
        &self.kernel_name
    }

    pub fn layout(&self) -> &AggregateLayout {
        &self.layout
    }

    pub fn length(&self) -> u32 {
        self.length
    }

    pub fn initializers(&self) -> &[AggregateInitializer] {
        &self.initializers
    }

    pub fn is_constant(&self) -> bool {
        self.constant
    }

    pub fn with_constant(mut self, constant: bool) -> Self {
        self.constant = constant;
        self
    }
}

impl StaticLocal {
    fn supports_type(program_type: ProgramType) -> bool {
        matches!(
            program_type,
            ProgramType::Bool
                | ProgramType::Int8
                | ProgramType::Int16
                | ProgramType::Int32
                | ProgramType::UInt8
                | ProgramType::UInt16
                | ProgramType::UInt32
                | ProgramType::Float32
                | ProgramType::Float64
        ) || program_type.is_object_pointer()
    }

    pub fn new(
        source_name: impl Into<String>,
        kernel_name: impl Into<BindingName>,
        program_type: ProgramType,
        initial_value: ProgramValue,
    ) -> Self {
        Self::with_stored_initializer(source_name, kernel_name, program_type, initial_value.into())
    }

    pub fn with_stored_initializer(
        source_name: impl Into<String>,
        kernel_name: impl Into<BindingName>,
        program_type: ProgramType,
        initial_value: StoredProgramValue,
    ) -> Self {
        assert!(
            Self::supports_type(program_type),
            "C static locals currently support scalar integer, floating-point, and pointer types"
        );
        assert_eq!(
            initial_value.program_type(),
            program_type,
            "C static local initializer must match its declared type"
        );
        Self {
            source_name: source_name.into(),
            kernel_name: BindingDeclaration::from(kernel_name.into()),
            program_type,
            initial_value,
            volatile: false,
            pointee_volatile: false,
            constant: false,
            pointee_constant: false,
        }
    }

    pub fn source_name(&self) -> &str {
        &self.source_name
    }

    pub fn kernel_name(&self) -> &BindingName {
        &self.kernel_name
    }

    pub fn program_type(&self) -> ProgramType {
        self.program_type
    }

    pub fn retained_initializer(&self) -> &StoredProgramValue {
        &self.initial_value
    }

    pub fn initial_value(&self) -> &ProgramValue {
        self.retained_initializer().old_form()
    }

    qualifier_methods!();
}

impl StaticArray {
    pub fn new(
        source_name: impl Into<String>,
        kernel_name: impl Into<BindingName>,
        element_type: ProgramType,
        length: u32,
        initial_values: impl Into<ArrayContents>,
    ) -> Self {
        let program_type = element_type.array(length);
        let initial_values = initial_values.into();
        check_array_initializer(program_type, &initial_values);
        Self {
            source_name: source_name.into(),
            kernel_name: BindingDeclaration::from(kernel_name.into()),
            program_type,
            initial_values,
            constant: false,
        }
    }

    pub fn source_name(&self) -> &str {
        &self.source_name
    }

    pub fn kernel_name(&self) -> &BindingName {
        &self.kernel_name
    }

    pub fn program_type(&self) -> ProgramType {
        self.program_type
    }

    /// The element and count of the linearized initializer.
    pub fn element_type(&self) -> ProgramType {
        self.program_type
            .array_leaf_type()
            .expect("array declaration")
    }

    pub fn length(&self) -> u32 {
        self.initial_values.length()
    }

    pub fn initial_values(&self) -> &ArrayContents {
        &self.initial_values
    }

    pub fn is_constant(&self) -> bool {
        self.constant
    }

    pub fn with_constant(mut self, constant: bool) -> Self {
        self.constant = constant;
        self
    }
}

impl StaticAggregate {
    pub fn new(
        source_name: impl Into<String>,
        kernel_name: impl Into<BindingName>,
        layout: AggregateLayout,
        initializers: Vec<AggregateInitializer>,
    ) -> Self {
        assert!(
            layout.size_bytes() > 0,
            "C static aggregates must have positive size"
        );
        assert!(
            !layout.fields().is_empty() || !layout.unions().is_empty(),
            "C static aggregates must have at least one modeled field or union"
        );
        Self {
            source_name: source_name.into(),
            kernel_name: BindingDeclaration::from(kernel_name.into()),
            layout,
            initializers,
            constant: false,
        }
    }

    pub fn source_name(&self) -> &str {
        &self.source_name
    }

    pub fn kernel_name(&self) -> &BindingName {
        &self.kernel_name
    }

    pub fn layout(&self) -> &AggregateLayout {
        &self.layout
    }

    pub fn initializers(&self) -> &[AggregateInitializer] {
        &self.initializers
    }

    pub fn is_constant(&self) -> bool {
        self.constant
    }

    pub fn with_constant(mut self, constant: bool) -> Self {
        self.constant = constant;
        self
    }
}

impl StaticAggregateArray {
    pub fn new(
        source_name: impl Into<String>,
        kernel_name: impl Into<BindingName>,
        layout: AggregateLayout,
        length: u32,
        initializers: Vec<AggregateInitializer>,
    ) -> Self {
        assert!(
            length > 0,
            "C static aggregate arrays must have positive length"
        );
        assert!(
            layout.size_bytes() > 0,
            "C static aggregate arrays must have positive element size"
        );
        assert!(
            !layout.fields().is_empty() || !layout.unions().is_empty(),
            "C static aggregate arrays must have at least one modeled field or union"
        );
        Self {
            source_name: source_name.into(),
            kernel_name: BindingDeclaration::from(kernel_name.into()),
            layout,
            length,
            initializers,
            constant: false,
        }
    }

    pub fn source_name(&self) -> &str {
        &self.source_name
    }

    pub fn kernel_name(&self) -> &BindingName {
        &self.kernel_name
    }

    pub fn layout(&self) -> &AggregateLayout {
        &self.layout
    }

    pub fn length(&self) -> u32 {
        self.length
    }

    pub fn initializers(&self) -> &[AggregateInitializer] {
        &self.initializers
    }

    pub fn is_constant(&self) -> bool {
        self.constant
    }

    pub fn with_constant(mut self, constant: bool) -> Self {
        self.constant = constant;
        self
    }
}

impl StringLiteral {
    pub fn new(identity: StringLiteralId, bytes: Vec<u8>) -> Self {
        assert_eq!(
            bytes.last(),
            Some(&0),
            "C string literals require a NUL terminator"
        );
        Self::from_bytes(identity, bytes)
    }

    /// Exact read-only storage. The frontend supplies any terminator.
    pub fn from_bytes(identity: StringLiteralId, bytes: Vec<u8>) -> Self {
        Self {
            identity,
            bytes,
            element_type: ProgramType::UInt8,
        }
    }

    /// A literal whose elements are plain `char` of the given signedness'
    /// kernel type, `UInt8` or `Int8`.
    pub fn with_element_type(mut self, element_type: ProgramType) -> Self {
        assert!(
            matches!(element_type, ProgramType::UInt8 | ProgramType::Int8),
            "C string literal elements are character cells"
        );
        self.element_type = element_type;
        self
    }

    pub fn identity(&self) -> &StringLiteralId {
        &self.identity
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn element_type(&self) -> ProgramType {
        self.element_type
    }

    /// The cell value the literal stores for byte `byte`.
    pub(crate) fn element_value(&self, byte: u8) -> ProgramValue {
        match self.element_type {
            ProgramType::Int8 => crate::kernel::int8(byte as i8 as i32 as u32),
            _ => crate::kernel::uint8(u32::from(byte)),
        }
    }
}

impl FunctionContractInterface {
    pub(crate) fn new(return_type: ProgramType, parameters: Vec<ProgramParameter>) -> Self {
        Self {
            representation_copy: None,
            return_type,
            return_pointee_constant: false,
            return_pointee_class: None,
            object_type_requirements: Default::default(),
            return_object_type_guarantee: None,
            return_aggregate_layout: None,
            fresh_result_allocation: false,
            aggregate_return_mode: AggregateReturnMode::Copy,
            construction_parameter: None,
            exceptional_signature: ExceptionalSignature::None,
            parameters,
            proof_parameters: Default::default(),
            value_parameters: Vec::new(),
            dependent_transfers: Default::default(),
            resource_requires: Vec::new(),
            resource_ensures: Vec::new(),
            resource_transfer_rule: Default::default(),
            resource_constructors: Vec::new(),
            contract_requires: Vec::new(),
            contract_requirement_sources: ContractRequirementSources::default(),
            contract_ensures: Vec::new(),
            exceptional_ensures: Vec::new(),
            population_ensures: PopulationEnsureMarks::default(),
            contract_mutable: Vec::new(),
            contract_effect_claim_required: false,
            resource_derived_mutable_frame: false,
            resource_derived_frame_mixed: false,
            contract_claims: Vec::new(),
            opaque_contract_supported: true,
            composite_resource_definitions: Default::default(),
            composite_definitions_need_entry_cases: false,
            ordinary_abstract_families: Arc::default(),
            predicate_unfoldings: Vec::new(),
            predicate_unfolding_clauses: PredicateUnfoldingClauses::default(),
            recursion_measure: Vec::new(),
            recursion_peers: Vec::new(),
            recursion_binder: None,
            recursion_resource: None,
            diverges: false,
        }
    }

    fn refresh_object_types(&mut self) {
        self.object_type_requirements = crate::kernel::object_types::declared_requirements(self);
        self.return_object_type_guarantee =
            crate::kernel::object_types::declared_return_class(self);
    }

    pub fn object_type_requirements(&self) -> &ObjectTypeRequirements {
        &self.object_type_requirements
    }

    pub fn return_type(&self) -> ProgramType {
        self.return_type
    }

    pub fn return_pointee_is_constant(&self) -> bool {
        self.return_pointee_constant
    }

    pub fn return_pointee_class(&self) -> Option<crate::kernel::effective_type::CAccessClass> {
        self.return_pointee_class.clone()
    }

    pub fn fresh_result_allocation(&self) -> bool {
        self.fresh_result_allocation
    }

    /// The produced `allocation` clauses that name the result. Another block's
    /// clause says nothing about the block `allocates(result, n)` creates.
    fn result_allocations(&self) -> impl Iterator<Item = (&ResourceSpec, &[SpecExpression])> {
        self.resource_ensures()
            .iter()
            .filter_map(|resource| match resource.term() {
                ResourceTerm::Token {
                    name, arguments, ..
                } if name == "allocation"
                    && resource.role() == ResourceTransferRole::Produce
                    && arguments
                        .first()
                        .is_some_and(crate::kernel::object_types::direct_result) =>
                {
                    Some((resource, arguments.as_slice()))
                }
                _ => None,
            })
    }

    /// The conditions under which the result is a new allocation, when the
    /// contract states `allocates` under one, `if sizeof(T) != 0 {
    /// allocates(result, sizeof(T)); }`. Empty for an unconditional
    /// `allocates`. The result is new where all of them hold, and the
    /// function claims nothing where one is false.
    pub(crate) fn fresh_result_allocation_guards(&self) -> impl Iterator<Item = &SpecProposition> {
        self.result_allocations()
            .filter(|_| self.fresh_result_allocation)
            .filter_map(|(resource, _)| resource.guard())
    }

    /// Whether the allocation an `allocates(result, n)` contract returns may
    /// be zero bytes: its size `n` is not a positive constant or a layout
    /// size its fields make positive, and no clause of the contract says it
    /// is not zero. `sizeof(T)` may be 0, and a Rust box
    /// of a zero-sized type is a dangling pointer that other such boxes
    /// share, so such a result is a new block whose address is not known to
    /// differ from others' (`AddressBase::possibly_empty_heap`). Read from
    /// the contract's text, so it is fact-stable.
    pub(crate) fn fresh_result_allocation_possibly_empty(&self) -> bool {
        self.fresh_result_sizes_not_shown_positive()
            .next()
            .is_some()
    }

    /// The sizes `n` of `allocates(result, n)` that the contract allows to be
    /// zero.
    pub(crate) fn fresh_result_sizes_not_shown_positive(
        &self,
    ) -> impl Iterator<Item = &SpecExpression> {
        self.result_allocations()
            .filter(|_| self.fresh_result_allocation)
            .filter_map(|(resource, arguments)| Some((resource, arguments.get(1)?)))
            .filter(|(_, bytes)| Self::allocation_size_may_be_zero(bytes))
            .filter(|(resource, bytes)| !self.states_size_nonzero(resource, bytes))
            .map(|(_, bytes)| bytes)
    }

    /// Whether an unconditional clause of the contract says the size `bytes`
    /// of `allocation` is not zero. An `ensures` holds after the call, so it
    /// speaks of a size read there, `ensures n[0] == 8; allocates(result,
    /// n[0]);`. A `requires` holds at the call, so it speaks only of a size
    /// that reads no memory.
    fn states_size_nonzero(&self, allocation: &ResourceSpec, bytes: &SpecExpression) -> bool {
        let state_independent =
            crate::kernel::functions::spec_expression_is_state_independent(bytes);
        let ensures = (state_independent || allocation.state_source() == ResourceStateSource::Post)
            .then(|| self.contract_ensures());
        let requires = state_independent.then(|| self.contract_requires());
        ensures
            .into_iter()
            .chain(requires)
            .flatten()
            .any(|clause| self.clause_makes_nonzero(clause, bytes))
    }

    fn clause_makes_nonzero(&self, clause: &SpecProposition, bytes: &SpecExpression) -> bool {
        use crate::kernel::ComparisonOperator::{
            Equal, GreaterEqual, GreaterThan, LessEqual, LessThan, NotEqual,
        };
        match clause {
            SpecProposition::And(left, right) => {
                self.clause_makes_nonzero(left, bytes) || self.clause_makes_nonzero(right, bytes)
            }
            SpecProposition::Comparison {
                left,
                operator,
                right,
            } => {
                let (bound, operator) = if self.reads_size(left, bytes) {
                    (right, *operator)
                } else if self.reads_size(right, bytes) {
                    let mirrored = match operator {
                        LessThan => GreaterThan,
                        LessEqual => GreaterEqual,
                        GreaterThan => LessThan,
                        GreaterEqual => LessEqual,
                        Equal | NotEqual => *operator,
                    };
                    (left, mirrored)
                } else {
                    return false;
                };
                // Zero stays zero and a nonnegative bound keeps its value in
                // either operand's type, so C's conversions change nothing.
                match (operator, Self::nonnegative_literal(bound)) {
                    (Equal | GreaterEqual, Some(bound)) => bound > 0,
                    (GreaterThan, Some(_)) => true,
                    (NotEqual, Some(bound)) => bound == 0,
                    _ => false,
                }
            }
            _ => false,
        }
    }

    /// Whether a clause's operand is the size `bytes`. A resource writes a
    /// parameter's element `n[0]` as an index expression, and a proposition
    /// as a load of the element at its declared type.
    fn reads_size(&self, operand: &SpecExpression, bytes: &SpecExpression) -> bool {
        if operand == bytes {
            return true;
        }
        let SpecExpression::ProgramExpression(ProgramExpression::Index(base, index)) = bytes else {
            return false;
        };
        let (ProgramExpression::Variable(base), ProgramExpression::Value(index)) =
            (base.as_ref(), index.as_ref())
        else {
            return false;
        };
        let SpecExpression::MemoryLoad {
            point: SpecPoint::Current,
            pointer,
            value_type,
            ..
        } = operand
        else {
            return false;
        };
        let SpecExpression::PointerOffset {
            pointer, elements, ..
        } = pointer.as_ref()
        else {
            return false;
        };
        matches!(pointer.as_ref(),
            SpecExpression::ProgramExpression(ProgramExpression::Variable(name)) if name == base)
            && matches!(elements.as_ref(), SpecExpression::Value(element) if element == index)
            && self.parameters.iter().any(|parameter| {
                parameter.binding_name() == base
                    && parameter.program_type().pointee_type() == Some(*value_type)
            })
    }

    /// Compile the typed-cell consequence of a whole-range postcondition.
    /// This is only an index into the ordinary checked contract. It cannot
    /// be installed separately and never discharges a proof obligation.
    fn representation_transfer(&self) -> Option<RepresentationCopyEffect> {
        fn snapshot(
            term: &SpecAlgebraicExpression,
        ) -> Option<(&SpecPoint, &BindingName, &BindingName)> {
            use SpecPureFunctionArgument::{ArrayRef, Value};
            let SpecAlgebraicExpressionNode::PureFunctionApplication { call } = &term.node else {
                return None;
            };
            if call.name() != REPRESENTATION_FUNCTION_NAME
                || !matches!(call.function().result(), crate::kernel::KernelType::Algebraic(ty)
                    if *ty == AlgebraicType::representation() && ty == &term.algebraic_type)
            {
                return None;
            }
            // The surface checks both bounds at uint64, retaining the
            // argument conversion even for parameters already of that type.
            fn bound(value: &SpecExpression) -> &SpecExpression {
                match value {
                    SpecExpression::Cast(argument, ProgramType::UInt64) => argument,
                    _ => value,
                }
            }
            let [
                ArrayRef {
                    point: Some(point),
                    pointer: SpecExpression::ProgramExpression(ProgramExpression::Variable(base)),
                    element_type: ProgramType::UInt8,
                },
                Value(start),
                Value(end),
            ] = call.arguments()
            else {
                return None;
            };
            let SpecExpression::ProgramExpression(ProgramExpression::Variable(end)) = bound(end)
            else {
                return None;
            };
            (FunctionContractInterface::nonnegative_literal(bound(start)) == Some(0))
                .then_some((point, base, end))
        }

        let mut equalities = self
            .contract_ensures
            .iter()
            .filter_map(|clause| {
                crate::instrumentation::record_deterministic_work(1);
                let SpecProposition::AlgebraicComparison {
                    left,
                    equal: true,
                    right,
                } = clause
                else {
                    return None;
                };
                match (snapshot(left)?, snapshot(right)?) {
                    ((SpecPoint::Current, dst, n), (SpecPoint::FunctionEntry, src, m))
                    | ((SpecPoint::FunctionEntry, src, m), (SpecPoint::Current, dst, n))
                        if n == m && dst != src =>
                    {
                        Some((dst, src, n))
                    }
                    _ => None,
                }
            })
            .peekable();
        equalities.peek()?;

        // Resolve the parameters and resource clauses once. An unrelated
        // equality earlier in the contract must not mask a usable one.
        let mut bindings = BTreeMap::new();
        let mut names = BTreeMap::new();
        for (index, parameter) in self.parameters.iter().enumerate() {
            crate::instrumentation::record_deterministic_work(1);
            bindings.insert(parameter.binding_name(), index);
            names
                .entry(parameter.name())
                .and_modify(|slot| *slot = None)
                .or_insert(Some(index));
        }
        let parameter = |name: &BindingName, ty| {
            let index = bindings
                .get(name)
                .copied()
                .or_else(|| *names.get(name.unresolved_name()?)?)?;
            (self.parameters[index].program_type() == ty).then_some(index)
        };
        let mut views = BTreeMap::new();
        let mut destination = None;
        let mut has_raw_view = false;
        for (index, input) in self.resource_requires.iter().enumerate() {
            crate::instrumentation::record_deterministic_work(1);
            let segment = input.memory_segment()?;
            if input.role() != ResourceTransferRole::Borrow
                || input.guard().is_some()
                || segment.guard().is_some()
            {
                return None;
            }
            let range = || {
                let (ProgramExpression::Variable(base), start, ProgramExpression::Variable(end)) =
                    segment.source_expressions()
                else {
                    return None;
                };
                let zero = start
                    .machine_word(MachineIntegerType::UInt64)
                    .and_then(|w| w.uint64_constant())
                    == Some(0)
                    || start
                        .machine_word(MachineIntegerType::Int32)
                        .and_then(|w| w.word32_constant())
                        == Some(0);
                if segment.element_width() != 1 || !zero {
                    return None;
                }
                Some((
                    parameter(base, ProgramType::UInt8.ptr())?,
                    parameter(end, ProgramType::UInt64)?,
                ))
            };
            if input.is_view() {
                has_raw_view |= segment.is_uninitialized();
                if let Some(key) = range() {
                    views
                        .entry(key)
                        .and_modify(|slot| *slot = None)
                        .or_insert(Some((index, segment.is_uninitialized())));
                }
            } else if destination.is_none() && segment.is_uninitialized() {
                destination = Some((range()?, index));
            } else {
                return None;
            }
        }
        let ((dst, len), destination_input) = destination?;
        equalities.find_map(|(to, from, count)| {
            let src = parameter(from, ProgramType::UInt8.ptr())?;
            if dst == src
                || parameter(to, ProgramType::UInt8.ptr())? != dst
                || parameter(count, ProgramType::UInt64)? != len
            {
                return None;
            }
            // The equality describes the source at entry, so it holds whatever
            // clause lends those bytes. Without one view of them all, they
            // count as written only by the caller's own evidence.
            let source = match views.get(&(src, len)) {
                Some(&view) => match view? {
                    (index, true) => RepresentationCopySource::RawView(index),
                    (_, false) => RepresentationCopySource::Initialized,
                },
                None if has_raw_view => RepresentationCopySource::RawInParts,
                None => return None,
            };
            Some(RepresentationCopyEffect {
                destination_input,
                destination_argument: dst,
                source_argument: src,
                bytes_argument: len,
                source,
            })
        })
    }

    fn nonnegative_literal(expression: &SpecExpression) -> Option<u64> {
        let (SpecExpression::Value(value)
        | SpecExpression::ProgramExpression(ProgramExpression::Value(value))) = expression
        else {
            return None;
        };
        let numeric = value.retained().numeric_value();
        let (format, word) = numeric.value().written_machine()?;
        let word = word.written_input_view();
        match format {
            MachineIntegerType::Int32 => u64::try_from(word.word32_constant()? as i32).ok(),
            MachineIntegerType::UInt64 => word.uint64_constant(),
            _ => None,
        }
    }

    /// Whether the size `bytes`, read by itself, is not known to be nonzero.
    pub(crate) fn allocation_size_may_be_zero(bytes: &SpecExpression) -> bool {
        let crate::kernel::SpecExpression::ProgramExpression(ProgramExpression::Value(value)) =
            bytes
        else {
            return true;
        };
        let numeric = value.retained().numeric_value();
        match numeric.value().written_machine() {
            Some((MachineIntegerType::Int32, word)) => word
                .written_input_view()
                .word32_constant()
                .is_none_or(|bytes| bytes == 0),
            Some((MachineIntegerType::UInt64, word)) => {
                if let Some(bytes) = word.written_input_view().uint64_constant() {
                    bytes == 0
                } else {
                    !matches!(
                        crate::kernel::SymbolicLayoutName::of_operand(word),
                        Some((layout, None)) if layout.size_is_positive()
                    )
                }
            }
            _ => true,
        }
    }

    pub fn return_aggregate_layout(&self) -> Option<&AggregateLayout> {
        self.return_aggregate_layout.as_ref()
    }

    pub fn aggregate_return_mode(&self) -> AggregateReturnMode {
        self.aggregate_return_mode
    }

    /// An ordinary pointer parameter whose selected object is initialized on return.
    pub fn construction_parameter(&self) -> Option<(usize, &AggregateLayout)> {
        self.construction_parameter
            .as_ref()
            .map(|(index, layout)| (*index, layout))
    }

    pub fn parameters(&self) -> &[ProgramParameter] {
        &self.parameters
    }

    pub(crate) fn exceptional_signature(&self) -> ExceptionalSignature {
        self.exceptional_signature
    }

    pub(crate) fn proof_parameters(&self) -> &[ResourceSpec] {
        &self.proof_parameters
    }

    pub(crate) fn with_proof_parameters(mut self, parameters: Vec<ResourceSpec>) -> Self {
        self.proof_parameters = parameters.into();
        self
    }

    pub fn value_parameters(&self) -> &[ProgramParameter] {
        &self.value_parameters
    }

    /// This interface with its last `count` parameters as value parameters:
    /// a named contract lowers its `let amount: int32;` declarations after
    /// its call parameters.
    pub(crate) fn with_trailing_value_parameters(mut self, count: usize) -> Option<Self> {
        let call_count = self.parameters.len().checked_sub(count)?;
        self.value_parameters = self.parameters.split_off(call_count);
        self.refresh_object_types();
        self.representation_copy = self.representation_transfer();
        Some(self)
    }

    pub(crate) fn with_leading_value_parameters(mut self, count: usize) -> Option<Self> {
        if count > self.parameters.len() {
            return None;
        }
        let call_parameters = self.parameters.split_off(count);
        self.value_parameters = std::mem::replace(&mut self.parameters, call_parameters);
        self.refresh_object_types();
        self.representation_copy = self.representation_transfer();
        Some(self)
    }

    /// Each named clause once. An `owns` postcondition returns the same
    /// binding, so only a producing postcondition declares a new one.
    pub fn named_transfers(&self) -> impl Iterator<Item = &ResourceSpec> {
        self.resource_requires
            .iter()
            .chain(
                self.resource_ensures
                    .iter()
                    .filter(|spec| spec.role() == ResourceTransferRole::Produce),
            )
            .filter(|spec| spec.binding_identity().is_some())
    }

    pub fn dependent_transfers(&self) -> &[DependentTransfer] {
        &self.dependent_transfers
    }

    pub fn resource_requires(&self) -> &[ResourceSpec] {
        &self.resource_requires
    }

    /// Whether some memory is borrowed as `uninitialized(...)` by a contract
    /// that takes no initialization away, so its caller still counts on what
    /// it wrote there. One that also borrows a raw view may take it away.
    pub fn borrows_memory_its_caller_may_have_written(&self) -> bool {
        self.resource_transfer_rule.raw_outputs.is_empty()
            && self.resource_requires.iter().any(|resource| {
                resource.role() == ResourceTransferRole::Borrow
                    && !resource.is_view()
                    && resource
                        .term()
                        .memory_segment()
                        .is_some_and(MemorySegment::is_uninitialized)
            })
    }

    pub fn resource_ensures(&self) -> &[ResourceSpec] {
        &self.resource_ensures
    }

    pub fn resource_constructors(&self) -> &[ResourceSpec] {
        &self.resource_constructors
    }

    pub(in crate::kernel) fn contract_resource_specs(&self) -> impl Iterator<Item = &ResourceSpec> {
        self.proof_parameters()
            .iter()
            .chain(self.resource_requires())
            .chain(self.resource_ensures())
            .chain(self.resource_constructors())
    }

    pub(in crate::kernel) fn contract_propositions(
        &self,
    ) -> impl Iterator<Item = &SpecProposition> {
        self.contract_requires()
            .iter()
            .chain(self.contract_ensures())
            .chain(self.exceptional_ensures())
    }

    pub fn contract_requires(&self) -> &[SpecProposition] {
        &self.contract_requires
    }

    /// The declared expression `decreases` measure, if the function has one.
    pub fn recursion_measure(&self) -> Option<&[RankingComponent]> {
        (!self.recursion_measure.is_empty()).then_some(self.recursion_measure.as_slice())
    }

    /// The other members of this function's recursive component that its
    /// expression measure ranks calls to, sorted.
    pub fn recursion_peers(&self) -> &[String] {
        &self.recursion_peers
    }

    /// Whether the signature is marked `diverges`.
    pub fn diverges(&self) -> bool {
        self.diverges
    }

    /// The binder a call-ranked structural `decreases t` measure names.
    pub fn recursion_binder(&self) -> Option<&str> {
        self.recursion_binder.as_deref()
    }

    pub fn recursion_resource(&self) -> Option<usize> {
        self.recursion_resource
    }

    /// Whether this function's recursion is ranked by obligations at its
    /// calls: an expression measure, or a call-ranked structural binder.
    pub fn has_call_ranked_recursion(&self) -> bool {
        !self.recursion_measure.is_empty()
            || self.recursion_binder.is_some()
            || self.recursion_resource.is_some()
    }

    /// The identity of a resource requirement's named instance binder.
    pub(crate) fn resource_binder_identity(&self, binder: &str) -> Option<InstanceId> {
        self.resource_requires
            .iter()
            .find_map(|requirement| match requirement.term() {
                ResourceTerm::Instance {
                    identity,
                    binder: name,
                    ..
                } if name == binder => Some(*identity),
                _ => None,
            })
    }

    pub(crate) fn contract_requirement_sources(&self) -> &[Option<usize>] {
        self.contract_requirement_sources.as_slice()
    }

    pub fn contract_requirement_source(&self, index: usize) -> Option<Option<usize>> {
        self.contract_requirement_sources
            .as_slice()
            .get(index)
            .copied()
    }

    pub fn contract_ensures(&self) -> &[SpecProposition] {
        &self.contract_ensures
    }

    pub(crate) fn exceptional_ensures(&self) -> &[SpecProposition] {
        &self.exceptional_ensures
    }

    /// Replace the normal postconditions, marking which quote the
    /// population state.
    pub(crate) fn set_contract_ensures(&mut self, ensures: Vec<SpecProposition>) {
        self.contract_ensures = ensures;
        self.representation_copy = self.representation_transfer();
        self.refresh_population_ensure_marks();
    }

    /// Replace the exceptional postconditions, marking which quote the
    /// population state.
    pub(crate) fn set_exceptional_ensures(&mut self, ensures: Vec<SpecProposition>) {
        self.exceptional_ensures = ensures;
        self.refresh_population_ensure_marks();
    }

    /// Mark, for each postcondition, whether lowering it quotes the
    /// population state, and the registered predicate identity published
    /// beside it that does. Called whenever the postconditions or the
    /// predicate unfoldings are set, so a call only reads the marks.
    fn refresh_population_ensure_marks(&mut self) {
        // Exceptional postconditions register no unfoldings, so none has a
        // predicate identity.
        self.population_ensures = PopulationEnsureMarks {
            normal: PopulationEnsureMarks::mark(&self.contract_ensures, |index| {
                self.ensure_unfolding(index)
            }),
            exceptional: PopulationEnsureMarks::mark(&self.exceptional_ensures, |_| None),
        };
    }

    /// The normal postconditions that quote (`quotes == true`) or do not
    /// quote the population state they are lowered at. A call lowers the
    /// others first, since its population checks may read them, and these
    /// at the population state the caller continues from.
    pub(crate) fn contract_ensures_quoting_population(
        &self,
        quotes: bool,
    ) -> impl Iterator<Item = MarkedEnsure<'_>> {
        PopulationEnsureMarks::select(
            &self.contract_ensures,
            &self.population_ensures.normal,
            |index| self.ensure_unfolding(index),
            quotes,
        )
    }

    /// Every normal postcondition, with the registered predicate identity
    /// lowered from the same clause.
    pub(crate) fn contract_ensures_with_identities(
        &self,
    ) -> impl Iterator<Item = MarkedEnsure<'_>> {
        self.contract_ensures
            .iter()
            .enumerate()
            .map(|(index, ensure)| MarkedEnsure {
                ensure,
                identity: self.ensure_unfolding(index),
            })
    }

    /// The normal postconditions that do not quote the population state but
    /// whose registered predicate identity does: a call publishes that
    /// identity at the population state the caller continues from.
    pub(crate) fn contract_ensures_with_population_identity(
        &self,
    ) -> impl Iterator<Item = MarkedEnsure<'_>> {
        PopulationEnsureMarks::with_identity(
            &self.contract_ensures,
            &self.population_ensures.normal,
            |index| self.ensure_unfolding(index),
        )
    }

    /// [`Self::contract_ensures_quoting_population`] for the exceptional
    /// postconditions.
    pub(crate) fn exceptional_ensures_quoting_population(
        &self,
        quotes: bool,
    ) -> impl Iterator<Item = MarkedEnsure<'_>> {
        PopulationEnsureMarks::select(
            &self.exceptional_ensures,
            &self.population_ensures.exceptional,
            |_| None,
            quotes,
        )
    }

    /// [`Self::contract_ensures_with_population_identity`] for the
    /// exceptional postconditions.
    pub(crate) fn exceptional_ensures_with_population_identity(
        &self,
    ) -> impl Iterator<Item = MarkedEnsure<'_>> {
        PopulationEnsureMarks::with_identity(
            &self.exceptional_ensures,
            &self.population_ensures.exceptional,
            |_| None,
        )
    }

    pub fn contract_mutable(&self) -> &[MemorySegment] {
        &self.contract_mutable
    }

    pub(crate) fn contract_effect_claim_required(&self) -> bool {
        self.contract_effect_claim_required
    }

    pub(crate) fn resource_derived_mutable_frame(&self) -> bool {
        self.resource_derived_mutable_frame
    }

    pub(crate) fn resource_derived_frame_mixed(&self) -> bool {
        self.resource_derived_frame_mixed
    }

    pub fn contract_claims(&self) -> &[FunctionContractClaim] {
        &self.contract_claims
    }

    pub fn opaque_contract_supported(&self) -> bool {
        self.opaque_contract_supported && self.exceptional_signature.is_empty()
    }

    /// Whether this interface can be applied as a modular call: a direct
    /// call, an external declaration, or a named contract a call through a
    /// pointer is made under. A throwing interface is narrower than an
    /// ordinary one: it returns borrowed memory authority on either exit,
    /// with no consuming, producing, or construction transition.
    pub(crate) fn verified_direct_contract_supported(&self) -> bool {
        if self.exceptional_signature.is_empty() {
            return self.opaque_contract_supported();
        }
        self.opaque_contract_supported
            && self.proof_parameters.is_empty()
            && self.resource_requires.iter().all(|resource| {
                resource.role() == ResourceTransferRole::Borrow
                    && matches!(resource.term(), ResourceTerm::Memory(_))
            })
            && self.resource_ensures.iter().all(|resource| {
                resource.role() == ResourceTransferRole::Borrow
                    && matches!(resource.term(), ResourceTerm::Memory(_))
            })
            && self.resource_constructors.is_empty()
            && (self.contract_mutable.is_empty() || self.resource_derived_mutable_frame)
            && !self.resource_derived_frame_mixed
            && self.predicate_unfoldings.is_empty()
    }

    pub fn composite_resource_definitions(&self) -> &[CompositeResourceDefinition] {
        &self.composite_resource_definitions
    }

    pub(crate) fn composite_resource_definition(
        &self,
        name: &str,
    ) -> Option<&CompositeResourceDefinition> {
        self.composite_resource_definitions
            .binary_search_by(|definition| definition.name().cmp(name))
            .ok()
            .map(|index| &self.composite_resource_definitions[index])
    }

    /// Whether `name` is an abstract family declared without `authorized`.
    pub fn is_ordinary_abstract_family(&self, name: &str) -> bool {
        self.ordinary_abstract_families
            .binary_search_by(|family| family.as_str().cmp(name))
            .is_ok()
    }

    pub fn predicate_unfoldings(&self) -> &[PredicateUnfolding] {
        &self.predicate_unfoldings
    }

    /// The unfolding lowered from requirement `index`, if that clause named a
    /// registered predicate.
    pub fn requirement_unfolding(&self, index: usize) -> Option<&PredicateUnfolding> {
        self.predicate_unfolding_clauses
            .requirement(index)
            .map(|unfolding| &self.predicate_unfoldings[unfolding])
    }

    /// The unfolding lowered from normal postcondition `index`, if that clause
    /// named a registered predicate.
    pub fn ensure_unfolding(&self, index: usize) -> Option<&PredicateUnfolding> {
        self.predicate_unfolding_clauses
            .ensure(index)
            .map(|unfolding| &self.predicate_unfoldings[unfolding])
    }

    /// The type of a pointer to a function with this interface. Whether the
    /// function may throw is not part of it: a C pointer type cannot say, and
    /// a call through a pointer may throw exactly when the contract it is
    /// called under, or its known target's own interface, says so.
    pub(crate) fn function_pointer_type(&self) -> ProgramType {
        ProgramType::Function(ProgramType::qualified_function_pointer_signature(
            self.return_type(),
            self.return_pointee_is_constant(),
            &self
                .parameters()
                .iter()
                .map(|parameter| (parameter.program_type(), parameter.pointee_is_constant()))
                .collect::<Vec<_>>(),
        ))
        .ptr()
    }

    /// Compare exactly the semantic interface, including normalized resource
    /// role/state metadata, while ignoring its nominal contract name.
    pub(crate) fn exactly_matches(&self, other: &Self) -> bool {
        self.first_difference(other).is_none()
    }

    /// The first part of the interface, in declaration order, where `other`
    /// differs from `self`: for a list of clauses, also the first clause
    /// that differs, or the shorter list's length when one list extends the
    /// other. `None` exactly when [`Self::exactly_matches`].
    pub(crate) fn first_difference(&self, other: &Self) -> Option<InterfaceDifference> {
        use InterfacePart::*;
        fn whole(part: InterfacePart, same: bool) -> Option<InterfaceDifference> {
            (!same).then_some(InterfaceDifference { part, clause: None })
        }
        fn clauses<T: PartialEq>(
            part: InterfacePart,
            contract: &[T],
            checked: &[T],
        ) -> Option<InterfaceDifference> {
            (contract != checked).then(|| InterfaceDifference {
                part,
                clause: Some(
                    contract
                        .iter()
                        .zip(checked)
                        .position(|(contract, checked)| contract != checked)
                        .unwrap_or(contract.len().min(checked.len())),
                ),
            })
        }
        whole(
            Return,
            self.return_type == other.return_type
                && self.return_pointee_constant == other.return_pointee_constant
                && self.return_aggregate_layout == other.return_aggregate_layout
                && self.fresh_result_allocation == other.fresh_result_allocation
                && self.aggregate_return_mode == other.aggregate_return_mode
                && self.construction_parameter == other.construction_parameter,
        )
        .or_else(|| {
            whole(
                Exceptions,
                self.exceptional_signature == other.exceptional_signature,
            )
        })
        .or_else(|| clauses(Parameters, &self.parameters, &other.parameters))
        .or_else(|| {
            clauses(
                ProofParameters,
                &self.proof_parameters,
                &other.proof_parameters,
            )
        })
        .or_else(|| {
            clauses(
                ValueParameters,
                &self.value_parameters,
                &other.value_parameters,
            )
        })
        .or_else(|| {
            clauses(
                ResourceRequires,
                &self.resource_requires,
                &other.resource_requires,
            )
        })
        .or_else(|| {
            clauses(
                ResourceEnsures,
                &self.resource_ensures,
                &other.resource_ensures,
            )
        })
        .or_else(|| {
            clauses(
                ResourceConstructors,
                &self.resource_constructors,
                &other.resource_constructors,
            )
        })
        .or_else(|| clauses(Requires, &self.contract_requires, &other.contract_requires))
        .or_else(|| clauses(Ensures, &self.contract_ensures, &other.contract_ensures))
        .or_else(|| {
            clauses(
                ExceptionalEnsures,
                &self.exceptional_ensures,
                &other.exceptional_ensures,
            )
        })
        .or_else(|| {
            whole(
                MutableFrame,
                self.contract_mutable == other.contract_mutable
                    && self.contract_effect_claim_required == other.contract_effect_claim_required
                    && self.resource_derived_mutable_frame == other.resource_derived_mutable_frame
                    && self.resource_derived_frame_mixed == other.resource_derived_frame_mixed,
            )
        })
        .or_else(|| {
            whole(
                ResourceDefinitions,
                self.dependent_transfers == other.dependent_transfers
                    && self.composite_resource_definitions == other.composite_resource_definitions
                    && self.predicate_unfoldings == other.predicate_unfoldings,
            )
        })
        .or_else(|| {
            whole(
                Recursion,
                self.recursion_measure == other.recursion_measure
                    && self.recursion_peers == other.recursion_peers
                    && self.recursion_binder == other.recursion_binder,
            )
        })
        .or_else(|| whole(Divergence, self.diverges == other.diverges))
    }

    /// Compare the signature and resource vocabulary used by automatic
    /// callback formation. Proof binders and behavioral clauses are checked by
    /// their dedicated refinement judgments.
    pub(crate) fn has_compatible_signature_and_resource_vocabulary(&self, other: &Self) -> bool {
        self.has_compatible_signature_and_composite_vocabulary(other)
            && self.proof_parameters.is_empty()
    }

    pub(crate) fn has_compatible_signature_and_composite_vocabulary(&self, other: &Self) -> bool {
        self.aggregate_return_mode == AggregateReturnMode::Copy
            && self.construction_parameter.is_none()
            && self.return_type == other.return_type
            && self.return_pointee_constant == other.return_pointee_constant
            && self.return_aggregate_layout == other.return_aggregate_layout
            && self.fresh_result_allocation == other.fresh_result_allocation
            && self.aggregate_return_mode == other.aggregate_return_mode
            && self.construction_parameter == other.construction_parameter
            // A function that never throws implements a contract that may.
            && (other.exceptional_signature.is_empty()
                || self.exceptional_signature == other.exceptional_signature)
            // A function that returns implements a contract that may not.
            && (self.diverges || !other.diverges)
            && self.parameters.len() == other.parameters.len()
            && self
                .parameters
                .iter()
                .zip(&other.parameters)
                .all(|(left, right)| {
                    left.program_type == right.program_type
                        && left.aggregate_layout == right.aggregate_layout
                        && left.volatile == right.volatile
                        && left.pointee_volatile == right.pointee_volatile
                        && left.constant == right.constant
                        && left.pointee_constant == right.pointee_constant
                })
            && self.resource_constructors == other.resource_constructors
            && self.dependent_transfers == other.dependent_transfers
                    && self.composite_resource_definitions == other.composite_resource_definitions
    }

    pub(crate) fn has_same_predicate_unfoldings(&self, other: &Self) -> bool {
        self.predicate_unfoldings == other.predicate_unfoldings
    }
}

impl ProgramFunction {
    pub fn with_program_entry(mut self) -> Self {
        self.program_entry = true;
        self
    }

    pub fn with_shared_static_storage(mut self, shared: bool) -> Self {
        self.shared_static_storage = shared;
        self
    }

    pub fn is_program_entry(&self) -> bool {
        self.program_entry
    }

    pub fn new(
        return_type: ProgramType,
        name: impl Into<String>,
        parameters: Vec<ProgramParameter>,
        body: ProgramStatement,
    ) -> Self {
        Self {
            program_entry: false,
            shared_static_storage: false,
            name: name.into(),
            inline_body: false,
            source_body: body.clone(),
            body,
            control_targets: std::sync::Arc::new(BTreeMap::new()),
            contract_interface: Arc::new(FunctionContractInterface::new(return_type, parameters)),
            global_variables: Vec::new(),
            global_arrays: Vec::new(),
            static_variables: Vec::new(),
            static_storage: std::sync::Arc::new(FunctionStaticStorage {
                static_arrays: Vec::new(),
                global_aggregates: Vec::new(),
                global_aggregate_arrays: Vec::new(),
                static_aggregates: Vec::new(),
                static_aggregate_arrays: Vec::new(),
            }),
            string_literals: Vec::new(),
            address_taken_locals: AddressTakenLocals::default(),
            loop_source_index: LoopSourceIndexCache::default(),
            callee_static_storage: CalleeStaticStorage::default(),
            natural_loop_source: None,
        }
    }

    pub fn with_global_variables(mut self, global_variables: Vec<Global>) -> Self {
        self.global_variables = global_variables;
        self
    }

    pub fn with_global_arrays(mut self, global_arrays: Vec<GlobalArray>) -> Self {
        self.global_arrays = global_arrays;
        self
    }

    pub fn with_global_aggregates(mut self, global_aggregates: Vec<GlobalAggregate>) -> Self {
        let mut static_storage = (*self.static_storage).clone();
        static_storage.global_aggregates = global_aggregates;
        self.static_storage = std::sync::Arc::new(static_storage);
        self
    }

    pub fn with_global_aggregate_arrays(
        mut self,
        global_aggregate_arrays: Vec<GlobalAggregateArray>,
    ) -> Self {
        let mut static_storage = (*self.static_storage).clone();
        static_storage.global_aggregate_arrays = global_aggregate_arrays;
        self.static_storage = std::sync::Arc::new(static_storage);
        self
    }

    pub fn with_static_variables(mut self, static_variables: Vec<StaticLocal>) -> Self {
        self.static_variables = static_variables;
        self
    }

    pub fn with_static_arrays(mut self, static_arrays: Vec<StaticArray>) -> Self {
        let mut static_storage = (*self.static_storage).clone();
        static_storage.static_arrays = static_arrays;
        self.static_storage = std::sync::Arc::new(static_storage);
        self
    }

    pub fn with_static_aggregates(mut self, static_aggregates: Vec<StaticAggregate>) -> Self {
        let mut static_storage = (*self.static_storage).clone();
        static_storage.static_aggregates = static_aggregates;
        self.static_storage = std::sync::Arc::new(static_storage);
        self
    }

    pub fn with_static_aggregate_arrays(
        mut self,
        static_aggregate_arrays: Vec<StaticAggregateArray>,
    ) -> Self {
        let mut static_storage = (*self.static_storage).clone();
        static_storage.static_aggregate_arrays = static_aggregate_arrays;
        self.static_storage = std::sync::Arc::new(static_storage);
        self
    }

    pub fn with_string_literals(mut self, string_literals: Vec<StringLiteral>) -> Self {
        self.string_literals = string_literals;
        self
    }

    /// This function with `callees` as the static storage of the functions
    /// its body calls directly ([`CalleeStaticStorage`]).
    pub fn with_callee_static_storage(mut self, callees: Vec<ProgramFunction>) -> Self {
        self.callee_static_storage = CalleeStaticStorage(callees.into());
        self
    }

    /// The static storage of the functions this body calls directly that its
    /// own storage does not declare.
    pub fn callee_static_storage(&self) -> &[ProgramFunction] {
        &self.callee_static_storage.0
    }

    /// This function's static storage alone: its name, which names its
    /// static locals, and its storage, without a body or parameters.
    pub fn static_storage_only(&self) -> ProgramFunction {
        let mut storage = ProgramFunction::new(
            ProgramType::Void,
            self.name.clone(),
            vec![],
            ProgramStatement::Skip,
        )
        .with_shared_static_storage(self.shared_static_storage);
        storage.global_variables = self.global_variables.clone();
        storage.global_arrays = self.global_arrays.clone();
        storage.static_variables = self.static_variables.clone();
        storage.static_storage = self.static_storage.clone();
        storage.string_literals = self.string_literals.clone();
        storage
    }

    /// A storage-only function that holds `string_literals`.
    pub fn string_literal_storage(name: &str, string_literals: Vec<StringLiteral>) -> Self {
        ProgramFunction::new(ProgramType::Void, name, vec![], ProgramStatement::Skip)
            .with_string_literals(string_literals)
    }

    /// This storage-only function without the globals and literals `owner`
    /// declares, which `owner`'s entry installs itself; none when nothing is
    /// left.
    pub fn static_storage_beyond(&self, owner: &ProgramFunction) -> Option<ProgramFunction> {
        let globals = owner
            .global_variables
            .iter()
            .map(Global::kernel_name)
            .chain(owner.global_arrays.iter().map(GlobalArray::kernel_name))
            .chain(
                owner
                    .global_aggregates()
                    .iter()
                    .map(GlobalAggregate::kernel_name),
            )
            .chain(
                owner
                    .global_aggregate_arrays()
                    .iter()
                    .map(GlobalAggregateArray::kernel_name),
            )
            .collect::<BTreeSet<_>>();
        let literals = owner
            .string_literals
            .iter()
            .map(StringLiteral::identity)
            .collect::<BTreeSet<_>>();
        let mut storage = self.static_storage_only();
        storage
            .global_variables
            .retain(|global| !globals.contains(global.kernel_name()));
        storage
            .global_arrays
            .retain(|global| !globals.contains(global.kernel_name()));
        let shared = Arc::make_mut(&mut storage.static_storage);
        shared
            .global_aggregates
            .retain(|global| !globals.contains(global.kernel_name()));
        shared
            .global_aggregate_arrays
            .retain(|global| !globals.contains(global.kernel_name()));
        storage
            .string_literals
            .retain(|literal| !literals.contains(literal.identity()));
        let static_storage = &storage.static_storage;
        let empty = storage.global_variables.is_empty()
            && storage.global_arrays.is_empty()
            && storage.static_variables.is_empty()
            && storage.string_literals.is_empty()
            && static_storage.static_arrays.is_empty()
            && static_storage.global_aggregates.is_empty()
            && static_storage.global_aggregate_arrays.is_empty()
            && static_storage.static_aggregates.is_empty()
            && static_storage.static_aggregate_arrays.is_empty();
        (!empty).then_some(storage)
    }

    pub fn with_source_body(mut self, source_body: ProgramStatement) -> Self {
        self.source_body = source_body;
        self.loop_source_index = LoopSourceIndexCache::default();
        self
    }

    pub fn with_natural_loop_source(
        mut self,
        source: Option<(ControlTargetId, Option<ControlTargetId>)>,
    ) -> Self {
        self.natural_loop_source = source;
        self.loop_source_index = LoopSourceIndexCache::default();
        self
    }

    pub fn with_control_targets(
        mut self,
        control_targets: BTreeMap<ControlTargetId, ControlTarget>,
    ) -> Self {
        self.control_targets = std::sync::Arc::new(control_targets);
        self
    }

    pub fn with_control_targets_from(mut self, source: &Self) -> Self {
        self.control_targets = source.control_targets.clone();
        self
    }

    pub fn control_target(&self, target: ControlTargetId) -> Option<&ControlTarget> {
        self.control_targets.get(&target)
    }

    pub(crate) fn control_target_count(&self) -> usize {
        self.control_targets.len()
    }

    pub fn with_body(mut self, body: ProgramStatement) -> Self {
        self.body = body;
        self.address_taken_locals = AddressTakenLocals::default();
        self.loop_source_index = LoopSourceIndexCache::default();
        self
    }

    /// Proof-only body annotations do not change a checked function entry.
    /// Every other part of its semantic identity must still match. The
    /// exhaustive pattern makes new function metadata opt into this check.
    pub(in crate::kernel) fn has_same_entry_and_source(&self, other: &Self) -> bool {
        let Self {
            program_entry,
            shared_static_storage,
            name,
            inline_body,
            body: _,
            source_body,
            control_targets,
            contract_interface,
            global_variables,
            global_arrays,
            static_variables,
            static_storage,
            string_literals,
            address_taken_locals: _,
            loop_source_index: _,
            // Derived from the source body and the program.
            callee_static_storage: _,
            natural_loop_source,
        } = self;
        *program_entry == other.program_entry
            && *shared_static_storage == other.shared_static_storage
            && name == &other.name
            && *inline_body == other.inline_body
            && natural_loop_source == &other.natural_loop_source
            && source_body == &other.source_body
            && control_targets == &other.control_targets
            && contract_interface == &other.contract_interface
            && global_variables == &other.global_variables
            && global_arrays == &other.global_arrays
            && static_variables == &other.static_variables
            && static_storage == &other.static_storage
            && string_literals == &other.string_literals
    }

    pub fn with_resource_summary(
        mut self,
        requires: Vec<ResourceSpec>,
        ensures: Vec<ResourceSpec>,
    ) -> Self {
        let interface = Arc::make_mut(&mut self.contract_interface);
        interface.resource_requires = requires;
        interface.resource_ensures = ensures;
        interface.representation_copy = interface.representation_transfer();
        let rule =
            super::super::functions::SummaryResourceTransferRule::compile(&self.contract_interface);
        Arc::make_mut(&mut self.contract_interface).resource_transfer_rule = Arc::new(rule);
        self
    }

    /// An abstract exchange is proved with the permission and guard alone.
    /// Its body cannot inspect the assertion. At a call it must forward
    /// exactly the assertion carried by that same permission, in the same
    /// direction as the guard.
    pub fn with_dependent_transfers(
        mut self,
        transfers: &[DependentTransfer],
    ) -> Result<Self, &'static str> {
        if transfers.is_empty() {
            return Ok(self);
        }
        let [transfer] = transfers else {
            return Err("a checked guard transfer has exactly one associated payload");
        };
        let interface = Arc::make_mut(&mut self.contract_interface);
        let helper = super::super::mutexes::helper_contracts::classify(interface)?
            .ok_or("an abstract payload must travel with its guard")?;
        if helper.payload.is_some()
            || helper.guard.role() != transfer.role
            || transfer.optional
            || transfer.source
                != TransferSource::Payload(helper.access.binding_identity().expect("named access"))
        {
            return Err("an abstract payload must travel with its guard and permission");
        }
        interface.dependent_transfers = transfers.into();
        Ok(self)
    }

    pub fn with_resource_constructors(mut self, constructors: Vec<ResourceSpec>) -> Self {
        Arc::make_mut(&mut self.contract_interface).resource_constructors = constructors;
        self
    }

    /// Internal staging hook for importers and tests. No source frontend opts
    /// into the exceptional channel yet.
    #[cfg(any(test, feature = "test-support"))]
    pub fn with_int32_exceptional_outcome(mut self) -> Self {
        Arc::make_mut(&mut self.contract_interface).exceptional_signature =
            ExceptionalSignature::Int32;
        self
    }

    pub fn with_exceptional_outcome(mut self, payload_type: ProgramType) -> Self {
        Arc::make_mut(&mut self.contract_interface).exceptional_signature = match payload_type {
            ProgramType::Int32 => ExceptionalSignature::Int32,
            ProgramType::Parameter(name) => ExceptionalSignature::Opaque(name),
            _ => panic!("unsupported exceptional payload type"),
        };
        self
    }

    /// Internal staging hook for the exceptional postcondition family. The
    /// payload is available to these propositions through the kernel's
    /// exceptional-result binding.
    pub fn with_exceptional_ensures(mut self, ensures: Vec<SpecProposition>) -> Self {
        Arc::make_mut(&mut self.contract_interface).set_exceptional_ensures(ensures);
        Arc::make_mut(&mut self.contract_interface).refresh_object_types();
        self
    }

    pub fn with_contract(
        mut self,
        requires: Vec<SpecProposition>,
        ensures: Vec<SpecProposition>,
        mutable: Vec<MemorySegment>,
        claims: Vec<FunctionContractClaim>,
        opaque_supported: bool,
    ) -> Self {
        Arc::make_mut(&mut self.contract_interface).contract_requires = requires;
        Arc::make_mut(&mut self.contract_interface).contract_requirement_sources =
            ContractRequirementSources(vec![None; self.contract_interface.contract_requires.len()]);
        Arc::make_mut(&mut self.contract_interface).set_contract_ensures(ensures);
        Arc::make_mut(&mut self.contract_interface).contract_mutable = mutable;
        Arc::make_mut(&mut self.contract_interface).resource_derived_frame_mixed = false;
        Arc::make_mut(&mut self.contract_interface).contract_effect_claim_required =
            !self.contract_interface.contract_mutable.is_empty();
        Arc::make_mut(&mut self.contract_interface).resource_derived_mutable_frame = false;
        Arc::make_mut(&mut self.contract_interface).contract_claims = claims;
        Arc::make_mut(&mut self.contract_interface).opaque_contract_supported = opaque_supported;
        Arc::make_mut(&mut self.contract_interface).refresh_object_types();
        let rule =
            super::super::functions::SummaryResourceTransferRule::compile(&self.contract_interface);
        Arc::make_mut(&mut self.contract_interface).resource_transfer_rule = Arc::new(rule);
        self
    }

    /// Records the function's declared expression `decreases` measure.
    ///
    /// The measure is part of the contract interface, so it is part of this
    /// function's semantic identity: a verified rule, and every claim bound
    /// to it, names the function that declared the measure, and a function
    /// that declares none is a different `ProgramFunction`.
    pub fn with_recursion_measure(mut self, measure: Vec<RankingComponent>) -> Self {
        Arc::make_mut(&mut self.contract_interface).recursion_measure = measure;
        self
    }

    /// Declares an anonymous resource requirement ranked at each recursive call.
    pub fn with_recursion_resource(mut self, requirement: Option<usize>) -> Self {
        Arc::make_mut(&mut self.contract_interface).recursion_resource = requirement;
        self
    }

    /// Records the signature's `diverges` marker.
    pub fn with_divergence(mut self, diverges: bool) -> Self {
        Arc::make_mut(&mut self.contract_interface).diverges = diverges;
        self
    }

    /// Declares a structural `decreases t` measure ranked at each call.
    pub fn with_recursion_binder(mut self, binder: Option<String>) -> Self {
        Arc::make_mut(&mut self.contract_interface).recursion_binder = binder;
        self
    }

    /// Declares the other members of this function's recursive component.
    /// They are part of the interface, and so of this function's identity:
    /// the anchor constructed at opening ranks calls to exactly these functions.
    pub fn with_recursion_peers(mut self, mut peers: Vec<String>) -> Self {
        peers.sort();
        peers.dedup();
        peers.retain(|peer| peer != &self.name);
        Arc::make_mut(&mut self.contract_interface).recursion_peers = peers;
        self
    }

    pub fn with_contract_requirement_sources(mut self, sources: Vec<Option<usize>>) -> Self {
        assert_eq!(
            sources.len(),
            self.contract_interface.contract_requires.len(),
            "contract requirement source map must match lowered requirements"
        );
        Arc::make_mut(&mut self.contract_interface).contract_requirement_sources =
            ContractRequirementSources(sources);
        self
    }

    #[cfg(test)]
    pub(crate) fn without_test_contract_requirement_sources(mut self) -> Self {
        Arc::make_mut(&mut self.contract_interface).contract_requirement_sources =
            ContractRequirementSources::default();
        self
    }

    /// Marks the mutable frame as inferred from consumed resource ownership.
    /// Such a frame is part of the resource transition, not an omitted
    /// function-level Effect claim. This narrow crate-level escape hatch is
    /// used by the surface lowering; external kernel callers retain the
    /// default requirement that a nonempty frame have an Effect claim.
    /// Mark the function's write footprint as derived from its resources.
    /// The footprint itself is never stored: the kernel projects it from the
    /// checked resource transition whenever it is needed, so no lowered
    /// segment list can disagree with it. An explicit effect segment beside
    /// a resource-derived frame is a mixed interface, refused when the
    /// projection is asked for.
    pub fn with_resource_derived_mutable_frame(mut self) -> Self {
        Arc::make_mut(&mut self.contract_interface).contract_effect_claim_required = false;
        Arc::make_mut(&mut self.contract_interface).resource_derived_frame_mixed =
            !self.contract_interface.contract_mutable.is_empty();
        Arc::make_mut(&mut self.contract_interface).resource_derived_mutable_frame = true;
        self
    }

    pub fn with_composite_resource_definitions(
        self,
        definitions: Vec<CompositeResourceDefinition>,
    ) -> Self {
        self.with_prepared_composite_resource_definitions(
            &PreparedCompositeResourceDefinitions::new(definitions),
        )
    }

    /// Install one file's definitions, prepared once and shared by every
    /// function of that file.
    pub fn with_prepared_composite_resource_definitions(
        mut self,
        prepared: &PreparedCompositeResourceDefinitions,
    ) -> Self {
        let interface = Arc::make_mut(&mut self.contract_interface);
        interface.composite_definitions_need_entry_cases = prepared.need_entry_cases;
        interface.composite_resource_definitions = Arc::clone(&prepared.definitions);
        let rule =
            super::super::functions::SummaryResourceTransferRule::compile(&self.contract_interface);
        Arc::make_mut(&mut self.contract_interface).resource_transfer_rule = Arc::new(rule);
        self
    }

    pub fn composite_resource_definition(
        &self,
        name: &str,
    ) -> Option<&CompositeResourceDefinition> {
        self.contract_interface.composite_resource_definition(name)
    }

    /// The definition a proof step may fold, unfold, or observe: none for a
    /// sealed family, whose instances only trusted contracts move.
    pub(crate) fn proof_composite_resource_definition(
        &self,
        name: &str,
    ) -> Option<&CompositeResourceDefinition> {
        self.composite_resource_definition(name)
            .filter(|definition| !definition.is_sealed())
    }

    /// Records the abstract families declared without `authorized`.
    pub fn with_ordinary_abstract_families(mut self, mut families: Vec<String>) -> Self {
        families.sort();
        families.dedup();
        Arc::make_mut(&mut self.contract_interface).ordinary_abstract_families = families.into();
        self
    }

    pub fn with_predicate_unfoldings(mut self, unfoldings: Vec<PredicateUnfolding>) -> Self {
        let interface = Arc::make_mut(&mut self.contract_interface);
        interface.predicate_unfolding_clauses = PredicateUnfoldingClauses::of(&unfoldings);
        interface.predicate_unfoldings = unfoldings;
        interface.refresh_population_ensure_marks();
        self
    }

    pub fn return_type(&self) -> ProgramType {
        self.contract_interface.return_type()
    }

    pub fn with_return_pointee_constant(mut self, constant: bool) -> Self {
        Arc::make_mut(&mut self.contract_interface).return_pointee_constant = constant;
        self
    }

    pub fn with_return_pointee_class(
        mut self,
        class: Option<crate::kernel::effective_type::CAccessClass>,
    ) -> Self {
        Arc::make_mut(&mut self.contract_interface).return_pointee_class = class;
        self
    }

    pub fn return_pointee_is_constant(&self) -> bool {
        self.contract_interface.return_pointee_is_constant()
    }

    pub fn return_aggregate_layout(&self) -> Option<&AggregateLayout> {
        self.contract_interface.return_aggregate_layout()
    }

    /// Records the contract's `allocates(result, n)`: each call returns a
    /// block the call creates, as `malloc` does.
    pub fn with_fresh_result_allocation(mut self, fresh: bool) -> Self {
        Arc::make_mut(&mut self.contract_interface).fresh_result_allocation = fresh;
        self
    }

    /// A typed allocation returns a fresh object of the declared class.
    /// A pointer declaration or a cast alone supplies no such evidence.
    pub fn with_allocated_object_class(
        mut self,
        class: Option<crate::kernel::effective_type::CAccessClass>,
    ) -> Self {
        if let Some(class) = class
            && self.contract_interface.fresh_result_allocation()
            && self
                .contract_interface
                .fresh_result_allocation_guards()
                .next()
                .is_none()
        {
            Arc::make_mut(&mut self.contract_interface).return_object_type_guarantee = Some(class);
        }
        self
    }

    pub fn with_return_aggregate_layout(mut self, layout: AggregateLayout) -> Self {
        Arc::make_mut(&mut self.contract_interface).return_aggregate_layout = Some(layout);
        Arc::make_mut(&mut self.contract_interface).aggregate_return_mode =
            AggregateReturnMode::Copy;
        self
    }

    /// Selects completion into a separately supplied call destination. The
    /// contract must describe its actual storage authority and write effects.
    pub fn with_construction_return(mut self, layout: AggregateLayout) -> Self {
        Arc::make_mut(&mut self.contract_interface).return_aggregate_layout = Some(layout);
        Arc::make_mut(&mut self.contract_interface).aggregate_return_mode =
            AggregateReturnMode::Construction;
        self
    }

    /// Requires a nonthrowing void body to initialize the object named
    /// by this ordinary pointer parameter. Binding grants no storage or authority.
    /// Checked summaries retain the initialization established by the body.
    pub fn with_construction_parameter(mut self, index: usize, layout: AggregateLayout) -> Self {
        Arc::make_mut(&mut self.contract_interface).construction_parameter = Some((index, layout));
        self
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn with_inline_body(mut self) -> Self {
        self.inline_body = true;
        self
    }

    pub fn has_inline_body(&self) -> bool {
        self.inline_body
    }

    pub fn parameters(&self) -> &[ProgramParameter] {
        self.contract_interface.parameters()
    }

    pub fn extend_parameters(&mut self, parameters: impl IntoIterator<Item = ProgramParameter>) {
        let interface = Arc::make_mut(&mut self.contract_interface);
        interface.parameters.extend(parameters);
        interface.refresh_object_types();
    }

    pub(crate) fn pop_parameter(&mut self) -> Option<ProgramParameter> {
        let interface = Arc::make_mut(&mut self.contract_interface);
        let popped = interface.parameters.pop();
        if interface.representation_copy.is_some() {
            interface.representation_copy = interface.representation_transfer();
        }
        popped
    }

    /// This function with its last `count` parameters as contract value
    /// parameters: values its contract names that are not C arguments. A
    /// call binds them per call; the body is proved for every value.
    pub fn with_trailing_value_parameters(mut self, count: usize) -> Option<Self> {
        if count == 0 {
            return Some(self);
        }
        self.contract_interface = Arc::new(
            Arc::unwrap_or_clone(self.contract_interface).with_trailing_value_parameters(count)?,
        );
        Some(self)
    }

    pub fn global_variables(&self) -> &[Global] {
        &self.global_variables
    }

    pub fn global_arrays(&self) -> &[GlobalArray] {
        &self.global_arrays
    }

    pub fn global_aggregates(&self) -> &[GlobalAggregate] {
        self.static_storage.global_aggregates.as_slice()
    }

    pub fn global_aggregate_arrays(&self) -> &[GlobalAggregateArray] {
        self.static_storage.global_aggregate_arrays.as_slice()
    }

    pub fn static_variables(&self) -> &[StaticLocal] {
        &self.static_variables
    }

    pub fn static_arrays(&self) -> &[StaticArray] {
        self.static_storage.static_arrays.as_slice()
    }

    pub fn static_aggregates(&self) -> &[StaticAggregate] {
        self.static_storage.static_aggregates.as_slice()
    }

    pub fn static_aggregate_arrays(&self) -> &[StaticAggregateArray] {
        self.static_storage.static_aggregate_arrays.as_slice()
    }

    pub fn string_literals(&self) -> &[StringLiteral] {
        &self.string_literals
    }

    pub fn function_pointer_type(&self) -> ProgramType {
        self.contract_interface.function_pointer_type()
    }

    pub fn exceptional_signature(&self) -> ExceptionalSignature {
        self.contract_interface.exceptional_signature()
    }

    pub fn body(&self) -> &ProgramStatement {
        &self.body
    }

    pub fn source_body(&self) -> &ProgramStatement {
        &self.source_body
    }

    pub fn resource_requires(&self) -> &[ResourceSpec] {
        self.contract_interface.resource_requires()
    }

    pub fn resource_ensures(&self) -> &[ResourceSpec] {
        self.contract_interface.resource_ensures()
    }

    pub fn resource_constructors(&self) -> &[ResourceSpec] {
        self.contract_interface.resource_constructors()
    }

    pub fn contract_requires(&self) -> &[SpecProposition] {
        self.contract_interface.contract_requires()
    }

    pub(crate) fn pop_contract_requirement(&mut self) -> Option<SpecProposition> {
        Arc::make_mut(&mut self.contract_interface)
            .contract_requires
            .pop()
    }

    pub fn contract_ensures(&self) -> &[SpecProposition] {
        self.contract_interface.contract_ensures()
    }

    pub(crate) fn exceptional_ensures(&self) -> &[SpecProposition] {
        self.contract_interface.exceptional_ensures()
    }

    pub fn contract_mutable(&self) -> &[MemorySegment] {
        self.contract_interface.contract_mutable()
    }

    pub fn contract_effect_claim_required(&self) -> bool {
        self.contract_interface.contract_effect_claim_required()
    }

    pub fn resource_derived_mutable_frame(&self) -> bool {
        self.contract_interface.resource_derived_mutable_frame()
    }

    pub fn contract_claims(&self) -> &[FunctionContractClaim] {
        self.contract_interface.contract_claims()
    }

    pub fn opaque_contract_supported(&self) -> bool {
        self.contract_interface.opaque_contract_supported()
    }

    pub(crate) fn verified_direct_contract_supported(&self) -> bool {
        // Eligibility depends on the interface. A reusable rule still needs
        // checked body safety; an internal throw may be caught or excluded
        // by the contract's preconditions.
        self.contract_interface.verified_direct_contract_supported()
    }

    pub fn composite_resource_definitions(&self) -> &[CompositeResourceDefinition] {
        self.contract_interface.composite_resource_definitions()
    }

    pub fn predicate_unfoldings(&self) -> &[PredicateUnfolding] {
        self.contract_interface.predicate_unfoldings()
    }

    /// See [`FunctionContractInterface::requirement_unfolding`].
    pub fn requirement_unfolding(&self, index: usize) -> Option<&PredicateUnfolding> {
        self.contract_interface.requirement_unfolding(index)
    }

    /// See [`FunctionContractInterface::ensure_unfolding`].
    pub fn ensure_unfolding(&self, index: usize) -> Option<&PredicateUnfolding> {
        self.contract_interface.ensure_unfolding(index)
    }

    /// The body-independent contract carrier used by direct calls, callback
    /// applications, refinement, and certification.
    pub fn contract_interface(&self) -> &FunctionContractInterface {
        &self.contract_interface
    }
}

impl PredicateUnfolding {
    /// The unfolding of `predicate` to `body`, lowered from `clause`.
    pub fn new(
        mut predicate: SpecProposition,
        body: SpecProposition,
        clause: PredicateClause,
    ) -> Self {
        if let SpecProposition::Predicate {
            resource_state_dependent,
            ..
        } = &mut predicate
        {
            // A client cannot erase a model dependency from a registered body.
            *resource_state_dependent |=
                super::super::spec::predicate_dependencies::observes_resource_state(&body);
        }
        Self::from_lowered_contract(predicate, body, clause)
    }

    /// The contract lowerer has already classified the predicate definition
    /// and its callees before substituting the actual arguments. Scanning the
    /// instantiated body here would turn an explicit value such as the count
    /// in `one(count(ticket(p)))` into a second, implicit state argument.
    pub fn from_lowered_contract(
        predicate: SpecProposition,
        body: SpecProposition,
        clause: PredicateClause,
    ) -> Self {
        Self {
            predicate,
            body,
            clause: PredicateClauseSource(clause),
            requirement_source: PredicateRequirementSource::default(),
        }
    }

    /// The contract clause this unfolding was lowered from.
    pub fn clause(&self) -> PredicateClause {
        self.clause.0
    }

    pub fn with_requirement_source(mut self, source: usize) -> Self {
        self.requirement_source = PredicateRequirementSource(Some(source));
        self
    }

    pub(crate) fn requirement_source(&self) -> Option<usize> {
        self.requirement_source.0
    }

    pub fn predicate(&self) -> &SpecProposition {
        &self.predicate
    }

    pub fn body(&self) -> &SpecProposition {
        &self.body
    }
}

impl CompositeResourceDefinition {
    pub fn with_resource_parameters(mut self, parameters: Vec<ResourceSpec>) -> Self {
        self.resource_parameters = parameters;
        self
    }

    pub fn resource_parameters(&self) -> &[ResourceSpec] {
        &self.resource_parameters
    }

    pub fn with_instance_schema(mut self, schema: Option<ResourceFieldSchema>) -> Self {
        self.instance_schema = schema;
        self
    }

    pub fn instance_field_schema(&self) -> Option<&ResourceFieldSchema> {
        self.instance_schema.as_ref()
    }

    /// Whether this definition requires named ownership. A resource with
    /// witnesses and no model fields may also have ordinary unnamed owners.
    pub(crate) fn has_model_fields(&self) -> bool {
        self.instance_field_schema()
            .is_some_and(|schema| !schema.is_fieldless())
    }

    pub fn with_resource_match_body(mut self, body: Option<ResourceMatchBody>) -> Self {
        self.matched = body;
        self.thread_confined |= self.owns_population_authority();
        self
    }

    /// Named child instances of the unmatched body.
    pub fn with_children(mut self, children: Vec<ResourceChildSpec>) -> Self {
        self.children = children;
        self
    }
    pub fn new(
        name: impl Into<String>,
        parameters: Vec<ProgramParameter>,
        condition: Option<SpecProposition>,
        recursive: bool,
        contains: Vec<ResourceSpec>,
        facts: Vec<SpecProposition>,
    ) -> Self {
        let fact_source_indices = (0..facts.len()).collect();
        let mut definition = Self {
            resource_parameters: Vec::new(),
            instance_schema: None,
            matched: None,
            name: name.into(),
            parameters,
            witnesses: Vec::new(),
            condition,
            recursive,
            matched_recursive: false,
            facts_read_counts: false,
            thread_confined: false,
            contains_mutex_authority: false,
            has_a_view: false,
            nests_a_view: false,
            authorized: false,
            reaches_population: false,
            may_own_allocation: false,
            owned_footprint_unnamed: false,
            footprint_reads_memory: true,
            footprint_reads_only_owned_cells: false,
            facts_claim_liveness: false,
            contains,
            children: Vec::new(),
            facts,
            fact_source_indices,
            fact_source_spellings: Vec::new(),
            sealed: false,
        };
        // An authority control is confined to its creating thread
        // (`thread_confinement`); computing it here keeps every copy of the
        // definition, surface and kernel, in agreement.
        definition.thread_confined = definition.owns_population_authority();
        definition
    }

    pub fn with_witnesses(mut self, witnesses: Vec<ProgramParameter>) -> Self {
        self.witnesses = witnesses;
        self
    }

    pub fn with_fact_source_indices(mut self, indices: Vec<usize>) -> Self {
        self.fact_source_indices = indices;
        self
    }

    pub fn with_fact_source_spellings(mut self, spellings: Vec<String>) -> Self {
        self.fact_source_spellings = spellings;
        self
    }

    pub(crate) fn fact_source_spelling(&self, compiled_index: usize) -> Option<&str> {
        self.fact_source_index(compiled_index)
            .and_then(|index| self.fact_source_spellings.get(index))
            .map(String::as_str)
    }

    pub fn fact_source_index(&self, compiled_index: usize) -> Option<usize> {
        self.fact_source_indices.get(compiled_index).copied()
    }

    pub fn with_facts_read_counts(mut self, facts_read_counts: bool) -> Self {
        self.facts_read_counts = facts_read_counts;
        self
    }

    pub fn with_liveness_facts(mut self, facts_claim_liveness: bool) -> Self {
        self.facts_claim_liveness = facts_claim_liveness;
        self
    }

    /// Whether a stable borrow of this composite may carry its body facts:
    /// recovery restores the exact escrowed head, so a fact is re-asserted
    /// precisely as folded, which is sound when everything the fact depends
    /// on is stable for the borrow. The body's memory and tokens are; a
    /// population count the caller may change elsewhere and the liveness of
    /// storage the fact names are not (D12).
    pub fn facts_are_borrow_stable(&self) -> bool {
        !self.facts_read_counts && !self.facts_claim_liveness
    }

    /// Equal arguments make every instance own the same positive cell range.
    /// This is a uniqueness consequence of exclusive memory ownership, not a
    /// declaration that families without memory are implicitly multiple.
    pub(in crate::kernel) fn has_fixed_exclusive_memory(&self) -> bool {
        self.witnesses.is_empty()
            && self.contains.iter().any(|child| {
                if child.access() != ResourceAccessMode::Own
                    || child.quantity() != &ResourceQuantity::One
                    || child.guard().is_some()
                {
                    return false;
                }
                let ResourceTerm::Memory(segment) = child.term() else {
                    return false;
                };
                let ProgramExpression::Variable(parameter) = &segment.base else {
                    return false;
                };
                let (Some(start), Some(end)) = (segment.start.machine_word(MachineIntegerType::Int32), segment.end.machine_word(MachineIntegerType::Int32)) else { return false; };
                segment.guard.is_none()
                    && segment.element_width > 0
                    && self.parameters.iter().any(|p| p.binding_name() == parameter)
                    && matches!((start.word32_constant(), end.word32_constant()), (Some(a), Some(b)) if (a as i32) < (b as i32))
            })
    }

    /// Whether the memory this body owns is a function of the composite's
    /// arguments alone: no condition, matched arm, witness, recursion,
    /// population authority or instance schema, and every clause an
    /// unguarded owned memory segment spelled from parameters and constants
    /// by casts, arithmetic and byte offsets, never by a load, with its base
    /// rooted at a pointer parameter. Opening such a body reads neither memory
    /// nor facts, so its ranges are the same wherever its fact is held, and a
    /// question about one address needs only the composites whose arguments
    /// spell its base (`memory_state::CallKeptRanges::range_holding`).
    pub(in crate::kernel) fn has_argument_direct_body(&self) -> bool {
        let parameter =
            |name: &BindingName| self.parameters.iter().any(|p| p.binding_name() == name);
        fn direct(
            expression: &ProgramExpression,
            parameter: &dyn Fn(&BindingName) -> bool,
        ) -> bool {
            match expression {
                ProgramExpression::Variable(name) => parameter(name),
                ProgramExpression::Value(value) => value.value().pointer().is_none(),
                ProgramExpression::Cast { expression, .. } => direct(expression, parameter),
                ProgramExpression::PointerOffsetBytes { pointer, .. } => direct(pointer, parameter),
                ProgramExpression::Add(left, right)
                | ProgramExpression::Subtract(left, right)
                | ProgramExpression::Multiply(left, right) => {
                    direct(left, parameter) && direct(right, parameter)
                }
                _ => false,
            }
        }
        fn rooted(
            expression: &ProgramExpression,
            parameter: &dyn Fn(&BindingName) -> bool,
        ) -> bool {
            match expression {
                ProgramExpression::Variable(name) => parameter(name),
                ProgramExpression::Cast { expression, .. } => rooted(expression, parameter),
                ProgramExpression::PointerOffsetBytes { pointer, .. } => rooted(pointer, parameter),
                ProgramExpression::Add(left, _) | ProgramExpression::Subtract(left, _) => {
                    rooted(left, parameter)
                }
                _ => false,
            }
        }
        self.witnesses.is_empty()
            && self.condition.is_none()
            && self.matched.is_none()
            && self.instance_schema.is_none()
            && !self.recursive
            && !self.matched_recursive
            && !self.owns_population_authority()
            && !self.contains.is_empty()
            && self.contains.iter().all(|child| {
                let ResourceTerm::Memory(segment) = child.term() else {
                    return false;
                };
                child.access() == ResourceAccessMode::Own
                    && child.quantity() == &ResourceQuantity::One
                    && child.guard().is_none()
                    && child.resource_arguments().is_empty()
                    && segment.guard.is_none()
                    && rooted(&segment.base, &parameter)
                    && direct(&segment.base, &parameter)
                    && direct(&segment.start, &parameter)
                    && direct(&segment.end, &parameter)
            })
    }

    /// Every resource ingredient is determined by the head's typed pointer
    /// and stays in its allocation. A load, witness or opaque child would
    /// require inspecting the body at the call's memory state.
    pub(in crate::kernel) fn confines_retirement_to_argument_block(
        &self,
        argument_type: ProgramType,
    ) -> bool {
        let [parameter] = self.parameters.as_slice() else {
            return false;
        };
        let rooted = |expression: &ProgramExpression| matches!(expression, ProgramExpression::Variable(name) if name == parameter.binding_name());
        let literal = |expression: &ProgramExpression| {
            expression
                .machine_word(MachineIntegerType::Int32)
                .and_then(|word| word.word32_constant())
                .is_some()
                || expression
                    .machine_word(MachineIntegerType::UInt64)
                    .and_then(|word| word.uint64_constant())
                    .is_some()
        };
        parameter.program_type() == argument_type
            && self.witnesses.is_empty()
            && self.condition.is_none()
            && self.matched.is_none()
            && self.instance_schema.is_none()
            && self.resource_parameters.is_empty()
            && self.children.is_empty()
            && !self.is_recursive()
            && !self.is_sealed()
            && !self.is_authorized()
            && self.contains.iter().all(|child| {
                if child.access() != ResourceAccessMode::Own
                    || child.quantity() != &ResourceQuantity::One
                    || child.guard().is_some()
                    || child.state_source() != ResourceStateSource::Current
                    || !child.resource_arguments().is_empty()
                {
                    return false;
                }
                crate::instrumentation::record_deterministic_work(1);
                match child.term() {
                    ResourceTerm::Memory(segment) => {
                        segment.guard.is_none()
                            && rooted(&segment.base)
                            && literal(&segment.start)
                            && literal(&segment.end)
                    }
                    ResourceTerm::Token {
                        name,
                        arguments,
                        argument_state_sources,
                        parameter_types,
                    } => {
                        let [
                            crate::kernel::SpecExpression::ProgramExpression(pointer),
                            crate::kernel::SpecExpression::ProgramExpression(size),
                        ] = arguments.as_slice()
                        else {
                            return false;
                        };
                        let ProgramExpression::Value(size_value) = size else {
                            return false;
                        };
                        name == ResourceFact::ALLOCATION_RESOURCE_NAME
                            && rooted(pointer)
                            && literal(size)
                            && argument_state_sources == &[ResourceStateSource::Current; 2]
                            && parameter_types == &[argument_type, size_value.program_type()]
                    }
                    _ => false,
                }
            })
    }

    pub fn witnesses(&self) -> &[ProgramParameter] {
        &self.witnesses
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn parameters(&self) -> &[ProgramParameter] {
        &self.parameters
    }

    pub fn condition(&self) -> Option<&SpecProposition> {
        self.condition.as_ref()
    }

    /// Whether this definition contains an instance of itself, wherever the
    /// child clause is written.
    ///
    /// A matched definition keeps its children inside the arms, so the
    /// `recursive` flag — which describes the unmatched memory body that
    /// instance fold/unfold rewrites — never sees them. Callers that ask about
    /// the definition rather than about that body (expansion cycle guards,
    /// certification-cache and eager-expansion declines, structural measures)
    /// must see a matched `tree_at` as recursive too.
    pub fn is_recursive(&self) -> bool {
        self.recursive || self.matched_recursive
    }

    pub fn with_matched_recursion(mut self, matched_recursive: bool) -> Self {
        self.matched_recursive = matched_recursive;
        self
    }

    /// Whether the body, unmatched or in an arm, owns a population
    /// authority: the definition is an authority control.
    pub fn owns_population_authority(&self) -> bool {
        self.contains
            .iter()
            .chain(
                self.matched
                    .iter()
                    .flat_map(|body| body.arms.iter())
                    .flat_map(|arm| arm.contains.iter()),
            )
            .any(|spec| matches!(spec.term(), ResourceTerm::PopulationAuthority { .. }))
    }

    /// Marks a field-bearing abstract family, which no proof step folds,
    /// unfolds, or observes.
    pub fn with_sealed(mut self, sealed: bool) -> Self {
        self.sealed = sealed;
        self
    }

    pub fn is_sealed(&self) -> bool {
        self.sealed
    }

    pub fn with_authorized(mut self, authorized: bool) -> Self {
        self.authorized = authorized;
        self
    }

    /// Whether the family was declared `authorized resource`.
    pub fn is_authorized(&self) -> bool {
        self.authorized
    }

    /// Whether folding, unfolding or moving this family can touch a
    /// population: see the `reaches_population` field.
    pub fn reaches_population(&self) -> bool {
        self.reaches_population
    }

    /// Whether an instance can own a heap allocation: see the
    /// `may_own_allocation` field.
    pub fn may_own_allocation(&self) -> bool {
        self.may_own_allocation
    }

    pub fn is_thread_confined(&self) -> bool {
        self.thread_confined
    }

    /// Whether what an instance covers can change with memory.
    pub fn footprint_reads_memory(&self) -> bool {
        self.footprint_reads_memory
    }

    /// Whether a fact about the resource `name` names a memory state: its
    /// footprint is read from memory, or `definitions`, sorted by name, do
    /// not define it. `Some(true)` when the resource owns every cell its
    /// footprint is read from.
    pub fn footprint_moment(definitions: &[Self], name: &str) -> Option<bool> {
        let first = definitions.partition_point(|definition| {
            crate::instrumentation::record_deterministic_work(1);
            definition.name() < name
        });
        let mut named = definitions[first..]
            .iter()
            .take_while(|definition| definition.name() == name)
            .peekable();
        if named.peek().is_none() {
            return Some(false);
        }
        named
            .filter(|definition| definition.footprint_reads_memory)
            .map(|definition| definition.footprint_reads_only_owned_cells)
            .reduce(|left, right| left && right)
    }

    /// Whether this definition's owned footprint reaches memory no clause
    /// instance names (`owned_footprint_reach`).
    pub(crate) fn owned_footprint_reaches_unnamed_memory(&self) -> bool {
        self.owned_footprint_unnamed
    }

    /// Every family this definition contains or names as a child, in its
    /// unmatched body and in each arm.
    pub(crate) fn referenced_family_names(&self) -> impl Iterator<Item = &str> {
        let contained = self
            .contains
            .iter()
            .chain(
                self.matched
                    .iter()
                    .flat_map(|body| body.arms.iter())
                    .flat_map(|arm| arm.contains.iter()),
            )
            .filter_map(|spec| spec.contained_definition_name());
        let children = self
            .children
            .iter()
            .chain(
                self.matched
                    .iter()
                    .flat_map(|body| body.arms.iter())
                    .flat_map(|arm| arm.children.iter()),
            )
            .map(|child| child.resource.as_str());
        contained.chain(children)
    }

    pub fn needs_outcome_resource_transfer(&self) -> bool {
        self.recursive || self.owns_population_authority()
    }

    pub fn contains(&self) -> &[ResourceSpec] {
        &self.contains
    }

    pub fn facts(&self) -> &[SpecProposition] {
        &self.facts
    }
}

#[cfg(test)]
impl CompositeResourceDefinition {
    /// An authority control for kernel tests: the given body plus the owned
    /// authority over a bodyless `member` family, with facts that read counts.
    pub(crate) fn authority_control(
        name: impl Into<String>,
        parameters: Vec<ProgramParameter>,
        condition: Option<SpecProposition>,
        mut contains: Vec<ResourceSpec>,
        facts: Vec<SpecProposition>,
    ) -> Self {
        contains.push(
            ResourceSpec::new(
                ResourceTerm::PopulationAuthority {
                    population_arity: None,
                    protected: Box::new(ResourceTypeSpec {
                        resource: Box::new(ResourceSpec::composite(
                            ResourceAccessMode::Own,
                            "member".into(),
                            vec![],
                            vec![],
                        )),
                        schema: ResourceFieldSchema::new(vec![]).expect("empty schema"),
                    }),
                    state_source: ResourceStateSource::Current,
                },
                ResourceAccessMode::Own,
                ResourceQuantity::One,
                ResourceTransferRole::Consume,
                ResourceStateSource::Current,
            )
            .expect("an owned authority is a valid resource clause"),
        );
        Self::new(name, parameters, condition, false, contains, facts).with_facts_read_counts(true)
    }
}

impl FunctionContractClaim {
    pub fn body_safety() -> Self {
        Self {
            key: FunctionContractClaimKey::BodySafety,
            target: FunctionContractClaimTarget::BodySafety,
        }
    }

    pub fn effect(index: usize) -> Self {
        Self {
            key: FunctionContractClaimKey::Effect(index),
            target: FunctionContractClaimTarget::Effect,
        }
    }

    pub fn ensure_proposition(source_index: usize, contract_index: usize) -> Self {
        Self {
            key: FunctionContractClaimKey::Ensure(source_index),
            target: FunctionContractClaimTarget::EnsureProposition(contract_index),
        }
    }

    pub fn ensure_resource(source_index: usize, resource_index: usize) -> Self {
        Self {
            key: FunctionContractClaimKey::Ensure(source_index),
            target: FunctionContractClaimTarget::EnsureResource(resource_index),
        }
    }
    pub fn exceptional_ensure_proposition(source_index: usize, contract_index: usize) -> Self {
        Self {
            key: FunctionContractClaimKey::ExceptionalEnsure(source_index),
            target: FunctionContractClaimTarget::ExceptionalEnsureProposition(contract_index),
        }
    }

    pub fn key(&self) -> &FunctionContractClaimKey {
        &self.key
    }

    pub fn target(&self) -> &FunctionContractClaimTarget {
        &self.target
    }
}

impl LoopInvariantCheck {
    pub fn new(
        proposition: SpecProposition,
        entry_context: Option<String>,
        preservation_context: Option<String>,
    ) -> Self {
        Self {
            proposition,
            entry_context,
            preservation_context,
        }
    }

    pub fn proposition(&self) -> &SpecProposition {
        &self.proposition
    }

    pub fn entry_context(&self) -> Option<&str> {
        self.entry_context.as_deref()
    }

    pub fn preservation_context(&self) -> Option<&str> {
        self.preservation_context.as_deref()
    }
}

impl LoopEffectCheck {
    pub fn new(effect: LoopEffect, context: Option<String>) -> Self {
        Self {
            effect,
            span: LoopEffectSpan::Step,
            context,
            origin: LoopEffectOrigin::Unspecified,
            validated_ranges: None,
        }
    }

    pub fn new_with_origin(
        effect: LoopEffect,
        span: LoopEffectSpan,
        origin: LoopEffectOrigin,
        context: Option<String>,
    ) -> Self {
        Self {
            effect,
            span,
            context,
            origin,
            validated_ranges: None,
        }
    }

    pub fn with_validated_ranges(mut self, ranges: Vec<MemoryRange>) -> Self {
        self.validated_ranges = Some(ranges);
        self
    }

    pub fn effect(&self) -> &LoopEffect {
        &self.effect
    }

    pub fn span(&self) -> LoopEffectSpan {
        self.span
    }

    pub fn context(&self) -> Option<&str> {
        self.context.as_deref()
    }

    pub fn origin(&self) -> LoopEffectOrigin {
        self.origin
    }

    pub(crate) fn validated_ranges(&self) -> Option<&[MemoryRange]> {
        self.validated_ranges.as_deref()
    }
}

impl MemorySegment {
    pub fn source_expressions(
        &self,
    ) -> (&ProgramExpression, &ProgramExpression, &ProgramExpression) {
        (&self.base, &self.start, &self.end)
    }

    pub fn new(base: ProgramExpression, start: ProgramExpression, end: ProgramExpression) -> Self {
        Self {
            base,
            start,
            end,
            element_width: 4,
            guard: None,
            uninitialized: false,
            value_runs: Default::default(),
        }
    }

    pub fn with_element_width(mut self, element_width: u32) -> Self {
        self.element_width = element_width;
        self
    }

    pub fn element_width(&self) -> u32 {
        self.element_width
    }

    pub fn with_guard(mut self, guard: SpecProposition) -> Self {
        self.guard = Some(guard);
        self
    }

    pub fn guard(&self) -> Option<&SpecProposition> {
        self.guard.as_ref()
    }

    pub fn with_uninitialized(mut self, uninitialized: bool) -> Self {
        self.uninitialized = uninitialized;
        self
    }

    pub fn is_uninitialized(&self) -> bool {
        self.uninitialized
    }

    pub fn with_value_runs(mut self, value_runs: Option<std::sync::Arc<[(u32, u32)]>>) -> Self {
        self.value_runs.runs = value_runs;
        self
    }

    pub fn with_padding(mut self, padding: Option<ObjectPadding>) -> Self {
        self.value_runs.padding = padding;
        self
    }

    /// The gaps in each element of the range, which hold no value.
    pub fn padding(&self) -> Option<&ObjectPadding> {
        self.value_runs.padding.as_ref()
    }

    pub fn value_runs(&self) -> Option<&[(u32, u32)]> {
        self.value_runs.runs.as_deref()
    }
}

impl RangeIndexKind {
    pub fn machine_format(self) -> MachineIntegerType {
        match self {
            Self::Int32 => MachineIntegerType::Int32,
            Self::UInt64 => MachineIntegerType::UInt64,
        }
    }
}

impl MemoryRange {
    /// Physical identity for separation only. This does not carry permission
    /// to access the bytes and must not be used for ownership or containment.
    pub(crate) fn spatial_key(&self) -> Self {
        let carrier = Pointer::new(self.base.clone(), ProgramType::Void.ptr());
        Self {
            carrier: carrier.array_object().clone(),
            provenance: self.base.object_identity(),
            typed_carrier: false,
            formation_coverage: Default::default(),
            ..self.clone()
        }
    }

    pub fn from_retained_bounds(
        base: &Pointer,
        start: crate::kernel::ExecutionValue,
        end: crate::kernel::ExecutionValue,
        element_width: u32,
    ) -> Option<Self> {
        Some(
            Self::from_retained_address_bounds(base.address().clone(), start, end, element_width)?
                .with_pointer_carrier(base),
        )
    }

    /// Wide bounds read signed inputs by sign extension and `uint32` inputs by
    /// zero extension. Two constants that
    /// fit an int32 stay narrow unless both were written as uint64.
    pub fn from_retained_address_bounds(
        base: Address,
        start: crate::kernel::ExecutionValue,
        end: crate::kernel::ExecutionValue,
        element_width: u32,
    ) -> Option<Self> {
        if element_width == 0 {
            return None;
        }
        let (start, end, kind) = if start.program_type() == ProgramType::Int32
            && end.program_type() == ProgramType::Int32
            && start.written_machine().is_some()
            && end.written_machine().is_some()
        {
            (start, end, RangeIndexKind::Int32)
        } else {
            let start = start.range_numeric_value();
            let end = end.range_numeric_value();
            let both_unsigned = start.program_type() == ProgramType::UInt64
                && end.program_type() == ProgramType::UInt64;
            if !both_unsigned
                && (start.narrow_range_bits().is_some() && end.narrow_range_bits().is_some()
                    || ![&start, &end].iter().any(|v| {
                        matches!(
                            v.program_type(),
                            ProgramType::UInt32 | ProgramType::Int64 | ProgramType::UInt64
                        )
                    }))
            {
                return None;
            }
            (
                start.wide_range_word()?,
                end.wide_range_word()?,
                RangeIndexKind::UInt64,
            )
        };
        Some(Self::from_bound_operands(
            base,
            StoredMachineTerm::from_value(start)?,
            StoredMachineTerm::from_value(end)?,
            element_width,
            kind,
        ))
    }

    pub fn retained_bounds(&self) -> (&StoredMachineTerm, &StoredMachineTerm) {
        (&self.start_bound, &self.end_bound)
    }

    /// Whether both bounds are one term, in either index kind: an empty range
    /// by spelling. Compares the stored bounds without building their old
    /// form.
    pub(crate) fn has_identical_bound_terms(&self) -> bool {
        self.start_bound == self.end_bound
    }

    /// Constructs a range of four-byte elements from retained Int32 bounds.
    /// Returns `None` when either bound has a different machine format.
    pub fn from_int32_bounds(
        base: Address,
        start: StoredMachineTerm,
        end: StoredMachineTerm,
    ) -> Option<Self> {
        (start.format() == MachineIntegerType::Int32 && end.format() == MachineIntegerType::Int32)
            .then(|| {
                Self::from_bound_operands(
                    base,
                    start,
                    end,
                    ProgramType::Int32.byte_width(),
                    RangeIndexKind::Int32,
                )
            })
    }

    /// A four-byte element range with signed 32-bit bounds.
    pub(crate) fn new(base: Address, start: &KernelTerm, end: &KernelTerm) -> Self {
        Self::new_with_element_width(base, start, end, 4)
    }

    /// Observe both bound producers as signed 32-bit indices.
    pub fn new_with_element_width(
        base: Address,
        start: &KernelTerm,
        end: &KernelTerm,
        element_width: u32,
    ) -> Self {
        Self::from_bound_operands(
            base,
            StoredMachineTerm::new(MachineIntegerType::Int32, start.clone()),
            StoredMachineTerm::new(MachineIntegerType::Int32, end.clone()),
            element_width,
            RangeIndexKind::Int32,
        )
    }

    pub(in crate::kernel) fn from_bound_operands(
        base: Address,
        start_bound: StoredMachineTerm,
        end_bound: StoredMachineTerm,
        element_width: u32,
        kind: RangeIndexKind,
    ) -> Self {
        assert!(element_width > 0, "memory element width must be positive");
        let carrier = Pointer::new(base.clone(), ProgramType::Void.ptr());
        Self {
            carrier: carrier.array_object().clone(),
            provenance: base.object_identity(),
            typed_carrier: false,
            base,
            start_bound,
            end_bound,
            element_width,
            kind,
            formation_coverage: Default::default(),
            holes: Default::default(),
        }
    }

    /// The fields of a symbolic object taken out of this range.
    pub(crate) fn holes(&self) -> &[u32] {
        &self.holes
    }

    pub(crate) fn has_holes(&self) -> bool {
        !self.holes.is_empty()
    }

    /// This whole symbolic object with `holes` taken out; with none, the
    /// whole object.
    pub(crate) fn with_holes(mut self, holes: Vec<u32>) -> Self {
        self.holes = holes.into();
        self
    }

    /// The symbolic layout this range is the whole object of,
    /// `[p, p + sizeof(L))` in bytes, holes aside.
    pub(crate) fn symbolic_object(&self) -> Option<super::SymbolicLayoutName> {
        let (start, end) = self.wide_bound_operands()?;
        if self.element_width != 1 || start.written_unsigned64_constant() != Some(0) {
            return None;
        }
        match super::SymbolicLayoutName::of_operand(end)? {
            (layout, None) => Some(layout),
            _ => None,
        }
    }

    /// The type parameter this range is one whole value of,
    /// `[p, p + sizeof(T))` in bytes.
    pub(crate) fn parameter_object(&self) -> Option<super::TypeParameterName> {
        let (start, end) = self.wide_bound_operands()?;
        if self.element_width != 1 || start.written_unsigned64_constant() != Some(0) {
            return None;
        }
        super::TypeParameterName::of_size_operand(end)
    }

    /// A complete symbolic field that can be named as `memory(p.field)`.
    /// The field's span alone cannot express a partially opened resource.
    pub fn whole_symbolic_field(&self) -> Option<(Address, super::SymbolicLayoutName, u32)> {
        if self.has_holes() {
            return None;
        }
        self.symbolic_field()
    }

    /// The object and field this range is exactly, when it is all the bytes
    /// of one field of a symbolic layout: at `object + offsetof(L, f)`,
    /// spanning `f`'s extent, in bytes or in whole elements.
    pub(crate) fn symbolic_field(&self) -> Option<(Address, super::SymbolicLayoutName, u32)> {
        let (rest, layout, field) =
            super::SymbolicLayoutName::field_displacement(&self.base.offset)?;
        let extent = layout.field_extent(field);
        let exact = match self.wide_bound_operands() {
            Some((start, end)) => {
                start.written_unsigned64_constant() == Some(0)
                    && match (end.written_unsigned64_constant(), extent) {
                        (Some(count), super::AccessExtent::Bytes(bytes)) => {
                            count.checked_mul(u64::from(self.element_width))
                                == Some(u64::from(bytes))
                        }
                        (None, _) => self.element_width == 1 && extent.matches_written_operand(end),
                        _ => false,
                    }
            }
            None => {
                self.constant_start() == Some(0)
                    && matches!(extent, super::AccessExtent::Bytes(bytes)
                        if self.constant_end().and_then(|end| end.checked_mul(self.element_width))
                            == Some(bytes))
            }
        };
        exact.then(|| {
            (
                self.base
                    .with_offset(rest.cloned().unwrap_or(AddressOffset::constant(0))),
                layout,
                field,
            )
        })
    }

    /// A typed clause carries the complete pointer's origin, independently of
    /// whichever address spelling the resource algebra subsequently selects.
    pub fn from_pointer_value(
        value: &Pointer,
        start: &KernelTerm,
        end: &KernelTerm,
        element_width: u32,
    ) -> Self {
        Self::new_with_element_width(value.address().clone(), start, end, element_width)
            .with_pointer_carrier(value)
    }

    pub fn from_pointer_value_wide(
        value: &Pointer,
        start: &KernelTerm,
        end: &KernelTerm,
        element_width: u32,
    ) -> Self {
        Self::new_wide(value.address().clone(), start, end, element_width)
            .with_pointer_carrier(value)
    }

    /// Would spelling the same signed bounds on this pointer reproduce the
    /// entire range, including the origin and carrier of the pointer?
    pub fn matches_int32_range_at(&self, pointer: &Pointer) -> bool {
        let Some([start, end]) = self.int32_stored_bounds() else {
            return false;
        };
        Self::from_pointer_value(
            pointer,
            start.operand_root(),
            end.operand_root(),
            self.element_width,
        ) == *self
    }

    /// The origin and bounds ancestry retained by this admitted footprint.
    /// Its own bounds describe the authorized bytes; this carrier is not a
    /// new pointer access and does not infer a selected subobject bounds.
    pub(in crate::kernel) fn pointer_carrier(&self) -> Pointer {
        Pointer::from_parts(
            self.base.clone(),
            self.provenance.clone(),
            self.carrier.clone(),
            ProgramType::Void.ptr(),
        )
    }

    pub(in crate::kernel) fn with_pointer_carrier(mut self, value: &Pointer) -> Self {
        self.provenance = value.provenance().clone();
        self.carrier = value.array_object().with_bounds(None);
        self.typed_carrier = true;
        self
    }

    pub(in crate::kernel) fn carrier_owner(&self) -> Option<&Address> {
        self.carrier.owner()
    }

    pub(in crate::kernel) fn carrier_known(&self) -> bool {
        self.carrier.is_known()
    }

    pub fn carrier_has_known_bounds(&self) -> bool {
        self.carrier.is_allocation()
    }

    /// The object a member-array carrier was selected within: the range was
    /// formed through a member of that object, `p->data`, not from the
    /// object's own pointer.
    pub fn member_carrier_within(&self) -> Option<&Address> {
        (self.carrier.is_known() && !self.carrier.is_allocation())
            .then(|| self.carrier.owner())
            .flatten()
    }

    /// Whether a pointer at this range's base address carries its whole
    /// allocation by itself, as a local, static or heap object's address does.
    /// A parameter's pointee has an extent the pointer alone does not know, so
    /// only a byte view of it (C11 6.3.2.3p7) carries the allocation.
    pub fn base_pointer_carries_allocation(&self) -> bool {
        Pointer::new(self.base.clone(), ProgramType::Void.ptr())
            .array_object()
            .is_allocation()
    }

    pub(in crate::kernel) fn with_bounds_owner(
        mut self,
        origin: Option<Address>,
        known: bool,
    ) -> Self {
        self.carrier = ArrayObject::from_parts(known, None, origin);
        self
    }

    pub(in crate::kernel) fn with_provenance(mut self, provenance: Address) -> Self {
        self.provenance = provenance;
        self
    }

    pub(in crate::kernel) fn with_typed_carrier(mut self) -> Self {
        self.typed_carrier = true;
        self
    }

    pub(in crate::kernel) fn with_carrier_of(mut self, source: &Self) -> Self {
        self.provenance = source.provenance.clone();
        self.formation_coverage = source.formation_coverage.clone();
        self.typed_carrier = source.typed_carrier;
        self.carrier = source.carrier.clone();
        self
    }

    pub(in crate::kernel) fn access_provenance(&self) -> (&Address, Option<&Address>) {
        (&self.provenance, self.carrier.opaque_owner())
    }

    /// Retained identity metadata for diagnostic rendering only. Reading this
    /// view performs no inference, normalization, or proof-state traversal.
    pub fn diagnostic_pointer_metadata(&self) -> (&Address, Option<&Address>, bool) {
        (
            &self.provenance,
            self.carrier.owner(),
            self.carrier.is_known(),
        )
    }

    pub fn kind(&self) -> RangeIndexKind {
        self.kind
    }

    /// A bound's bit pattern when it is a signed 32-bit constant. A wide
    /// range answers as a symbolic one does: not constant.
    pub fn constant_start(&self) -> Option<u32> {
        (self.kind == RangeIndexKind::Int32)
            .then(|| self.start_bound.as_const())
            .flatten()
    }

    pub fn constant_end(&self) -> Option<u32> {
        (self.kind == RangeIndexKind::Int32)
            .then(|| self.end_bound.as_const())
            .flatten()
    }

    /// A field may start inside one element of a record range. An element
    /// index alone would drop its displacement.
    pub(in crate::kernel) fn constant_interior_access(
        &self,
        pointer: &Address,
        bytes: u32,
    ) -> Option<bool> {
        if self.element_width() <= 1 || pointer == self.base() {
            return None;
        }
        let offset = self.constant_byte_offset(pointer)?;
        (offset % i128::from(self.element_width()) != 0)
            .then(|| self.covers_bytes(offset, bytes))?
    }

    /// Check both endpoints of a constant access even when a read spans
    /// multiple cells or starts partway through a field.
    pub fn constant_byte_access(&self, pointer: &Address, bytes: u32) -> Option<bool> {
        self.covers_bytes(self.constant_byte_offset(pointer)?, bytes)
    }

    fn constant_byte_offset(&self, pointer: &Address) -> Option<i128> {
        if pointer == self.base() {
            return Some(0);
        }
        let (at, origin) =
            crate::kernel::reasoning::common_base_index_offsets(pointer, self.base())?;
        let (OffsetView::Constant(at), OffsetView::Constant(origin)) = (at.view(), origin.view())
        else {
            return None;
        };
        Some(i128::from(at) - i128::from(origin))
    }

    fn covers_bytes(&self, offset: i128, bytes: u32) -> Option<bool> {
        if bytes == 0 {
            return None;
        }
        let (start, end) = self.constant_byte_bounds()?;
        Some(start <= offset && offset + i128::from(bytes) <= end)
    }

    /// Byte offsets from the range base. Keep multiplication and rebasing
    /// outside machine arithmetic so a wrapped endpoint cannot prove coverage.
    pub(in crate::kernel) fn constant_byte_bounds(&self) -> Option<(i128, i128)> {
        if self.has_holes() {
            return None;
        }
        let (start, end) = super::resource_algebra::constant_relative_byte_endpoints(self);
        Some((start?, end?))
    }

    /// A bound as the signed number it is, when it is a 32-bit constant.
    pub(crate) fn signed_constant_start(&self) -> Option<i64> {
        self.constant_start().map(|bits| i64::from(bits as i32))
    }

    pub(crate) fn signed_constant_end(&self) -> Option<i64> {
        self.constant_end().map(|bits| i64::from(bits as i32))
    }

    /// Whether either bound is not a constant.
    pub(crate) fn has_symbolic_bounds(&self) -> bool {
        match self.kind {
            RangeIndexKind::Int32 => {
                self.start_bound.as_const().is_none() || self.end_bound.as_const().is_none()
            }
            RangeIndexKind::UInt64 => {
                self.start_bound.operand_view().uint64_constant().is_none()
                    || self.end_bound.operand_view().uint64_constant().is_none()
            }
        }
    }

    pub(in crate::kernel) fn ends_at_a_constant(&self) -> bool {
        match self.kind {
            RangeIndexKind::Int32 => self.end_bound.as_const().is_some(),
            RangeIndexKind::UInt64 => self.end_bound.operand_view().uint64_constant().is_some(),
        }
    }

    /// Whether the facts place `pointer` inside this range or at its end, and
    /// it is not written as that end.
    pub(in crate::kernel) fn is_known_around(
        &self,
        pointer: &Address,
        assumptions: &PureFactContext,
    ) -> bool {
        use crate::kernel::assumptions::{index_comparison, wide_index_comparison};
        let wide = self.has_wide_bounds();
        let index = if wide {
            pointer.shared_wide_element_index_from_base(&self.base, self.element_width)
        } else {
            pointer.shared_element_index_from_base_with_width(&self.base, self.element_width)
        };
        index.is_some_and(|index| {
            let at_most = |left, right| {
                let order = if wide {
                    wide_index_comparison(CompareRelation::LessEqual, left, right)
                } else {
                    index_comparison(CompareRelation::LessEqual, left, right)
                };
                assumptions.decide_boolean_operand(order.producer_view()) == Some(true)
            };
            let (start, end) = self.retained_bounds();
            at_most(start.operand_view(), index.operand_view())
                && at_most(index.operand_view(), end.operand_view())
                && self.end_pointer() != *pointer
        })
    }

    pub(in crate::kernel) fn starts_at_base(&self) -> bool {
        let start = self.start_bound.operand_view().written_input_view();
        match self.kind {
            RangeIndexKind::Int32 => start.written_word32() == Some(0),
            RangeIndexKind::UInt64 => start.uint64_constant() == Some(0),
        }
    }

    /// The address of the range's first element, in its own index kind.
    pub fn start_pointer(&self) -> Address {
        if self.starts_at_base() {
            return self.base.clone();
        }
        self.pointer_at_bound(&self.start_bound)
    }

    /// The address one past the range's last element, in its own kind.
    pub(crate) fn end_pointer(&self) -> Address {
        self.pointer_at_bound(&self.end_bound)
    }

    fn pointer_at_bound(&self, bound: &StoredMachineTerm) -> Address {
        range_element_address(
            &self.base,
            bound.operand_view(),
            self.element_width,
            self.kind,
        )
    }

    /// That this range's memory is live in `memory`. An `Int32` range
    /// counts its bytes in 32 bits. A wide one states the wide fact: its
    /// count is the unsigned 64-bit `(end - start) * width`, written by
    /// [`Self::loadable_byte_count`] and read back by
    /// [`wide_loadable_element_count`].
    pub fn loadable_fact(
        &self,
        memory: &SymbolicMemory,
        point: super::program_point::PathLink,
    ) -> Proposition {
        Proposition::memory_loadable(
            memory,
            point,
            self.start_pointer(),
            self.loadable_byte_count(),
            self.kind == RangeIndexKind::UInt64,
        )
    }

    /// Scale the canonical endpoint difference in the range's index type.
    /// A wide count keeps the width on the right so a loadable fact can
    /// recover both operands. Callers establish the span guards separately.
    pub fn loadable_byte_count(&self) -> StoredMachineTerm {
        let wide = self.kind == RangeIndexKind::UInt64;
        let format = self.kind.machine_format();
        let (start, end) = self.retained_bounds();
        let root =
            |view: MachineOperandView<'_>| KernelTerm::retained_machine_operand(format, view);
        let mut left = end.operand_view();
        let mut right = start.operand_view();
        let count = if wide {
            let word = |view: MachineOperandView<'_>| match view.written_leaf()? {
                WrittenMachineLeaf::Literal(MachineIntegerType::UInt64, bits) => Some(bits as u64),
                _ => None,
            };
            let a = word(left);
            let b = word(right);
            if b == Some(0) {
                root(left)
            } else if matches!((left.variable(), right.variable()), (Some(a), Some(b)) if a == b) {
                KernelTerm::machine_word(format, 0)
            } else if let Some((MachineIntegerType::UInt64, MachineBinaryOp::Add, [inner, added])) =
                left.binary()
                && let Some(b) = b
                && word(added) == Some(b)
            {
                root(inner)
            } else if let (Some(a), Some(b)) = (a, b) {
                KernelTerm::machine_word(format, a.wrapping_sub(b).into())
            } else {
                KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Subtract,
                    [root(left), root(right)],
                )
            }
        } else {
            loop {
                if let (Some(a), Some(b)) = (left.written_word32(), right.written_word32()) {
                    break KernelTerm::machine_word(format, a.wrapping_sub(b).into());
                }
                if right.written_word32() == Some(0) {
                    break root(left);
                }
                if crate::kernel::shared_machine_syntax_equal(&root(left), &root(right)) {
                    break KernelTerm::machine_word(format, 0);
                }
                if let (
                    Some((MachineIntegerType::Int32, MachineBinaryOp::Add, [a, x])),
                    Some((MachineIntegerType::Int32, MachineBinaryOp::Add, [b, y])),
                ) = (left.binary(), right.binary())
                    && crate::kernel::shared_machine_syntax_equal(&root(a), &root(b))
                {
                    left = x;
                    right = y;
                    continue;
                }
                break KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Subtract,
                    [root(left), root(right)],
                );
            }
        };
        let result = if self.element_width == 1 {
            count
        } else if !wide && let Some(a) = MachineOperandView::Shared(&count).written_word32() {
            KernelTerm::machine_word(format, a.wrapping_mul(self.element_width).into())
        } else {
            let width = KernelTerm::machine_word(format, self.element_width.into());
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Multiply, [count, width])
        };
        StoredMachineTerm::from_root(result).expect("machine count")
    }

    /// The signed 32-bit bounds in their stored form, or nothing for a wide
    /// range: for a reader that reads their producer views.
    pub(crate) fn int32_stored_bounds(&self) -> Option<[&StoredMachineTerm; 2]> {
        (self.kind == RangeIndexKind::Int32).then(|| self.stored_bounds())
    }

    pub fn stored_bounds(&self) -> [&StoredMachineTerm; 2] {
        [&self.start_bound, &self.end_bound]
    }

    pub(crate) fn map_stored_bounds(
        mut self,
        mut rewrite: impl FnMut(&StoredMachineTerm) -> StoredMachineTerm,
    ) -> Self {
        self.start_bound = rewrite(&self.start_bound);
        self.end_bound = rewrite(&self.end_bound);
        self
    }

    /// Read the index width without requesting either endpoint.
    pub fn has_wide_bounds(&self) -> bool {
        self.kind() == RangeIndexKind::UInt64
    }

    /// Borrow both wide endpoints in their written spelling.
    pub fn wide_bound_operands(&self) -> Option<(MachineOperandView<'_>, MachineOperandView<'_>)> {
        self.has_wide_bounds().then(|| {
            (
                self.start_bound.operand_view(),
                self.end_bound.operand_view(),
            )
        })
    }

    /// A reader of signed 32-bit bounds met a wide range. It was never
    /// taught the wide reading, and answering would misread the bounds, so
    /// it stops.
    #[track_caller]
    fn assert_int32(&self) {
        assert!(
            self.kind == RangeIndexKind::Int32,
            "a signed 32-bit reader was given a wide memory range"
        );
    }

    /// Read the count only for a signed 32-bit byte footprint.
    pub(crate) fn constant_byte_count(&self) -> Option<u32> {
        (self.kind == RangeIndexKind::Int32)
            .then(|| self.loadable_byte_count().as_const())
            .flatten()
    }

    /// Express this signed element range in physical byte coordinates.
    pub(crate) fn byte_normalized(&self) -> Self {
        self.assert_int32();
        Self::from_bound_operands(
            self.start_pointer(),
            StoredMachineTerm::from_root(KernelTerm::int32_literal(0)).expect("byte range zero"),
            self.loadable_byte_count(),
            1,
            RangeIndexKind::Int32,
        )
    }

    pub fn element_width(&self) -> u32 {
        self.element_width
    }

    /// Rebase a range without changing the domain of either endpoint.
    pub fn with_base(&self, base: Address) -> Self {
        Self {
            base,
            ..self.clone()
        }
    }

    /// Whether both name the same bytes by the same terms, whatever pointer
    /// each was formed from.
    pub(in crate::kernel) fn names_same_bytes(&self, other: &Self) -> bool {
        self.base == other.base
            && self.element_width == other.element_width
            && self.kind == other.kind
            && self.start_bound == other.start_bound
            && self.end_bound == other.end_bound
            && self.holes == other.holes
    }

    /// The machine format both bounds are stored at.
    pub(crate) fn bound_format(&self) -> MachineIntegerType {
        self.kind.machine_format()
    }

    /// Rebase the range with bounds at [`Self::bound_format`], keeping
    /// the original element width and discarding holes in the old range.
    pub(crate) fn with_stored_bounds(
        &self,
        base: Address,
        start: StoredMachineTerm,
        end: StoredMachineTerm,
    ) -> Self {
        let format = self.kind.machine_format();
        let bound = |term: StoredMachineTerm| {
            // A signed index reads an unsigned literal's
            // bits as a signed index.
            if format == MachineIntegerType::Int32
                && let Some((MachineIntegerType::UInt32, bits)) =
                    term.operand_view().written_literal_bits()
            {
                StoredMachineTerm::from_root(KernelTerm::written_machine_literal(
                    format,
                    u128::from(bits as u32),
                ))
                .expect("int32 literal")
            } else {
                term
            }
        };
        Self {
            start_bound: bound(start),
            end_bound: bound(end),
            base,
            holes: Default::default(),
            ..self.clone()
        }
    }

    /// The range of cells a guarded universal read can reach.
    ///
    /// `pointer` is a cell read inside `forall v { guard implies ... }`. When
    /// `pointer` is exactly element `v` of some `base`, in the addressing a
    /// range's own [`Self::start_pointer`] uses, and `guard` has conjuncts
    /// bounding `v` to `lo <= v < hi` in the comparison of that addressing's
    /// index kind, the answer is `base[lo..hi]` of that kind. Every value of
    /// `v` the guard admits is then an index of this range, so a view that
    /// covers the range covers every cell the read names. Other conjuncts
    /// only shrink the admitted set. An unsigned 64-bit index needs no lower
    /// conjunct, since `0` bounds it already; a signed one does.
    ///
    /// `base`, `lo` and `hi` must not mention `v`: the range is then one
    /// fixed set, rather than a description that varies with the binder.
    /// Any other shape answers nothing, and the caller keeps its per-cell
    /// check. The work is proportional to the guard and the pointer.
    pub fn guarded_quantified_cells(
        pointer: &Address,
        variable: Variable,
        guard: &Proposition,
        element_width: u32,
    ) -> Option<Self> {
        let is_variable = |term: &crate::kernel::SharedMachineIntegerTerm| {
            term.operand_view().variable() == Some(&variable)
        };
        let (base_offset, scaled) = match pointer.offset.view() {
            OffsetView::Add(base, scaled) => (base.clone(), scaled),
            _ => (AddressOffset::constant(0), &pointer.offset),
        };
        let (kind, index) = match scaled.view() {
            OffsetView::Int32Scaled { index, .. } if is_variable(&index) => {
                (RangeIndexKind::Int32, index)
            }
            OffsetView::Int64Scaled {
                index,
                unsigned: true,
                ..
            } if is_variable(&index) => (RangeIndexKind::UInt64, index),
            _ => return None,
        };
        let base = pointer.with_offset(base_offset);
        let reconstructed = match kind {
            RangeIndexKind::Int32 => base.offset_by_elements(index.operand_view(), element_width),
            RangeIndexKind::UInt64 => {
                base.offset_by_typed_elements(index.operand_view(), element_width, true, true)
            }
        };
        if &reconstructed != pointer {
            return None;
        }
        let zero = KernelTerm::machine_word(MachineIntegerType::UInt64, 0);
        let mut lower = (kind == RangeIndexKind::UInt64).then_some(&zero);
        let mut upper = None;
        let mut pending = vec![guard];
        while let Some(conjunct) = pending.pop() {
            match conjunct {
                Proposition::And(left, right) => {
                    pending.push(left);
                    pending.push(right);
                }
                Proposition::ConditionIs(condition, true) => {
                    // The general comparison view opens raw written word
                    // slots. Read the actual predicate children before
                    // selecting a wide bound's producer.
                    if let Some((BitvectorComparisonOp::Compare(format, relation), operands)) =
                        condition
                            .root()
                            .and_then(KernelTerm::machine_predicate_roots)
                        && format == kind.machine_format()
                    {
                        match (relation, operands) {
                            (CompareRelation::LessEqual, [lo, bound])
                                if MachineOperandView::Shared(bound).variable()
                                    == Some(&variable) =>
                            {
                                lower = Some(lo);
                            }
                            (CompareRelation::LessThan, [bound, hi])
                                if MachineOperandView::Shared(bound).variable()
                                    == Some(&variable) =>
                            {
                                upper = Some(hi);
                            }
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        }
        let bounds = [lower?, upper?];
        let mut mentioned = BTreeSet::new();
        use crate::kernel::reasoning::{
            collect_machine_read_variables, collect_term_bitvector_variables,
        };
        collect_term_bitvector_variables(
            &Term::PointerOffset(StoredPointerOffset::from_written(&base.offset)),
            &mut mentioned,
        );
        let [lower, upper] = bounds.map(|root| {
            if kind == RangeIndexKind::UInt64
                && let Some(read) = root.retained_uint64_read()
            {
                let (point, address, kind) = read.written_read_parts();
                collect_machine_read_variables(point, address, kind, &mut mentioned);
                return StoredMachineTerm::from_uint64_read(read);
            }

            crate::kernel::reasoning::collect_operand_bitvector_variables(
                MachineOperandView::Shared(root),
                &mut mentioned,
            );
            StoredMachineTerm::new(kind.machine_format(), root.clone())
        });
        (!mentioned.contains(&variable))
            .then(|| Self::from_bound_operands(base, lower, upper, element_width, kind))
    }

    /// The bytes an access of `extent` at `pointer` reaches: a byte count,
    /// or a whole object of abstract type ([`Self::access`]).
    pub(crate) fn of_access(pointer: &Address, extent: super::AccessExtent) -> Self {
        match extent {
            super::AccessExtent::Bytes(bytes) => Self::new_with_element_width(
                pointer.clone(),
                &KernelTerm::int32_literal(0),
                &KernelTerm::int32_literal(1),
                bytes,
            ),
            super::AccessExtent::Object(parameter) => {
                Self::access(pointer.clone(), ProgramType::Parameter(parameter))
            }
        }
    }

    /// The bytes an access of a value of `program_type` at `pointer`
    /// reaches: one element of the type's width, or, for a value of an
    /// abstract type, its whole object, `[pointer, pointer + sizeof(T))`,
    /// whose size is the type's and no number Click knows.
    pub(crate) fn access(pointer: Address, program_type: ProgramType) -> Self {
        match program_type {
            ProgramType::Parameter(parameter) if parameter.has_abstract_size() => {
                let start = StoredMachineTerm::from_root(KernelTerm::machine_word(
                    MachineIntegerType::UInt64,
                    0,
                ))
                .expect("uint64 range start");
                let end = StoredMachineTerm::from_root(KernelTerm::machine_word_call(
                    MachineIntegerType::UInt64,
                    parameter.size_call_name(),
                    Vec::new(),
                ))
                .expect("uint64 sizeof range end");
                Self::from_bound_operands(pointer, start, end, 1, RangeIndexKind::UInt64)
            }
            other => Self::new_with_element_width(
                pointer,
                &KernelTerm::int32_literal(0),
                &KernelTerm::int32_literal(1),
                other.byte_width(),
            ),
        }
    }

    /// The bytes of a whole object of `size` at `pointer`: `[0, size)` bytes,
    /// or for a symbolic layout `[0, sizeof(S))`, the range a value of the
    /// struct held whole reaches.
    pub fn object(pointer: Address, size: super::LayoutSize) -> Self {
        match size {
            super::LayoutSize::Bytes(bytes) => Self::new_with_element_width(
                pointer,
                &KernelTerm::int32_literal(0),
                &KernelTerm::int32_literal(bytes),
                1,
            ),
            super::LayoutSize::Of(layout) => {
                Self::access(pointer, ProgramType::Parameter(layout.value_type()))
            }
        }
    }

    /// [`Self::access`] through the pointer value `value`, keeping its
    /// origin as a typed clause's range does.
    pub fn access_through(value: &Pointer, program_type: ProgramType) -> Self {
        Self::access(value.address().clone(), program_type).with_pointer_carrier(value)
    }

    /// The width of the one element this range is, when it is one element
    /// of a known width at its base: not an object of abstract size.
    pub fn single_element_width(&self) -> Option<u32> {
        (self.constant_start() == Some(0) && self.constant_end() == Some(1))
            .then_some(self.element_width)
    }

    /// A range whose bounds are unsigned 64-bit element indices.
    /// Observe both bound producers as unsigned 64-bit indices.
    pub(crate) fn new_wide(
        base: Address,
        start: &KernelTerm,
        end: &KernelTerm,
        element_width: u32,
    ) -> Self {
        Self::from_bound_operands(
            base,
            StoredMachineTerm::new(MachineIntegerType::UInt64, start.clone()),
            StoredMachineTerm::new(MachineIntegerType::UInt64, end.clone()),
            element_width,
            RangeIndexKind::UInt64,
        )
    }

    pub fn base(&self) -> &Address {
        &self.base
    }

    /// Borrow the signed 32-bit start bound from the stored producer.
    #[track_caller]
    pub fn start_operand(&self) -> MachineOperandView<'_> {
        self.assert_int32();
        self.start_bound.operand_view()
    }

    /// Borrow the signed 32-bit end bound from the stored producer.
    #[track_caller]
    pub fn end_operand(&self) -> MachineOperandView<'_> {
        self.assert_int32();
        self.end_bound.operand_view()
    }

    /// The write set of memory no clause names: the largest valid span at
    /// an unconstrained symbolic address.
    ///
    /// A resource footprint that reaches memory the kernel cannot spell -- a
    /// recursive body's nodes past the arguments, an existential witness's
    /// object -- covers every block reachable from its arguments, and those
    /// blocks are unknown. A symbolic block is never proven distinct from
    /// any block ([`super::AddressBase::proven_distinct`]), no fact mentions
    /// this reserved identity, so nothing places its base, and the range is
    /// not empty, so no separation rule can place a cell outside it: every
    /// havoc, effect summary and transport that reads the write set treats
    /// it as covering all memory, except where a rule that does not consult
    /// the write set at all (the caller's residual ownership, the function's
    /// withheld ownership at a loop) keeps a cell. Consumers that ask the
    /// opposite, positive question -- does the write set *cover* an access --
    /// answer it through [`Self::is_unnamed_footprint`].
    pub(crate) fn unnamed_footprint() -> Self {
        Self::new_with_element_width(
            Address::new(
                super::AddressBase::Symbolic(UNNAMED_FOOTPRINT_BLOCK),
                super::AddressOffset::constant(0),
            ),
            &KernelTerm::int32_literal(0),
            // The largest signed endpoint keeps every valid-span guard true.
            &KernelTerm::int32_literal(i32::MAX as u32),
            1,
        )
    }

    /// Whether this is [`Self::unnamed_footprint`].
    pub(crate) fn is_unnamed_footprint(&self) -> bool {
        is_unnamed_footprint_base(&self.base)
    }
}

/// Whether a range or segment based at `base` is
/// [`MemoryRange::unnamed_footprint`]: the reserved block is spelled nowhere
/// else.
pub(crate) fn is_unnamed_footprint_base(base: &Address) -> bool {
    base.base == super::AddressBase::Symbolic(UNNAMED_FOOTPRINT_BLOCK)
}

/// The reserved symbolic block of [`MemoryRange::unnamed_footprint`]. It is
/// never allocated to a program value, so no fact constrains it.
pub(crate) const UNNAMED_FOOTPRINT_BLOCK: super::Variable = super::Variable(u64::MAX - 0x666f_6f74);

/// The endpoint subtraction used in stated range guards. Cancel only the
/// common left addend of two sums, as in the written range constructor.
fn canonical_span_difference<'a>(
    mut end: MachineOperandView<'a>,
    mut start: MachineOperandView<'a>,
) -> KernelTerm {
    use MachineIntegerType::Int32;
    loop {
        if let (Some(a), Some(b)) = (end.written_word32(), start.written_word32()) {
            return KernelTerm::int32_literal(a.wrapping_sub(b));
        }
        if start.written_word32_bits() == Some(0) {
            return KernelTerm::retained_machine_operand(Int32, end);
        }
        if crate::kernel::machine_operand_syntax_cmp(end, start).is_eq() {
            return KernelTerm::int32_literal(0);
        }
        if let (
            Some((Int32, MachineBinaryOp::Add, [a, x])),
            Some((Int32, MachineBinaryOp::Add, [b, y])),
        ) = (end.binary(), start.binary())
            && crate::kernel::machine_operand_syntax_cmp(a, b).is_eq()
        {
            (end, start) = (x, y);
            continue;
        }
        return KernelTerm::machine_binary_shared(
            Int32,
            MachineBinaryOp::Subtract,
            [end, start].map(|part| KernelTerm::retained_machine_operand(Int32, part)),
        );
    }
}

/// The largest element count a range of `element_width`-byte elements may have
/// and still name a valid 32-bit byte span. This is the bound the `fits`
/// guard below states, and the one definition of it: a rule that needs the
/// same bound reads it here rather than recomputing the division.
pub(crate) fn memory_range_element_count_limit(element_width: u32) -> u32 {
    assert!(element_width > 0, "memory element width must be positive");
    u32::MAX / element_width
}

/// A range's element count as a term: the same difference
/// [`MemoryRange::loadable_byte_count`] scales, before multiplying by the width.
pub(in crate::kernel) fn memory_range_element_count_view(range: &MemoryRange) -> KernelTerm {
    canonical_span_difference(range.end_operand(), range.start_operand())
}

/// Whether that limit constrains a nonnegative `int32` element count at all.
/// For one- and two-byte elements it does not: `i32::MAX` elements of two
/// bytes still fit a `u32` byte span, so nonnegativity is the whole
/// condition and a second guard would be a fact every count already has.
pub(crate) fn element_count_limit_constrains_int32(element_width: u32) -> bool {
    memory_range_element_count_limit(element_width) < i32::MAX as u32
}

/// The valid-byte-span condition written over a range's element count, in
/// the spelling a proof can state.
///
/// This is [`memory_range_byte_count_guard_views`] for a caller that holds the
/// count rather than the two endpoints, and it is the same condition. Over a
/// count the unsigned `fits` comparison becomes a signed one, because
/// `0 <= count` already pins the count below `2^31` and the limit is itself
/// below `2^31` for every element width past two bytes; over two endpoints it
/// cannot, since `a <= b` signed leaves `b - a` free to wrap and that is the
/// hazard the unsigned form exists for.
///
/// Click's surface has no unsigned comparison, so this is also the only form
/// of the condition a user can write down, and the form every diagnostic about
/// a missing span should print.
pub(in crate::kernel) fn memory_range_element_count_guard_views(
    count: MachineOperandView<'_>,
    element_width: u32,
) -> Vec<Proposition> {
    assert!(element_width > 0, "memory element width must be positive");
    let bound = |a, b| {
        Proposition::condition_is(
            StoredConditionTerm::machine_compare_views(
                MachineIntegerType::Int32,
                CompareRelation::LessEqual,
                [a, b],
            ),
            true,
        )
    };
    let zero = KernelTerm::int32_literal(0);
    let mut guards = vec![bound(MachineOperandView::Shared(&zero), count)];
    if element_count_limit_constrains_int32(element_width) {
        let limit = KernelTerm::int32_literal(memory_range_element_count_limit(element_width));
        guards.push(bound(count, MachineOperandView::Shared(&limit)));
    }
    guards
}

/// Whether a logical element range is usable as a 32-bit physical byte
/// span, and what it takes.
///
/// Constant endpoints are decided here. Symbolic ones carry the two side
/// conditions a caller must establish. One definition, so a constant range and
/// a symbolic one cannot disagree about what fits.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum MemoryRangeSpan {
    /// Constant endpoints forming a forward range that fits: nothing to prove.
    ConstantValid,
    /// Constant endpoints that do not. `element_count` is the true difference
    /// `end - start` in `i64`, which is negative for a reversed range, and
    /// `byte_limit` is the largest byte span a `u32` count can name.
    ConstantInvalid { element_count: i64, byte_limit: u32 },
    /// Symbolic endpoints: these propositions are the side conditions.
    Guards(Vec<Proposition>),
}

/// The side conditions needed before a logical element range can be used as
/// a 32-bit physical byte span. Ranges must be forward and fit in `u32`
/// bytes after scaling by their element width.
pub(in crate::kernel) fn memory_range_byte_count_span_views(
    start: MachineOperandView<'_>,
    end: MachineOperandView<'_>,
    element_width: u32,
) -> MemoryRangeSpan {
    assert!(element_width > 0, "memory element width must be positive");
    if let (Some(start), Some(end)) = (start.word32_constant(), end.word32_constant()) {
        // The endpoints are `int32` values held as `u32` bits. Take their true
        // difference in `i64`: subtracting the bit patterns underflows for a
        // negative start, which panicked here in debug and wrapped silently in
        // release, admitting a range that does not fit as a valid span. The
        // bound below is the same one the symbolic `fits` guard states, since
        // `count <= u32::MAX / w` and `count * w <= u32::MAX` agree on
        // nonnegative integers.
        let element_count = i64::from(end as i32) - i64::from(start as i32);
        let byte_count = element_count.saturating_mul(i64::from(element_width));
        if element_count >= 0 && byte_count <= i64::from(u32::MAX) {
            return MemoryRangeSpan::ConstantValid;
        }
        return MemoryRangeSpan::ConstantInvalid {
            element_count,
            byte_limit: u32::MAX,
        };
    }
    let forward = StoredConditionTerm::machine_compare_views(
        MachineIntegerType::Int32,
        CompareRelation::LessEqual,
        [start, end],
    );
    // The count is the `int32` difference of the endpoints; `fits` reads
    // its bits as a `uint32` count, which is σ of it. Given `start <= end`
    // the true difference lies in `[0, 2^32)`, and σ of the wrapped `int32`
    // difference is exactly it, so the unsigned comparison is the condition;
    // the count's own `int32` order is not (it wraps past `2^31 - 1`, which
    // the one-byte limit exceeds).
    let element_count = canonical_span_difference(end, start);
    let unsigned = element_count
        .checking_legacy_machine_conversion(MachineIntegerType::Int32, MachineIntegerType::UInt32);
    let limit = KernelTerm::int32_literal(memory_range_element_count_limit(element_width));
    let fits = StoredConditionTerm::machine_compare_views(
        MachineIntegerType::UInt32,
        CompareRelation::LessEqual,
        [
            MachineOperandView::Shared(&unsigned),
            MachineOperandView::Shared(&limit),
        ],
    );
    MemoryRangeSpan::Guards(vec![
        Proposition::condition_is(forward, true),
        Proposition::condition_is(fits, true),
    ])
}

/// The element width a byte span was scaled by, when it is a product with a
/// positive constant factor. A segment `p[x..y]` of `w`-byte elements lowers
/// its span to `(y - x) * w`, so recovering `w` is what lets a span be
/// read back at element granularity. The inverse of
/// [`MemoryRange::loadable_byte_count`]. This inspects the written product
/// without simplifying it or consulting facts.
pub(crate) fn scaled_span_element_width(bytes: MachineOperandView<'_>) -> Option<u32> {
    let Some((MachineIntegerType::Int32, MachineBinaryOp::Multiply, [left, right])) =
        bytes.binary()
    else {
        return None;
    };
    [left, right].into_iter().find_map(|literal_word| {
        let width = constant_u32(literal_word.written_word32_bits()?);
        (width > 0).then_some(width)
    })
}

/// The element width a stated range's byte count was lowered with, when the
/// count reads as a range at all.
///
/// A range of `w`-byte elements lowers its span to `(y - x) * w`, except
/// that a range of one-byte elements keeps it unscaled: `a[0..n]` over `uint8`
/// is `n` bytes itself. So a scaled count gives its factor, and a symbolic
/// unscaled one is a byte range. A constant count is neither: a cell's width
/// or a constant range's size is already a true count of bytes, and its
/// validity is decided where it was lowered.
fn stated_span_element_width(bytes: MachineOperandView<'_>) -> Option<u32> {
    scaled_span_element_width(bytes).or_else(|| bytes.word32_constant().is_none().then_some(1))
}

/// The byte-count guards a stated range-loadable proposition carries.
///
/// A surface `loadable(p[a..b])` means two things at once: that `a..b` is a
/// valid byte span, and that those bytes are loadable. The kernel
/// proposition holds only the second, as the byte count `(b - a) * w`, so the
/// first has to travel beside it. Recovering it from the lowered proposition
/// keeps one definition for both directions of that meaning: wherever such a
/// proposition is assumed these are available with it, and wherever it is a
/// premise a proof must supply these are owed with it. Deriving them here,
/// from the proposition alone, is what makes the two sides agree without a
/// per-site rule about where the proposition came from.
///
/// The guards are stated over the span's element count, which is the form
/// the loadability rules read it back in and the form a proof can write: for
/// `p[a..b]` the count term is `b - a`, so `0 <= b - a` and
/// `b - a <= u32::MAX / w` are the two facts, and for `p[0..n]` they are over
/// `n` itself.
///
/// Conjunctions are walked, because a `requires` clause is written as one.
/// A quantifier or an implication is not: a guard over a bound variable is not
/// a fact about anything the surrounding scope can state. A byte range carries
/// its guards like a wider one, over its unscaled count; a constant byte count
/// carries nothing (see [`stated_span_element_width`]).
pub fn stated_loadable_span_guards(proposition: &Proposition) -> Vec<Proposition> {
    let mut guards = Vec::new();
    collect_stated_loadable_span_guards(proposition, &mut guards, false);
    guards
}

/// [`stated_loadable_span_guards`] in every spelling of the same condition.
///
/// Contract and resource lowering states a stated range's guards over the
/// range's two endpoints, where the `fits` half has to be an unsigned
/// comparison; the element-count form above states the same condition in the
/// signed spelling a proof can write. A consumer asking "is this condition
/// available here" has to accept either, because which one is present depends
/// on the lowering that installed the range, not on what the range means. A
/// consumer asking a proof to *establish* the condition asks for the count
/// form only, since that is the one the surface can spell.
pub fn stated_loadable_span_guard_spellings(proposition: &Proposition) -> Vec<Proposition> {
    let mut guards = Vec::new();
    collect_stated_loadable_span_guards(proposition, &mut guards, true);
    guards
}

fn collect_stated_loadable_span_guards(
    proposition: &Proposition,
    guards: &mut Vec<Proposition>,
    every_spelling: bool,
) {
    match proposition {
        Proposition::And(left, right) => {
            collect_stated_loadable_span_guards(left, guards, every_spelling);
            collect_stated_loadable_span_guards(right, guards, every_spelling);
        }
        // A wide range's object-size guard, in the element form its contract
        // states. Past one-byte elements the count is a product modulo 2^64,
        // so the guard is what makes it exact, and a proof owes it. A byte
        // count is exact as written, and only a citation asks for its guard.
        Proposition::MemoryLoadable {
            bytes, wide: true, ..
        } => {
            let bytes = bytes.operand_view();
            let (elements, width) = match bytes.binary() {
                Some((
                    MachineIntegerType::UInt64,
                    MachineBinaryOp::Multiply,
                    [elements, width],
                )) => {
                    match crate::kernel::written_uint64_constant(width)
                        .and_then(|width| u32::try_from(width).ok())
                    {
                        Some(width) if width > 1 => (elements, width),
                        _ => return,
                    }
                }
                _ => (bytes, 1),
            };
            let limit = i64::MAX as u64 / u64::from(width);
            let fits = crate::kernel::written_uint64_constant(elements)
                .is_some_and(|elements| elements <= limit);
            if !every_spelling && (width == 1 || fits) {
                return;
            }
            let limit = KernelTerm::machine_word(MachineIntegerType::UInt64, limit.into());
            let guard = Proposition::condition_is(
                StoredConditionTerm::written_unsigned_word64_order_views(
                    CompareRelation::LessEqual,
                    elements,
                    MachineOperandView::Shared(&limit),
                ),
                true,
            );
            if !guards.contains(&guard) {
                guards.push(guard);
            }
        }
        Proposition::MemoryLoadable { bytes, .. } => {
            let bytes = bytes.operand_view();
            let Some(element_width) = stated_span_element_width(bytes) else {
                return;
            };
            let Some(element_count) =
                crate::kernel::reasoning::element_count_from_byte_operand(bytes, element_width)
            else {
                return;
            };
            let count = MachineOperandView::Shared(&element_count);
            let endpoints = if every_spelling {
                memory_range_byte_count_guard_views(
                    MachineOperandView::Shared(&KernelTerm::int32_literal(0)),
                    count,
                    element_width,
                )
            } else {
                Vec::new()
            };
            for guard in memory_range_element_count_guard_views(count, element_width)
                .into_iter()
                .chain(endpoints)
            {
                if !guards.contains(&guard) {
                    guards.push(guard);
                }
            }
        }
        _ => {}
    }
}

/// Public range bounds in signed arithmetic. Two-byte and wider elements
/// have a maximum count no larger than `i32::MAX`, so their unsigned byte
/// bound is equivalent to these signed count guards plus forward endpoints.
/// Byte ranges can span more than `i32::MAX` elements and retain the exact
/// endpoint form instead.
pub(crate) fn memory_range_span_guards(range: &MemoryRange) -> Vec<Proposition> {
    if let Some(guards) = wide_memory_range_span_guards(range) {
        return guards;
    }
    let (start, end) = (range.start_operand(), range.end_operand());
    match memory_range_byte_count_span_views(start, end, range.element_width()) {
        MemoryRangeSpan::ConstantValid => Vec::new(),
        MemoryRangeSpan::ConstantInvalid { .. } => vec![Proposition::condition_is(
            crate::kernel::StoredConditionTerm::constant(false),
            true,
        )],
        MemoryRangeSpan::Guards(guards) if range.element_width() == 1 => guards,
        MemoryRangeSpan::Guards(_) => {
            let mut guards = vec![Proposition::condition_is(
                StoredConditionTerm::machine_compare_views(
                    MachineIntegerType::Int32,
                    CompareRelation::LessEqual,
                    [start, end],
                ),
                true,
            )];
            let count = canonical_span_difference(end, start);
            for guard in memory_range_element_count_guard_views(
                MachineOperandView::Shared(&count),
                range.element_width(),
            ) {
                if !guards.contains(&guard) {
                    guards.push(guard);
                }
            }
            guards
        }
    }
}

impl ExecutionValue {
    // A pointer-sized integer contributes the word it carries to a numeric range.
    fn range_numeric_value(self) -> Self {
        let input = match &self {
            Self::Native(value) => Some(value),
            Self::Shared(root) => match root.written_argument() {
                Some(crate::kernel::program_argument!(value)) => Some(value),
                _ => None,
            },
        };
        match input {
            Some(value @ ProgramValue::PointerInteger(_)) => value.numeric_value().clone().into(),
            _ => self,
        }
    }

    fn signed_range_constant(&self) -> Option<i64> {
        let (format, operand) = self.written_machine()?;
        let word = operand.written_input_view();
        match format {
            MachineIntegerType::Int32 => Some(i64::from(word.written_word32()? as i32)),
            MachineIntegerType::Int64 => match word.written_leaf()? {
                WrittenMachineLeaf::Literal(MachineIntegerType::Int64, bits) => {
                    Some(bits as u64 as i64)
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn narrow_range_bits(&self) -> Option<i32> {
        let (format, word) = self.written_machine()?;
        if format == MachineIntegerType::UInt64 {
            i32::try_from(word.written_input_view().uint64_constant()?).ok()
        } else {
            i32::try_from(self.signed_range_constant()?).ok()
        }
    }

    pub fn narrow_range_index(self) -> Option<Self> {
        if matches!(self.written_machine(), Some((MachineIntegerType::Int32, _))) {
            return Some(self);
        }
        let bits = self.range_numeric_value().narrow_range_bits()?;
        Some(KernelTerm::machine_word(MachineIntegerType::Int32, u128::from(bits as u32)).into())
    }

    fn wide_range_word(self) -> Option<Self> {
        use MachineIntegerType as T;
        let (source, operand) = self.written_machine()?;
        let encoding = match source {
            T::UInt64 => return Some(self),
            T::Int32 => MachineCastSpelling::UInt64FromInt32,
            // An unsigned 32-bit bound zero-extends: every value is kept.
            T::UInt32 => MachineCastSpelling::UInt64From32,
            T::Int64 => MachineCastSpelling::UInt64FromInt64,
            _ => return None,
        };
        if let Some(value) = self.signed_range_constant() {
            return Some(KernelTerm::machine_word(T::UInt64, u128::from(value as u64)).into());
        }
        let input = match self.shared() {
            Some(root) => root.clone(),
            None if let Some(leaf) = operand.written_leaf() => {
                KernelTerm::from_written_leaf(source, leaf)?
            }
            None => KernelTerm::retained_machine_operand(source, operand),
        };
        Some(KernelTerm::machine_cast_shared(encoding, source, T::UInt64, input).into())
    }
}

/// The address of element `word` of `base`, built as a range of `kind`
/// builds its bound pointers: the base's offset plus the index scaled by
/// the element width, a constant when the index is one.
pub fn range_element_address(
    base: &Address,
    word: MachineOperandView<'_>,
    element_width: u32,
    kind: RangeIndexKind,
) -> Address {
    let MachineOperandView::Shared(root) = word;
    let width = i64::from(element_width);
    let displacement = match kind {
        RangeIndexKind::Int32 => {
            if let Some(value) = word.written_word32().or_else(|| word.word32_constant()) {
                AddressOffset::constant(i64::from(value as i32) * width)
            } else {
                AddressOffset::int32_scaled(
                    super::SharedAddressOffset::exact_index(
                        &root.with_machine_observation_type(MachineIntegerType::Int32),
                    ),
                    width,
                )
            }
        }
        RangeIndexKind::UInt64 => {
            if let Some(bytes) = word
                .uint64_constant()
                .and_then(|value| i64::try_from(value).ok())
                .and_then(|value| value.checked_mul(width))
            {
                AddressOffset::constant(bytes)
            } else {
                // The address carrier is int64. Its unsigned flag keeps the complete index.
                AddressOffset::int64_scaled(
                    super::SharedAddressOffset::exact_index(
                        &root.with_machine_observation_type(MachineIntegerType::Int64),
                    ),
                    width,
                    true,
                )
            }
        }
    };
    base.with_offset(AddressOffset::add(base.offset.clone(), displacement))
}

/// The element count of a wide liveness fact's byte count, for elements of
/// `width` bytes; nothing when the count was not written for that width.
pub(crate) fn wide_loadable_element_count(
    bytes: MachineOperandView<'_>,
    width: u32,
) -> Option<MachineOperandView<'_>> {
    if width == 1 {
        return Some(bytes);
    }
    match bytes.binary() {
        Some((MachineIntegerType::UInt64, MachineBinaryOp::Multiply, [elements, by]))
            if by.uint64_constant() == Some(u64::from(width)) =>
        {
            Some(elements)
        }
        _ => None,
    }
}

/// What a wide range's bounds must satisfy to denote memory: they are in
/// order, and the range ends within the largest object there can be,
/// `isize::MAX` bytes. The second is what makes every element offset inside
/// the range an exact byte offset. A contract that holds the range on entry
/// is given both, as it is given the 32-bit guards of an `Int32` range; a
/// caller supplying the range proves them.
fn wide_memory_range_span_guards(range: &MemoryRange) -> Option<Vec<Proposition>> {
    if range.kind() != RangeIndexKind::UInt64 {
        return None;
    }
    let (start, end) = range.retained_bounds();
    Some(vec![
        Proposition::condition_is(
            StoredConditionTerm::unsigned_word64_order_views(
                CompareRelation::LessEqual,
                start.operand_view(),
                end.operand_view(),
            ),
            true,
        ),
        Proposition::condition_is(wide_memory_range_end_is_in_an_object(range), true),
    ])
}

/// The second guard of a wide range: its end lies within the largest object
/// there can be, counted in the range's elements.
pub(in crate::kernel) fn wide_memory_range_end_is_in_an_object(
    range: &MemoryRange,
) -> StoredConditionTerm {
    let limit = KernelTerm::machine_word(
        MachineIntegerType::UInt64,
        (i64::MAX as u64 / u64::from(range.element_width())).into(),
    );
    StoredConditionTerm::unsigned_word64_order_views(
        CompareRelation::LessEqual,
        range.retained_bounds().1.operand_view(),
        MachineOperandView::Shared(&limit),
    )
}

/// Equivalent forms retained with an actual held range. The original endpoint
/// form serves memory reasoning; the signed form is available to proof text.
pub fn memory_range_span_guard_spellings(range: &MemoryRange) -> Vec<Proposition> {
    if let Some(guards) = wide_memory_range_span_guards(range) {
        return guards;
    }
    let mut guards = memory_range_byte_count_guard_views(
        range.start_operand(),
        range.end_operand(),
        range.element_width(),
    );
    for guard in memory_range_span_guards(range) {
        if !guards.contains(&guard) {
            guards.push(guard);
        }
    }
    guards
}

/// Intrinsic bounds of a resource footprint whose admission was established.
/// A merely stated viewability/separation condition grants no domain evidence.
pub fn admitted_memory_range_span_facts(range: &MemoryRange) -> Vec<Proposition> {
    let mut guards = memory_range_span_guard_spellings(range);
    guards.extend(range.formation_coverage.iter().cloned());
    if range.typed_carrier
        && let Some(coverage) = range.pointer_carrier().opaque_coverage_fact(range)
    {
        guards.push(coverage);
    }
    guards
}

/// Flatten the guard list from [`memory_range_byte_count_span_views`].
/// An invalid constant range produces an impossible guard.
pub(in crate::kernel) fn memory_range_byte_count_guard_views(
    start: MachineOperandView<'_>,
    end: MachineOperandView<'_>,
    element_width: u32,
) -> Vec<Proposition> {
    match memory_range_byte_count_span_views(start, end, element_width) {
        MemoryRangeSpan::ConstantValid => Vec::new(),
        MemoryRangeSpan::ConstantInvalid { .. } => vec![Proposition::condition_is(
            crate::kernel::StoredConditionTerm::constant(false),
            true,
        )],
        MemoryRangeSpan::Guards(guards) => guards,
    }
}

impl FunctionSpecification {
    pub fn new(
        state: ExecutionState,
        arguments: Vec<ProgramExpression>,
        requires: Vec<Proposition>,
        outcome: FunctionOutcome,
    ) -> Self {
        Self {
            state,
            arguments: arguments.into(),
            requires: requires.into(),
            outcome,
        }
    }

    pub fn state(&self) -> &ExecutionState {
        &self.state
    }

    pub fn arguments(&self) -> &[ProgramExpression] {
        &self.arguments
    }

    pub fn requires(&self) -> &[Proposition] {
        &self.requires
    }

    pub fn outcome(&self) -> &FunctionOutcome {
        &self.outcome
    }
}

impl FunctionContract {
    const PREDICATE_PREFIX: &'static str = "__click_function_contract::";

    pub fn with_proof_parameters(mut self, parameters: Vec<ResourceSpec>) -> Self {
        self.interface = self.interface.with_proof_parameters(parameters);
        self
    }

    pub fn new(name: impl Into<String>, function: ProgramFunction) -> Option<Self> {
        if !function.verified_direct_contract_supported() {
            return None;
        }
        let name = name.into();
        Self::from_interface_with_callee_name(
            name,
            function.name().to_string(),
            function.contract_interface().clone(),
        )
    }

    fn from_interface_with_callee_name(
        name: String,
        callee_name: String,
        interface: FunctionContractInterface,
    ) -> Option<Self> {
        // A throwing interface is supported when its exceptional channel is
        // the checked scalar one with pure clauses.
        (interface.verified_direct_contract_supported()
            && (interface.exceptional_signature() == ExceptionalSignature::None
                || (interface.exceptional_signature() == ExceptionalSignature::Int32
                    && interface.resource_requires().is_empty()
                    && interface.resource_ensures().is_empty()
                    && interface.contract_mutable().is_empty()))
            && interface.aggregate_return_mode() == AggregateReturnMode::Copy
            && interface.construction_parameter().is_none()
            && interface.resource_constructors().is_empty()
            && !name.is_empty())
        .then_some(Self {
            closure: false,
            name,
            callee_name,
            interface,
            value_arguments: Vec::new(),
        })
    }

    /// This contract with its last `count` parameters as value parameters.
    pub fn with_value_parameters(mut self, count: usize) -> Option<Self> {
        self.interface = self.interface.with_trailing_value_parameters(count)?;
        Some(self)
    }

    /// The contract of a function whose first `count` parameters are values
    /// fixed when its function value is made, as a closure's captures are.
    pub fn with_leading_value_parameters(mut self, count: usize) -> Option<Self> {
        self.interface = self.interface.with_leading_value_parameters(count)?;
        Some(self)
    }

    pub fn for_closure(function: ProgramFunction, captures: usize) -> Option<Self> {
        let mut contract = Self::new(function.name().to_owned(), function)?
            .with_leading_value_parameters(captures)?;
        contract.closure = true;
        Some(contract)
    }

    /// This contract as a fact attaching it to a function value found it:
    /// its value parameters fixed to `values`. `None` when the values do not
    /// have the parameters' number and types.
    pub(crate) fn instantiated(
        &self,
        values: &[impl crate::kernel::functions::ContractArgumentValue],
    ) -> Option<Self> {
        let parameters = self.interface.value_parameters();
        if values.len() != parameters.len() {
            return None;
        }
        let value_arguments = values
            .iter()
            .zip(parameters)
            .map(|(value, parameter)| {
                let value = value.execution_value();
                (value.program_type() == parameter.program_type()).then(|| value.into())
            })
            .collect::<Option<Vec<_>>>()?;
        let mut instantiated = self.clone();
        instantiated.value_arguments = value_arguments;
        Some(instantiated)
    }

    pub(crate) fn value_arguments(&self) -> &[StoredProgramValue] {
        &self.value_arguments
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub(crate) fn callee_name(&self) -> &str {
        &self.callee_name
    }

    pub fn function_pointer_type(&self) -> ProgramType {
        self.interface().function_pointer_type()
    }

    pub fn predicate_name(&self) -> String {
        Self::predicate_name_for(&self.name)
    }

    pub fn predicate_name_for(name: &str) -> String {
        format!("{}{name}", Self::PREDICATE_PREFIX)
    }

    pub fn surface_name_from_predicate(name: &str) -> Option<&str> {
        name.strip_prefix(Self::PREDICATE_PREFIX)
    }

    pub(crate) fn proof_parameters(&self) -> &[ResourceSpec] {
        self.interface.proof_parameters()
    }

    /// First-slice formation rule: a concrete target must expose exactly the
    /// same normalized interface. Behavioral refinement is intentionally a
    /// later rule; exact equality is restrictive but sound.
    pub(crate) fn exactly_matches(&self, function: &ProgramFunction) -> bool {
        self.proof_parameters().is_empty()
            && self
                .interface
                .exactly_matches(function.contract_interface())
    }

    /// Checks the portion of a callback interface that behavioral refinement
    /// does not vary. Parameter names are binders, but their types, layouts,
    /// and qualifiers remain part of the signature. Whether a mutable frame
    /// was certified by an explicit effect claim or inferred from resource
    /// ownership is proof metadata, not part of the behavioral interface.
    pub(crate) fn has_compatible_signature_and_resource_vocabulary(
        &self,
        function: &ProgramFunction,
    ) -> bool {
        self.interface
            .has_compatible_signature_and_resource_vocabulary(function.contract_interface())
    }

    /// The same interface check without the proof-parameter restriction.
    ///
    /// Automatic concrete-pointer formation may cross a proof-parameter
    /// contract, but only after it has separately established that the
    /// binding between the two declarations is forced. The explicit
    /// `reveal(Name(callback))` route keeps refusing proof parameters: its proof block
    /// has no way to introduce the instances.
    pub(crate) fn has_compatible_signature_and_composite_vocabulary(
        &self,
        function: &ProgramFunction,
    ) -> bool {
        self.interface
            .has_compatible_signature_and_composite_vocabulary(function.contract_interface())
    }

    /// Opaque predicate identities may be compared definitionally only when
    /// an explicit refinement proof names the definitions it unfolds.
    pub(crate) fn has_same_predicate_unfoldings(&self, function: &ProgramFunction) -> bool {
        self.interface
            .has_same_predicate_unfoldings(function.contract_interface())
    }

    /// The body-independent interface selected by this nominal contract.
    pub fn interface(&self) -> &FunctionContractInterface {
        &self.interface
    }
}

impl ExecutionEnvironment {
    pub fn with_thread_runtime(
        mut self,
        binding: Option<crate::kernel::thread_runtime::ThreadRuntimeBinding>,
    ) -> Self {
        self.thread_runtime = binding;
        self
    }

    pub fn with_modeled_mutex_definitions(
        mut self,
        definitions: BTreeMap<String, CompositeResourceDefinition>,
    ) -> Self {
        self.modeled_mutex_definition_list = definitions.values().cloned().collect();
        self.modeled_mutex_definitions = std::sync::Arc::new(definitions);
        self
    }

    /// Installs the selected target's byte order. The default is
    /// [`ByteOrder::Little`], the order of every selectable target.
    pub fn with_byte_order(mut self, byte_order: ByteOrder) -> Self {
        self.byte_order = byte_order;
        self
    }

    pub(crate) fn byte_order_fact(&self) -> Proposition {
        let fact = Proposition::Predicate {
            name: LITTLE_ENDIAN_PREDICATE_NAME.into(),
            arguments: vec![],
        };
        match self.byte_order {
            ByteOrder::Little => fact,
            ByteOrder::Big => Proposition::Not(Box::new(fact)),
        }
    }

    pub fn byte_order(&self) -> ByteOrder {
        self.byte_order
    }

    /// Selects a call rule for one proof-local statement transition. All
    /// project tables and their variable index remain shared.
    pub fn with_selected_call_contract(mut self, name: &str) -> Self {
        self.selected_call_contract = Some(std::sync::Arc::from(name));
        self.selected_call_resource_arguments = None;
        self
    }

    pub fn with_selected_call_resource_arguments(mut self, arguments: Vec<InstanceId>) -> Self {
        self.selected_call_resource_arguments = Some(arguments.into());
        self
    }

    /// Selects the values the proof's call map gives one ordinary C call to
    /// `function`, each for the contract value parameter it names.
    pub fn with_selected_call_values(
        mut self,
        function: &str,
        values: Vec<(String, StoredProgramValue)>,
    ) -> Self {
        self.selected_call_value_arguments =
            Some(std::sync::Arc::new((function.to_string(), values)));
        self
    }

    /// Selects the binder transport for one ordinary C call to `function`.
    /// The map is the only source of bindings for that call.
    pub fn with_selected_call_binders(
        self,
        function: &str,
        arity: usize,
        bindings: ResourceBindings,
    ) -> Self {
        self.with_selected_call_binders_and_types(function, arity, bindings, BTreeMap::new())
    }

    /// [`Self::with_selected_call_binders`] with runtime type binders.
    pub(crate) fn with_selected_call_binders_and_types(
        self,
        function: &str,
        arity: usize,
        bindings: ResourceBindings,
        type_arguments: BTreeMap<Variable, crate::kernel::ResourceDescription>,
    ) -> Self {
        self.with_call_binder_target(
            CallBinderTarget::Function(function.into()),
            arity,
            bindings,
            type_arguments,
        )
    }

    pub fn with_call_binder_target(
        mut self,
        target: CallBinderTarget,
        arity: usize,
        bindings: ResourceBindings,
        type_arguments: BTreeMap<Variable, crate::kernel::ResourceDescription>,
    ) -> Self {
        self.selected_call_binders = Some(std::sync::Arc::new(CallBinderTransport {
            target,
            arity,
            bindings: std::sync::Arc::new(bindings),
            type_arguments: std::sync::Arc::new(type_arguments),
        }));
        self
    }
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_function(mut self, function: ProgramFunction) -> Self {
        std::sync::Arc::make_mut(&mut self.functions).insert(function.name().to_string(), function);
        self.variable_index = ExecutionEnvironmentVariableIndex::default();
        self
    }

    pub fn with_function_contract(mut self, contract: FunctionContract) -> Self {
        std::sync::Arc::make_mut(&mut self.function_contracts)
            .insert(contract.name().to_string(), contract);
        self.variable_index = ExecutionEnvironmentVariableIndex::default();
        self
    }

    pub fn get_function_contract(&self, name: &str) -> Option<&FunctionContract> {
        self.function_contracts.get(name)
    }

    pub fn with_reference_binding_rule(
        mut self,
        contract: ReferenceBindingContract,
        rule: ExternalFunctionRule,
    ) -> Self {
        Arc::make_mut(&mut self.reference_binding_rules).insert(contract, rule);
        self.variable_index = ExecutionEnvironmentVariableIndex::default();
        self
    }

    pub(crate) fn get_reference_binding_rule(
        &self,
        contract: &ReferenceBindingContract,
    ) -> Option<&ExternalFunctionRule> {
        crate::instrumentation::record_deterministic_work(1);
        self.reference_binding_rules.get(contract)
    }

    pub fn get_reference_binding_function(
        &self,
        binding: &ReferenceBindingContract,
    ) -> Option<&ProgramFunction> {
        self.get_reference_binding_rule(binding)
            .map(|rule| &rule.function)
    }

    pub fn with_cpp_virtual_rule(mut self, rule: ExternalFunctionRule) -> Self {
        Arc::make_mut(&mut self.cpp_virtual_rules).insert(rule.function.name().to_owned(), rule);
        self.variable_index = ExecutionEnvironmentVariableIndex::default();
        self
    }

    pub(in crate::kernel) fn get_cpp_virtual_rule(
        &self,
        method: &str,
    ) -> Option<&ExternalFunctionRule> {
        crate::instrumentation::record_deterministic_work(1);
        self.cpp_virtual_rules.get(method)
    }

    pub fn get_call_function(
        &self,
        name: &str,
        dispatch: CallDispatch,
    ) -> Option<&ProgramFunction> {
        match dispatch {
            CallDispatch::Direct => self.get_function(name),
            CallDispatch::CppVirtual => self.get_cpp_virtual_rule(name).map(|rule| &rule.function),
        }
    }

    pub fn with_external_function_rule(mut self, rule: ExternalFunctionRule) -> Self {
        std::sync::Arc::make_mut(&mut self.external_function_rules)
            .insert(rule.function.name().to_string(), rule);
        self.variable_index = ExecutionEnvironmentVariableIndex::default();
        self
    }

    pub fn without_external_function_rule(mut self, name: &str) -> Self {
        std::sync::Arc::make_mut(&mut self.external_function_rules).remove(name);
        self.variable_index = ExecutionEnvironmentVariableIndex::default();
        self
    }

    pub fn get_function(&self, name: &str) -> Option<&ProgramFunction> {
        self.functions.get(name)
    }

    /// Every function body the project links. C termination reads a body with
    /// no verified rule as a call-graph node in two cases: a `static inline`
    /// helper a verified body calls, and a contract-less function whose
    /// address is taken, which a resolved function pointer executes in place.
    pub fn linked_functions(&self) -> Vec<&ProgramFunction> {
        self.functions.values().collect()
    }

    pub(in crate::kernel) fn get_external_function_rule(
        &self,
        name: &str,
    ) -> Option<&ExternalFunctionRule> {
        self.external_function_rules.get(name)
    }

    pub fn with_verified_function_rule(mut self, rule: VerifiedFunctionRule) -> Self {
        std::sync::Arc::make_mut(&mut self.verified_function_rules)
            .insert(rule.function.name().to_string(), rule);
        self.variable_index = ExecutionEnvironmentVariableIndex::default();
        self
    }

    pub fn with_verified_function_termination_rules(
        mut self,
        rules: impl IntoIterator<Item = VerifiedFunctionTerminationRule>,
    ) -> Self {
        for rule in rules {
            std::sync::Arc::make_mut(&mut self.verified_function_termination_rules)
                .insert(rule.function.name().to_string(), rule);
        }
        self.variable_index = ExecutionEnvironmentVariableIndex::default();
        self
    }

    pub fn has_verified_function_termination(&self, name: &str) -> bool {
        self.verified_function_termination_rules.contains_key(name)
    }

    pub fn without_verified_function_rule(mut self, name: &str) -> Self {
        std::sync::Arc::make_mut(&mut self.verified_function_rules).remove(name);
        self.variable_index = ExecutionEnvironmentVariableIndex::default();
        self
    }

    /// Whether a direct call runs the helper's C body at the call site.
    /// A verified contract, including one on an inline helper, takes
    /// precedence over executing the body.
    pub fn executes_inline_body(&self, function: &ProgramFunction) -> bool {
        function.has_inline_body()
            && self.get_verified_function_rule(function.name()).is_none()
            && self.get_external_function_rule(function.name()).is_none()
    }

    pub(in crate::kernel) fn get_verified_function_rule(
        &self,
        name: &str,
    ) -> Option<&VerifiedFunctionRule> {
        self.verified_function_rules.get(name)
    }

    /// The static storage a direct call of `name` reads: its function's, as
    /// a storage-only function. A synthesized caller's entry installs it.
    pub fn direct_callee_static_storage(&self, name: &str) -> Option<ProgramFunction> {
        self.verified_function_rules
            .get(name)
            .map(|rule| &rule.function)
            .or_else(|| {
                self.external_function_rules
                    .get(name)
                    .map(|rule| &rule.function)
            })
            .or_else(|| self.get_function(name))
            .map(ProgramFunction::static_storage_only)
    }

    pub(in crate::kernel) fn get_verified_function_termination_rule(
        &self,
        name: &str,
    ) -> Option<&VerifiedFunctionTerminationRule> {
        self.verified_function_termination_rules.get(name)
    }

    pub fn verified_function_rules(&self) -> Vec<VerifiedFunctionRule> {
        self.verified_function_rules.values().cloned().collect()
    }

    pub fn with_verified_loop_rules(
        mut self,
        rules: impl IntoIterator<Item = VerifiedLoopRule>,
    ) -> Self {
        // Loop rules keep their own variable indexes, so the environment's
        // index of its other parts stays valid.
        for rule in rules {
            self.verified_loop_rules.push(rule);
        }
        self
    }

    /// Installs the recursion anchor for the function being certified.
    ///
    /// There is no public constructor for [`RecursionAnchor`], so this is
    /// reached only through
    /// [`crate::kernel::program_execution_environment_with_recursion_anchor`],
    /// which derives the anchor from the function's own declared measure.
    pub(in crate::kernel) fn with_recursion_anchor(mut self, anchor: RecursionAnchor) -> Self {
        self.recursion_anchor = Some(std::sync::Arc::new(anchor));
        self.variable_index = ExecutionEnvironmentVariableIndex::default();
        self
    }

    /// Installs the instance binders of the function whose body is stepped,
    /// read off its own declaration, so a call inside the body names a
    /// produced instance as the written map would.
    pub(in crate::kernel) fn with_function_instance_binders(
        mut self,
        function: &ProgramFunction,
    ) -> Self {
        let binders = crate::kernel::functions::function_instance_binders(function);
        self.function_binders = Some(std::sync::Arc::new(binders));
        // A helper without a contract runs under the promise of its caller.
        self.proved_function.get_or_insert_with(|| ProvedFunction {
            name: function.name().into(),
            diverges: function.contract_interface().diverges(),
            raw_outputs: Default::default(),
        });
        self.variable_index = ExecutionEnvironmentVariableIndex::default();
        self
    }

    pub(in crate::kernel) fn function_instance_binders(
        &self,
    ) -> Option<&super::FunctionInstanceBinders> {
        self.function_binders.as_deref()
    }

    /// Why a call through `object` under `contract` cannot be made here: the
    /// contract admits a call that never returns, and the function being
    /// proved promises to return.
    pub(in crate::kernel) fn diverging_contract_refusal(
        &self,
        object: &str,
        contract: &FunctionContract,
    ) -> Option<String> {
        let caller = match &self.proved_function {
            Some(function) if function.diverges => return None,
            Some(function) => format!("`{}`", function.name),
            None => "the calling function".to_string(),
        };
        contract.interface().diverges().then(|| {
            format!(
                "the named contract `{}` is declared `diverges`, so the call through `{object}` may not return; declare {caller} `diverges` too, or require a contract without the marker",
                contract.name()
            )
        })
    }

    /// Enables proof-only case splitting at verified conditional-resource
    /// call boundaries. The flag is part of the environment identity so a
    /// checked artifact produced with one call policy cannot be reused under
    /// another.
    pub fn with_conditional_resource_cases(mut self) -> Self {
        self.allow_conditional_resource_cases = true;
        self.variable_index = ExecutionEnvironmentVariableIndex::default();
        self
    }

    pub(crate) fn allows_conditional_resource_cases(&self) -> bool {
        self.allow_conditional_resource_cases
    }

    pub fn has_conditional_resource_effects(&self) -> bool {
        // A guarded consumed resource is a conditional effect too: the call
        // takes it exactly when its guard holds.
        let guarded = |function: &ProgramFunction| {
            function
                .resource_ensures()
                .iter()
                .chain(function.resource_requires())
                .any(|resource| resource.guard().is_some())
        };
        self.functions.values().any(guarded)
            || self.function_contracts.values().any(|contract| {
                contract
                    .interface()
                    .resource_ensures()
                    .iter()
                    .chain(contract.interface().resource_requires())
                    .any(|resource| resource.guard().is_some())
            })
            || self
                .external_function_rules
                .values()
                .chain(self.cpp_virtual_rules.values())
                .chain(self.reference_binding_rules.values())
                .any(|rule| guarded(&rule.function))
            || self
                .verified_function_rules
                .values()
                .any(|rule| guarded(&rule.function))
    }

    pub(in crate::kernel) fn recursion_anchor(&self) -> Option<&RecursionAnchor> {
        self.recursion_anchor.as_deref()
    }

    /// The shared anchor handle, for a certified artifact that has to record
    /// which anchor it was produced under.
    pub(in crate::kernel) fn recursion_anchor_handle(
        &self,
    ) -> Option<std::sync::Arc<RecursionAnchor>> {
        self.recursion_anchor.clone()
    }

    #[cfg(test)]
    pub(crate) fn shares_project_storage_with(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.functions, &other.functions)
            && std::sync::Arc::ptr_eq(&self.function_contracts, &other.function_contracts)
            && Arc::ptr_eq(&self.cpp_virtual_rules, &other.cpp_virtual_rules)
            && Arc::ptr_eq(
                &self.reference_binding_rules,
                &other.reference_binding_rules,
            )
            && std::sync::Arc::ptr_eq(
                &self.external_function_rules,
                &other.external_function_rules,
            )
            && std::sync::Arc::ptr_eq(
                &self.verified_function_rules,
                &other.verified_function_rules,
            )
            && std::sync::Arc::ptr_eq(
                &self.verified_function_termination_rules,
                &other.verified_function_termination_rules,
            )
    }

    #[cfg(test)]
    pub(crate) fn shares_all_storage_with(&self, other: &Self) -> bool {
        self.shares_project_storage_with(other)
            && self
                .verified_loop_rules
                .shares_storage_with(&other.verified_loop_rules)
            && self
                .variable_index
                .shares_storage_with(&other.variable_index)
    }

    /// Whether `rule` may stand in for a loop stepped under this environment.
    ///
    /// A summary answers for everything its body owed. When this environment
    /// carries a recursion anchor, a self-call inside the loop owes the
    /// descent, and only a rule whose own body was stepped under the same
    /// anchor has already paid it. A rule certified without it, or under a
    /// different one, would let the summary swallow the call silently, so it
    /// does not apply here. A loop that does not call the anchored function
    /// owes nothing either way and is unaffected.
    fn loop_rule_answers_for_recursion(&self, rule: &VerifiedLoopRule) -> bool {
        let Some(anchor) = self.recursion_anchor() else {
            return true;
        };
        if rule
            .recursion_anchor
            .as_ref()
            .zip(self.recursion_anchor.as_ref())
            .is_some_and(|(produced, current)| Arc::ptr_eq(produced, current))
        {
            return true;
        }
        let calls;
        let calls = if let Some(evidence) = &rule.loop_evidence {
            &*evidence.calls
        } else {
            // Independent raw summaries have no opened source inventory.
            // Source-owned summaries always retain their call footprint.
            calls = crate::kernel::termination::statement_callees(&rule.loop_statement);
            &calls
        };
        !calls.iter().any(|callee| {
            crate::kernel::termination::charge_termination_work(1);
            match callee {
                crate::kernel::termination::CallDependency::Named(callee) => {
                    callee.ends_with("#indirect") || anchor.ranks_call_to(callee)
                }
                crate::kernel::termination::CallDependency::CppVirtual(_) => false,
            }
        }) || rule.recursion_anchor.as_deref() == Some(anchor)
    }

    /// Whether every verified loop rule here answers for the recursion this
    /// environment anchors, so a refusal can say that rather than leaving an
    /// unexplained inapplicable rule at the step over the loop.
    ///
    /// Work is this environment's own loop rules and their loop statements,
    /// which are the certified function's own loops, and only when it declares
    /// a measure at all; nothing project-wide is scanned.
    pub(in crate::kernel) fn verified_loop_rules_answer_for_recursion(&self) -> bool {
        self.recursion_anchor.is_none()
            || self
                .verified_loop_rules
                .iter()
                .all(|rule| self.loop_rule_answers_for_recursion(rule))
    }

    pub(in crate::kernel) fn applicable_verified_loop_rule(
        &self,
        state: &ExecutionState,
        statement: &ProgramStatement,
        assumptions: &PureFactContext,
    ) -> Option<&VerifiedLoopRule> {
        self.verified_loop_rules.for_statement(statement).find(|rule| {
            // Every rule for this loop statement is a candidate, found through
            // the rules' statement index, in the order the rules were added.
            // The checks below read the rule's whole prerequisite context and
            // state.
            if rule.loop_statement != *statement || !self.loop_rule_answers_for_recursion(rule) {
                return false;
            }
            if self.recursion_anchor().is_some_and(|anchor| anchor.structural_resource.is_some())
                && !rule.symbolic_entry_state.resources().same_structural_witness_context(state.resources())
            { return false; }
            // A rule stepped under the very context it was certified under
            // finds each prerequisite exactly there: the two hold the same
            // fact sets by identity. Asking each still records consulted
            // premises, so a capture asks them all.
            let same_context = || {
                !crate::kernel::assumptions::implicit_consulted_premises_capturing()
                    && rule.required_assumptions.holds_the_facts_of(assumptions)
            };
            let assumptions_match = || same_context() || rule
                .required_assumptions
                .pure_facts()
                .iter()
                .all(|required| {
                    // A rule's prerequisite must be exactly available here:
                    // an indexed fact lookup, or the retained memory rule
                    // below that re-establishes loadability from this state's
                    // own memory and read authority. Selecting a rule by
                    // searching the ambient context for a proof of its
                    // prerequisites is kernel proof planning.
                    assumptions.proves_exact(required)
                        || match required {
                            Proposition::MemoryLoadable {
                                memory,
                                base,
                                bytes,
                                wide: false,
                                ..
                            } => {
                                memory_states_proven_equal_at_pointer(
                                    memory,
                                    state.memory(),
                                    base,
                                    assumptions,
                                ) && (bytes.as_const().is_some_and(|bytes| {
                                    resource_context_has_read(
                                        state.resources(),
                                        base,
                                        bytes,
                                        assumptions,
                                    )
                                }) || resource_context_has_symbolic_range_read(
                                    state.resources(),
                                    base,
                                    bytes.operand_root(),
                                    assumptions,
                                ))
                            }
                            _ => false,
                        }
                });
            // A retained head obligation names the borrows of its checked
            // entry. An equal resource description may have different live
            // borrows, including when the original entry had none.
            let active_borrows = |state: &ExecutionState| {
                state.borrow_ledger()
                    .filter(|ledger| ledger.has_active_memory_borrows())
                    .map(crate::kernel::borrows::BorrowLedger::state_identity)
            };
            let state_matches = active_borrows(&rule.symbolic_entry_state) == active_borrows(state)
                && rule.symbolic_entry_state.locals == state.locals
                && rule.symbolic_entry_state.state_at().memory == state.state_at().memory
                && crate::kernel::api::contract_certification::resource_contexts_definitionally_equal_with_definitions(
                    &rule.composite_resource_definitions,
                    &rule.symbolic_entry_state.program_point(),
                    rule.symbolic_entry_state.resources(),
                    &state.program_point(),
                    state.resources(),
                    assumptions,
                );
            state_matches && assumptions_match()
        })
    }
}

impl VerifiedLoopRule {
    pub fn loop_invariant_correspondence(&self, path_index: usize) -> &[(usize, Proposition)] {
        self.paths[path_index]
            .loop_invariant_correspondence
            .invariants
            .as_deref()
            .unwrap_or_default()
    }

    /// The loop head's pass count the path's facts state over.
    pub fn loop_iterations(&self, path_index: usize) -> Option<&IntegerTerm> {
        self.paths[path_index]
            .loop_invariant_correspondence
            .iterations
            .as_ref()
    }

    /// The loop's head state on this path, recorded as `loop(i).head`.
    pub fn loop_head_state(&self, path_index: usize) -> Option<&ExecutionState> {
        self.paths[path_index]
            .loop_invariant_correspondence
            .head
            .as_deref()
    }

    pub fn with_composite_resource_definitions(
        mut self,
        definitions: impl IntoIterator<Item = CompositeResourceDefinition>,
    ) -> Self {
        self.composite_resource_definitions.extend(definitions);
        self
    }
}

impl TerminationError {
    pub fn kind(&self) -> TerminationErrorKind {
        self.kind
    }

    pub(in crate::kernel) fn with_invalid_measure(mut self, function: &str) -> Self {
        self.kind = TerminationErrorKind::InvalidMeasure;
        self.function = Some(function.to_owned());
        self
    }

    pub fn message(&self) -> &str {
        &self.message
    }

    /// The function whose termination was being decided, when one was.
    pub fn function(&self) -> Option<&str> {
        self.function.as_deref()
    }
}

impl std::fmt::Display for TerminationError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.message.fmt(formatter)
    }
}

impl std::error::Error for TerminationError {}

#[cfg(test)]
mod guarded_quantified_cell_tests {
    use super::*;
    use crate::kernel::test_terms as t;

    fn index() -> Variable {
        Variable(2_000_000)
    }

    fn holds(condition: impl Into<StoredConditionTerm>) -> Proposition {
        Proposition::condition_is(condition, true)
    }

    fn wide_cell(base: &Address) -> Address {
        base.offset_by_typed_elements(
            MachineOperandView::Shared(&t::uint64_var(index())),
            1,
            true,
            true,
        )
    }

    fn parameter() -> Address {
        Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::int32_var_offset(Variable(7), 1),
        )
    }

    #[test]
    fn an_unsigned_guard_names_the_range_from_zero() {
        let base = parameter();
        let length = t::uint64_var(Variable(8));
        let guard = holds(t::root_condition::uint64_less_than(
            t::uint64_var(index()),
            length.clone(),
        ));
        let result =
            MemoryRange::guarded_quantified_cells(&wide_cell(&base), index(), &guard, 1).unwrap();
        assert_eq!(
            result,
            t::uint64_range(base, t::uint64_literal(0), length.clone(), 1)
        );
        assert_eq!(result.end_bound.root(), Some(&length));
        assert!(!result.end_bound.has_written_output());
    }

    #[test]
    fn unsigned_guard_keeps_selected_read_bounds_without_opening_the_words() {
        let _session = crate::kernel::VerificationSession::enter();
        let state = crate::kernel::ExecutionState::new().begin_function_entry_memory();
        let point = state.program_point();
        let format = MachineIntegerType::UInt64;
        let base = parameter();
        let cell = Address::symbolic(Variable(2_000_001));
        let kind = LoadKind::Bits64;
        let index_root = KernelTerm::variable(KernelType::Program(ProgramType::UInt64), index());
        for exact_first in [false, true] {
            for retain_slot in [false, true] {
                let points = [exact_first, !exact_first].map(|exact| {
                    if exact {
                        point.clone().for_exact_read()
                    } else {
                        point.clone().for_indexed_cell_read()
                    }
                });
                for selected in points {
                    let read = if retain_slot {
                        t::read_root(format, selected.clone(), cell.clone(), kind)
                    } else {
                        KernelTerm::scalar_read_descriptor(format, &selected, &cell, kind).unwrap()
                    };
                    let guard = holds(StoredConditionTerm::written_machine_comparison(
                        format,
                        CompareRelation::LessThan,
                        [&index_root, &read].map(MachineOperandView::Shared),
                    ));
                    let exports = KernelTermExport::machine_export_count();
                    let stored = MemoryRange::guarded_quantified_cells(
                        &wide_cell(&base),
                        index(),
                        &guard,
                        1,
                    )
                    .unwrap();
                    assert_eq!(stored.base(), &base);
                    assert_eq!(stored.kind(), RangeIndexKind::UInt64);
                    assert_eq!(stored.element_width(), 1);
                    assert_eq!(
                        stored.start_bound.operand_view().written_literal_bits(),
                        Some((format, 0))
                    );
                    let root = stored
                        .end_bound
                        .producer_root()
                        .expect("selected bound read");
                    let (actual, address, actual_kind) = root.written_read_descriptor().unwrap();
                    assert!(actual.written_read_key() == selected.written_read_key());
                    assert_eq!((address, actual_kind), (cell.clone(), kind));
                    assert!(!stored.end_bound.has_written_output());
                    assert!(!read.has_cached_machine_leaf());
                    if let Some(crate::kernel::IntegerReadForm::Slot(_, output)) =
                        read.integer_read_form()
                    {
                        assert!(output.get().is_none());
                    }
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                }
            }
        }

        let moving_cell = cell.offset_by_elements(MachineOperandView::Shared(&index_root), 8);
        let read =
            KernelTerm::scalar_read_descriptor(format, &point.for_exact_read(), &moving_cell, kind)
                .unwrap();
        let guard = holds(StoredConditionTerm::written_machine_comparison(
            format,
            CompareRelation::LessThan,
            [&index_root, &read].map(MachineOperandView::Shared),
        ));
        assert!(
            MemoryRange::guarded_quantified_cells(&wide_cell(&base), index(), &guard, 1).is_none()
        );
        assert!(!read.has_cached_machine_leaf());
    }

    #[test]
    fn a_guard_in_another_comparison_or_on_the_binder_names_nothing() {
        let base = parameter();
        let cell = wide_cell(&base);
        let length = Variable(8);
        let signed = holds(t::root_condition::signed_less_than(
            t::int32_var(index()),
            t::int32_var(length),
        ));
        assert_eq!(
            MemoryRange::guarded_quantified_cells(&cell, index(), &signed, 1),
            None
        );
        // An upper bound that mentions the binder is not one fixed range.
        let circular = holds(t::root_condition::uint64_less_than(
            t::uint64_var(index()),
            t::uint64_binary(
                MachineBinaryOp::Add,
                t::uint64_var(index()),
                t::uint64_var(length),
            ),
        ));
        assert_eq!(
            MemoryRange::guarded_quantified_cells(&cell, index(), &circular, 1),
            None
        );
        // A stride other than the read's width is not that range's element.
        let bound = holds(t::root_condition::uint64_less_than(
            t::uint64_var(index()),
            t::uint64_var(length),
        ));
        assert_eq!(
            MemoryRange::guarded_quantified_cells(&cell, index(), &bound, 4),
            None
        );
        // A base that moves with the binder is not one fixed range.
        let moving = wide_cell(&Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::int32_var_offset(index(), 1),
        ));
        assert_eq!(
            MemoryRange::guarded_quantified_cells(&moving, index(), &bound, 1),
            None
        );
    }
}

#[cfg(test)]
mod predicate_unfolding_clause_tests {
    use super::*;

    pub(super) fn opaque(name: &str) -> SpecProposition {
        SpecProposition::Predicate {
            name: name.into(),
            arguments: vec![],
            resource_state_dependent: false,
            resource_snapshot: None,
        }
    }

    /// A function whose clause at position `registered` names `wrapped`,
    /// whose lowered body is `body`; every other clause is written as that
    /// same body.
    pub(super) fn function_with_body_copies(clauses: usize, registered: usize) -> ProgramFunction {
        let body = opaque("inner");
        ProgramFunction::new(ProgramType::Void, "f", vec![], ProgramStatement::Skip)
            .with_contract(
                vec![body.clone(); clauses],
                vec![body.clone(); clauses],
                vec![],
                vec![],
                true,
            )
            .with_predicate_unfoldings(vec![
                PredicateUnfolding::new(
                    opaque("wrapped"),
                    body.clone(),
                    PredicateClause::Requirement(registered),
                ),
                PredicateUnfolding::new(
                    opaque("wrapped"),
                    body,
                    PredicateClause::Ensure(registered),
                ),
            ])
    }

    #[test]
    fn a_written_clause_equal_to_a_registered_body_keeps_its_own_identity() {
        let function = function_with_body_copies(2, 1);
        assert_eq!(
            function.contract_ensures()[0],
            function.contract_ensures()[1]
        );
        assert!(function.requirement_unfolding(0).is_none());
        assert!(function.ensure_unfolding(0).is_none());
        let requirement = function.requirement_unfolding(1).unwrap();
        assert_eq!(requirement.clause(), PredicateClause::Requirement(1));
        assert_eq!(requirement.predicate(), &opaque("wrapped"));
        assert_eq!(
            function.ensure_unfolding(1).unwrap().clause(),
            PredicateClause::Ensure(1)
        );
        let identities = function
            .contract_interface()
            .contract_ensures_with_identities()
            .map(|marked| marked.identity.map(PredicateUnfolding::clause))
            .collect::<Vec<_>>();
        assert_eq!(identities, vec![None, Some(PredicateClause::Ensure(1))]);
    }
}

#[cfg(test)]
mod identical_bound_terms_tests {
    use super::*;
    use crate::kernel::{KernelTerm, VerificationSession, test_terms as t};

    #[test]
    fn identical_bounds_keep_literal_formats_and_operand_order() {
        let _session = VerificationSession::enter();
        for kind in [RangeIndexKind::Int32, RangeIndexKind::UInt64] {
            let format = kind.machine_format();
            let x = t::machine_variable(format, Variable(10993710));
            let y = t::machine_variable(format, Variable(10993711));
            let one = KernelTerm::machine_word(format, 1);
            let add =
                |a, b| KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [a, b]);
            let inputs = [
                KernelTerm::machine_word(format, 0),
                one.clone(),
                KernelTerm::machine_word(MachineIntegerType::UInt32, 1)
                    .with_machine_observation_type(format),
                x.clone(),
                y.clone(),
                add(x.clone(), one.clone()),
                add(one, x.clone()),
                add(x, y),
            ];
            for (i, start) in inputs.iter().enumerate() {
                for (j, end) in inputs.iter().enumerate() {
                    let range = MemoryRange::from_bound_operands(
                        Address::symbolic(Variable(10993712)),
                        t::stored(start.clone()),
                        t::stored(end.clone()),
                        4,
                        kind,
                    );
                    assert_eq!(
                        range.has_identical_bound_terms(),
                        i == j,
                        "kind={kind:?}, start={i}, end={j}"
                    );
                    assert!(
                        range
                            .stored_bounds()
                            .into_iter()
                            .all(|bound| !bound.has_written_output())
                    );
                }
            }
        }
    }
}

#[cfg(test)]
mod retained_loadable_count_tests {
    use super::*;
    use crate::kernel::{KernelTerm, VerificationSession, test_terms as t};

    #[test]
    fn loadable_counts_preserve_the_endpoint_spelling_and_index_width() {
        use MachineBinaryOp::{Add, Multiply, Subtract};
        let _session = VerificationSession::enter();
        let base = Address::symbolic(Variable(10993701));
        let verify = |kind: RangeIndexKind, start, end, width, expected: KernelTerm| {
            let range = MemoryRange::from_bound_operands(
                base.clone(),
                t::stored(start),
                t::stored(end),
                width,
                kind,
            );
            let exports = KernelTermExport::machine_export_count();
            let bytes = range.loadable_byte_count();
            assert_eq!(bytes.root(), Some(&expected));
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(!bytes.has_written_output());
            assert!(
                range
                    .stored_bounds()
                    .into_iter()
                    .all(|bound| !bound.has_written_output())
            );
        };
        for kind in [RangeIndexKind::Int32, RangeIndexKind::UInt64] {
            let ty = kind.machine_format();
            let var = t::machine_variable(ty, Variable(10993700));
            let number = |n| KernelTerm::machine_word(ty, n);
            let binary = |op, a, b| KernelTerm::machine_binary_shared(ty, op, [a, b]);
            let plus = |n| binary(Add, var.clone(), number(n));
            verify(kind, number(0), var.clone(), 1, var.clone());
            verify(kind, var.clone(), var.clone(), 1, number(0));
            verify(
                kind,
                number(1),
                var.clone(),
                1,
                binary(Subtract, var.clone(), number(1)),
            );
            verify(
                kind,
                number(0),
                plus(7),
                8,
                binary(Multiply, plus(7), number(8)),
            );
            match kind {
                RangeIndexKind::Int32 => {
                    // Only a common left addend cancels from both endpoints.
                    verify(kind, plus(1), plus(7), 4, number(24));
                    verify(
                        kind,
                        number(7),
                        number(1),
                        4,
                        number(u128::from((-24i32) as u32)),
                    );
                    verify(
                        kind,
                        number(0),
                        binary(Add, number(1), number(7)),
                        2,
                        binary(Multiply, binary(Add, number(1), number(7)), number(2)),
                    );
                }
                RangeIndexKind::UInt64 => {
                    // A wide product retains its scale even for literal counts.
                    verify(kind, number(1), plus(1), 1, var);
                    verify(
                        kind,
                        number(7),
                        number((1 << 35) + 7),
                        4,
                        binary(Multiply, number(1 << 35), number(4)),
                    );
                    verify(kind, number(1), number(0), 1, number(u64::MAX.into()));
                }
            }
        }
    }

    #[test]
    fn a_wide_loadable_owes_the_element_limit_without_exporting_the_product() {
        let _session = VerificationSession::enter();
        let count = t::uint64_var(Variable(10993703));
        let range = t::uint64_range(
            Address::symbolic(Variable(10993704)),
            t::uint64_literal(0),
            count.clone(),
            8,
        );
        let fact = range.loadable_fact(&SymbolicMemory::new(), Default::default());
        let Proposition::MemoryLoadable {
            bytes, wide: true, ..
        } = &fact
        else {
            panic!("wide loadable fact");
        };
        let exports = KernelTermExport::machine_export_count();
        // `count * 8` wraps at 2^61, so a proof owes the limit it cites.
        let owed = stated_loadable_span_guards(&fact);
        let spellings = stated_loadable_span_guard_spellings(&fact);
        assert_eq!(owed, spellings);
        assert!(!bytes.has_written_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let limit = t::uint64_literal(i64::MAX as u64 / 8);
        assert_eq!(
            spellings,
            [Proposition::condition_is(
                t::root_condition::uint64_less_equal(count, limit),
                true
            )]
        );
    }

    #[test]
    fn byte_normalization_keeps_the_symbolic_count_retained() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let variable = Variable(10993700);
        let base = Address::symbolic(Variable(10993701));
        let end = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Add,
            [
                KernelTerm::variable(KernelType::Program(format.program_type()), variable),
                KernelTerm::int32_literal(7),
            ],
        );
        let range = MemoryRange::from_bound_operands(
            base.clone(),
            StoredMachineTerm::from_root(KernelTerm::int32_literal(0)).unwrap(),
            StoredMachineTerm::from_root(end.clone()).unwrap(),
            4,
            RangeIndexKind::Int32,
        );
        let exports = KernelTermExport::machine_export_count();
        let normalized = range.byte_normalized();
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(normalized.base(), &base);
        assert_eq!(normalized.element_width(), 1);
        assert_eq!(normalized.constant_start(), Some(0));
        let (_, bytes) = normalized.retained_bounds();
        assert!(bytes.root().is_some());
        let expected = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Multiply,
            [end, KernelTerm::int32_literal(4)],
        );
        assert_eq!(bytes.root(), Some(&expected));
        assert!(!bytes.has_written_output());
    }

    #[test]
    fn spelling_a_range_preserves_the_selected_bound_and_exact_pointer() {
        use crate::kernel::{ExecutionState, KernelTermExport};
        let _session = VerificationSession::enter();
        let start = t::int32_literal(0);
        let address = Address::symbolic(Variable(10_993_705));
        let pointer = Pointer::new(address.clone(), ProgramType::Int32.ptr());
        let end = t::int32_read(
            ExecutionState::new().program_point().for_exact_read(),
            Address::symbolic(Variable(10_993_706)),
        );
        let exports = KernelTermExport::machine_export_count();
        let range = MemoryRange::from_pointer_value(&pointer, &start, &end, 4);
        assert_eq!(range.stored_bounds()[1].operand_root(), &end);
        assert!(range.matches_int32_range_at(&pointer));
        let other = Address::symbolic(Variable(10_993_707));
        assert!(!range.matches_int32_range_at(&pointer.clone().with_address(other.clone())));
        assert!(
            !range
                .clone()
                .with_provenance(other.clone())
                .matches_int32_range_at(&pointer)
        );
        assert!(
            !range
                .clone()
                .with_bounds_owner(Some(other), true)
                .matches_int32_range_at(&pointer)
        );
        assert!(
            !range
                .clone()
                .with_holes(vec![1])
                .matches_int32_range_at(&pointer)
        );
        let wide = MemoryRange::from_pointer_value_wide(
            &pointer,
            &t::uint64_literal(0),
            &t::uint64_literal(4),
            4,
        );
        assert!(!wide.matches_int32_range_at(&pointer));
        assert!(!end.has_cached_machine_leaf());
        assert!(!range.stored_bounds()[1].has_written_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn wide_range_kind_does_not_materialize_its_bounds() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let bound =
            |value| StoredMachineTerm::from_root(KernelTerm::machine_word(format, value)).unwrap();
        let range = MemoryRange::from_bound_operands(
            Address::symbolic(Variable(10993702)),
            bound(1),
            bound(7),
            1,
            RangeIndexKind::UInt64,
        );
        let (start, end) = range.retained_bounds();
        assert!(!start.has_written_output() && !end.has_written_output());
        assert!(range.has_wide_bounds());
        assert!(!start.has_written_output() && !end.has_written_output());
        let (lower, upper) = range.wide_bound_operands().unwrap();
        assert_eq!(lower.written_literal_bits(), Some((format, 1)));
        assert_eq!(upper.written_literal_bits(), Some((format, 7)));
        assert!(range.int32_stored_bounds().is_none());
        assert!(!start.has_written_output() && !end.has_written_output());
    }

    mod scaling_tests {
        use super::*;
        include!("../../scaling_tests/kernel/primitives/contracts.rs");
    }
}

/// The part of a contract interface where two interfaces first differ.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InterfacePart {
    Return,
    Exceptions,
    Parameters,
    ProofParameters,
    ValueParameters,
    ResourceRequires,
    ResourceEnsures,
    ResourceConstructors,
    Requires,
    Ensures,
    ExceptionalEnsures,
    MutableFrame,
    ResourceDefinitions,
    Recursion,
    Divergence,
}

/// Where two contract interfaces first differ: the part, and for a list of
/// clauses the zero-based position of the first clause that differs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InterfaceDifference {
    pub part: InterfacePart,
    pub clause: Option<usize>,
}

impl Proposition {
    /// `bytes` bytes at `base` are live in the state `point` is at. Every
    /// producer and exact query builds the fact here, so one point quotes one
    /// memory: a verified view of the point's state is replaced by that state
    /// ([`super::program_point::PathLink::state_memory`]).
    pub fn memory_loadable(
        memory: &SymbolicMemory,
        point: super::program_point::PathLink,
        base: Address,
        bytes: StoredMachineTerm,
        wide: bool,
    ) -> Self {
        Proposition::MemoryLoadable {
            memory: point.state_memory(memory),
            point,
            base,
            bytes,
            wide,
        }
    }
}

/// Which of a contract's postconditions, or the predicate identities a call
/// publishes beside them, quote the population state they are lowered at
/// ([`FunctionContractInterface::set_contract_ensures`]).
#[derive(Clone, Debug, Default, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(crate) struct PopulationEnsureMarks {
    normal: Vec<PopulationEnsureMark>,
    exceptional: Vec<PopulationEnsureMark>,
}

/// One postcondition's dependence on the population state it is lowered at.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Hash, Ord, PartialOrd)]
struct PopulationEnsureMark {
    /// Lowering the postcondition builds a predicate that quotes the
    /// population state.
    quotes: bool,
    /// The postcondition does not, but the registered predicate identity a
    /// call publishes beside it (the unfolding lowered from the same clause)
    /// does.
    identity_quotes: bool,
}

/// A postcondition a call lowers, with the registered predicate identity
/// lowered from the same clause, if any.
#[derive(Clone, Copy, Debug)]
pub(crate) struct MarkedEnsure<'a> {
    pub(crate) ensure: &'a SpecProposition,
    pub(crate) identity: Option<&'a PredicateUnfolding>,
}

impl PredicateUnfoldingClauses {
    /// The clause table of `unfoldings`. When two unfoldings name the same
    /// clause, the first is the clause's identity.
    pub(super) fn of(unfoldings: &[PredicateUnfolding]) -> Self {
        let mut clauses = Self::default();
        for (index, unfolding) in unfoldings.iter().enumerate() {
            let (positions, position) = match unfolding.clause.0 {
                PredicateClause::Requirement(position) => (&mut clauses.requirements, position),
                PredicateClause::Ensure(position) => (&mut clauses.ensures, position),
            };
            if positions.len() <= position {
                positions.resize(position + 1, None);
            }
            positions[position].get_or_insert(
                u32::try_from(index).expect("a contract registers fewer than 2^32 unfoldings"),
            );
        }
        clauses
    }

    pub(super) fn requirement(&self, position: usize) -> Option<usize> {
        crate::instrumentation::record_deterministic_work(1);
        self.requirements
            .get(position)
            .copied()
            .flatten()
            .map(|index| index as usize)
    }

    pub(super) fn ensure(&self, position: usize) -> Option<usize> {
        crate::instrumentation::record_deterministic_work(1);
        self.ensures
            .get(position)
            .copied()
            .flatten()
            .map(|index| index as usize)
    }
}

impl PopulationEnsureMarks {
    fn mark<'a>(
        ensures: &[SpecProposition],
        identity: impl Fn(usize) -> Option<&'a PredicateUnfolding>,
    ) -> Vec<PopulationEnsureMark> {
        use super::super::spec::predicate_dependencies::{
            identity_quotes_population_state, quotes_population_state,
        };
        ensures
            .iter()
            .enumerate()
            .map(|(index, ensure)| {
                let quotes = quotes_population_state(ensure);
                let identity_quotes = !quotes
                    && identity(index).is_some_and(|unfolding| {
                        identity_quotes_population_state(unfolding.predicate())
                    });
                PopulationEnsureMark {
                    quotes,
                    identity_quotes,
                }
            })
            .collect()
    }

    fn select<'a>(
        ensures: &'a [SpecProposition],
        marks: &'a [PopulationEnsureMark],
        identity: impl Fn(usize) -> Option<&'a PredicateUnfolding> + 'a,
        quotes: bool,
    ) -> impl Iterator<Item = MarkedEnsure<'a>> {
        Self::marked(ensures, marks, identity, move |mark| mark.quotes == quotes)
    }

    fn with_identity<'a>(
        ensures: &'a [SpecProposition],
        marks: &'a [PopulationEnsureMark],
        identity: impl Fn(usize) -> Option<&'a PredicateUnfolding> + 'a,
    ) -> impl Iterator<Item = MarkedEnsure<'a>> {
        Self::marked(ensures, marks, identity, |mark| mark.identity_quotes)
    }

    fn marked<'a>(
        ensures: &'a [SpecProposition],
        marks: &'a [PopulationEnsureMark],
        identity: impl Fn(usize) -> Option<&'a PredicateUnfolding> + 'a,
        keep: impl Fn(&PopulationEnsureMark) -> bool + 'a,
    ) -> impl Iterator<Item = MarkedEnsure<'a>> {
        debug_assert_eq!(
            ensures.len(),
            marks.len(),
            "postconditions are set through their marking setter"
        );
        ensures
            .iter()
            .zip(marks)
            .enumerate()
            .filter(move |(_, (_, mark))| keep(mark))
            .map(move |(index, (ensure, _))| MarkedEnsure {
                ensure,
                identity: identity(index),
            })
    }
}

/// A file's composite resource definitions, sorted by name with their
/// thread-confinement and owned-footprint reach propagated. Every function of
/// the file shares one preparation instead of repeating it.
#[derive(Clone, Debug)]
pub struct PreparedCompositeResourceDefinitions {
    definitions: Arc<[CompositeResourceDefinition]>,
    need_entry_cases: bool,
}

impl PreparedCompositeResourceDefinitions {
    pub fn new(mut definitions: Vec<CompositeResourceDefinition>) -> Self {
        definitions.sort_by(|left, right| left.name().cmp(right.name()));
        super::super::thread_confinement::propagate_thread_confinement(&mut definitions);
        super::super::owned_footprint_reach::propagate_owned_footprint_reach(&mut definitions);
        let need_entry_cases = definitions.iter().any(|definition| {
            definition.is_recursive()
                || definition.condition().is_some()
                || definition
                    .contains()
                    .iter()
                    .any(|clause| clause.guard().is_some())
        });
        Self {
            definitions: definitions.into(),
            need_entry_cases,
        }
    }
}
