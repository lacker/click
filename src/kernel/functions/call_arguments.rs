//! A call's arguments and result: evaluating and binding arguments, coercing argument and return values to the declared types, and symbolic results for calls whose body is not executed.

use super::*;

pub(crate) trait ContractArgumentValue {
    fn written(&self) -> &ProgramValue;
    fn retained(&self) -> Option<&ExecutionValue> {
        None
    }

    fn execution_value(&self) -> ExecutionValue {
        self.retained()
            .cloned()
            .unwrap_or_else(|| self.written().clone().into())
    }

    fn pointer(&self) -> Option<&Pointer> {
        if let Some(value) = self.retained() {
            return value.pointer();
        }
        match self.written() {
            ProgramValue::Pointer(pointer) => Some(pointer),
            _ => None,
        }
    }

    fn coerced(&self, parameter: &ProgramParameter) -> Option<ExecutionValue> {
        if let Some(value) = self.retained()
            && matches!(parameter.program_type(), ProgramType::SlicePointer(_))
            && value.program_type() == parameter.program_type()
            && parameter.pointee_class().is_none()
            && value.shared_pointer().is_some()
        {
            return Some(value.clone());
        }
        if let Some(value) = self.retained()
            && value.shared().is_some()
            && let Some((format, word)) = value.written_machine()
            && format.program_type() == parameter.program_type()
            && format.format().bits() <= 64
        {
            // The identity conversion can retag a literal supplied in a
            // different written format. Let that literal use the converter.
            if !matches!(word.written_input_view().written_leaf(),
                Some(WrittenMachineLeaf::Literal(written, _)) if written != format)
            {
                return Some(value.clone());
            }
        }
        let converted = coerce_contract_argument_without_obligations(self.written(), parameter)?
            .with_pointer_declared_object_class(parameter.pointee_class());
        Some(match self.retained() {
            Some(source) => source.retain_coerced_argument(converted),
            None => converted.into(),
        })
    }
}

impl ContractArgumentValue for ProgramValue {
    fn written(&self) -> &ProgramValue {
        self
    }
}

impl ContractArgumentValue for StoredProgramValue {
    fn written(&self) -> &ProgramValue {
        self.old_form()
    }
    fn retained(&self) -> Option<&ExecutionValue> {
        Some(self.value())
    }
}

pub(super) fn with_contract_argument_views(
    state: &ExecutionState,
    function: &ProgramFunction,
    values: &[impl ContractArgumentValue],
) -> ExecutionState {
    with_contract_interface_argument_views(state, function.contract_interface(), values)
}

pub(super) fn with_contract_interface_argument_views(
    state: &ExecutionState,
    interface: &FunctionContractInterface,
    values: &[impl ContractArgumentValue],
) -> ExecutionState {
    contract_interface_argument_views(state, interface, values, false)
}

/// After same-type word arguments are bound, the entry locals hold their
/// checked values. Other calls carry native arguments for their native readers.
pub(super) enum VerifiedCallArguments {
    BoundWords,
    Native(Vec<ProgramValue>),
}

impl VerifiedCallArguments {
    pub(super) fn native_values(&self) -> Option<&[ProgramValue]> {
        match self {
            Self::BoundWords => None,
            Self::Native(values) => Some(values),
        }
    }
}

/// A verified call's states are derived from its bound entry without
/// executing the callee body. Reuse the checked scalar argument binding.
pub(super) fn with_bound_contract_interface_argument_views(
    state: &ExecutionState,
    interface: &FunctionContractInterface,
    values: &VerifiedCallArguments,
) -> ExecutionState {
    match values {
        VerifiedCallArguments::BoundWords => {
            let mut state = state.clone();
            state.resources = state.resources.unpublished_contract_view();
            state
        }
        VerifiedCallArguments::Native(values) => {
            contract_interface_argument_views(state, interface, values, true)
        }
    }
}

fn contract_interface_argument_views(
    state: &ExecutionState,
    interface: &FunctionContractInterface,
    values: &[impl ContractArgumentValue],
    arguments_already_bound: bool,
) -> ExecutionState {
    let mut state = state.clone();
    state.resources = state.resources.unpublished_contract_view();
    for (parameter, value) in interface.parameters().iter().zip(values) {
        if parameter.aggregate_layout().is_some() {
            // Aggregate parameters are already represented by the copied
            // address-backed object installed by argument binding. Keeping
            // that binding lets contract field accesses inspect the copy
            // rather than accidentally replacing it with the caller's source
            // pointer.
            continue;
        }
        if arguments_already_bound && parameter.program_type() == ProgramType::UInt32 {
            continue;
        }
        // Keep the contract view identical to the typed parameter binding.
        // In particular, a C null-pointer constant arrives here as the
        // caller's int32 `0`, but the callee parameter is a pointer.  Using
        // the raw caller value would overwrite the correctly coerced binding
        // and make pointer preconditions impossible to lower.
        let value = value
            .coerced(parameter)
            .expect("function arguments were type-checked before building contract views");
        state.locals.set_retained_typed_with_all_qualifiers(
            parameter.binding_name().clone(),
            value.clone(),
            parameter.program_type(),
            parameter.is_volatile(),
            parameter.pointee_is_volatile(),
            parameter.is_constant(),
            parameter.pointee_is_constant(),
        );
        if let Some(pointer) = value.pointer() {
            let Some(element_width) = parameter
                .program_type()
                .pointee_type()
                .map(ProgramType::byte_width)
            else {
                // An opaque object pointer carries identity and qualifiers,
                // but no element width. Do not manufacture a contract view
                // that would make an untyped dereference look loadable.
                continue;
            };
            // The view keeps the argument's own origin, as a typed clause
            // does: a pointer whose address spelling differs from its origin
            // (a cast word proven equal to an owned pointer) is read through
            // the same supplier rule as at the call site.
            state.resources = state
                .resources
                .unchecked_with_fact(ResourceFact::view_memory(MemoryRange::from_pointer_value(
                    pointer,
                    OldMachineTerm::constant(0),
                    OldMachineTerm::constant(i32::MAX as u32),
                    element_width,
                )));
        }
    }
    state
}

/// Bind the checked exit value without crossing a native representation.
/// These are the same unqualified local rules used by the contract view before.
pub(in crate::kernel) fn bind_contract_exit_value(
    state: &mut ExecutionState,
    name: crate::kernel::BindingName,
    value: &StoredExecutionValue,
    ty: ProgramType,
) {
    state.locals.set_retained_typed_with_all_qualifiers(
        name,
        value.clone(),
        ty,
        false,
        false,
        false,
        false,
    );
}

pub(super) fn set_function_result(
    state: &mut ExecutionState,
    function: &ProgramFunction,
    value: impl Into<StoredExecutionValue>,
) {
    set_contract_result(state, function.contract_interface(), value);
}

/// [`set_contract_result`] as a step of the contract call in progress,
/// which completes it.
pub(super) fn stage_contract_result(
    state: &mut ExecutionState,
    interface: &FunctionContractInterface,
    value: impl Into<StoredExecutionValue>,
) {
    set_contract_result_with(state, interface, value, true);
}

pub(super) fn set_contract_result(
    state: &mut ExecutionState,
    interface: &FunctionContractInterface,
    value: impl Into<StoredExecutionValue>,
) {
    set_contract_result_with(state, interface, value, false);
}

fn set_contract_result_with(
    state: &mut ExecutionState,
    interface: &FunctionContractInterface,
    value: impl Into<StoredExecutionValue>,
    stage: bool,
) {
    let value = value.into();
    if value.shared().is_some_and(|root| {
        root.is_shared_machine_operand()
            || root.ty() == &KernelType::Bool
            || matches!(root.ty(), KernelType::Algebraic(_))
            || crate::kernel::FloatOperandView::from_shared(root).is_some()
    }) {
        state.locals.set_retained_typed_with_all_qualifiers(
            CONTRACT_RESULT,
            value,
            interface.return_type(),
            false,
            false,
            false,
            interface.return_pointee_is_constant(),
        );
        return;
    }
    let source = value;
    let value = source.native().into_owned();
    if let Some(layout) = interface.return_aggregate_layout()
        && let ProgramValue::Pointer(pointer) = &value
    {
        if interface.aggregate_return_mode() == AggregateReturnMode::Copy {
            let memory =
                // A returned-by-value temporary is fresh caller storage. Its
                // declaration must remain in the memory history so copying
                // its fields does not disconnect unrelated input states.
                // A symbolic pointer still supplies only a synthetic layout.
                if matches!(pointer.base, AddressBase::Symbolic(_)) {
                    state
                        .memory()
                        .clone()
                        .with_block_without_derivation(pointer.base.clone(), layout.size())
                } else {
                    state
                        .memory()
                        .clone()
                        .with_block(pointer.base.clone(), layout.size())
                };
            if stage {
                state.stage_memory(memory);
            } else {
                state.set_memory(memory);
            }
        }
        state.locals.set_aggregate_object_at(
            CONTRACT_RESULT,
            layout.clone(),
            pointer.address().clone(),
        );
        return;
    }
    let value = value.with_pointer_declared_object_class(interface.return_pointee_class());
    state.locals.set_retained_typed_with_all_qualifiers(
        CONTRACT_RESULT,
        source.retain_checked_pointer(value),
        interface.return_type(),
        false,
        false,
        false,
        interface.return_pointee_is_constant(),
    );
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum AggregateReturnRefusal {
    InvalidValue,
    UninitializedRead,
}

// Keep initialization and result identity in one checked transition: copy mode
// materializes a value, while construction mode completes the selected object.
// Every body-completion path must use this boundary before retiring the source.
pub(super) fn complete_aggregate_return(
    state: &mut ExecutionState,
    function: &ProgramFunction,
    value: ProgramValue,
) -> Result<ProgramValue, AggregateReturnRefusal> {
    if function.contract_interface().aggregate_return_mode() == AggregateReturnMode::Construction {
        return construction_return::complete(state, function.contract_interface(), value);
    }
    let layout = function
        .return_aggregate_layout()
        .ok_or(AggregateReturnRefusal::InvalidValue)?;
    let ProgramValue::Pointer(pointer) = value else {
        return Err(AggregateReturnRefusal::InvalidValue);
    };
    if pointer.is_null() {
        return Err(AggregateReturnRefusal::InvalidValue);
    }
    let source = pointer.address().clone();
    if aggregate_copy_reads_uninitialized(state.memory(), &source, layout) {
        return Err(AggregateReturnRefusal::UninitializedRead);
    }
    let frame = state.next_local_frame;
    let destination = SymbolicMemory::aggregate_return_pointer(frame);
    state.set_memory(
        state
            .memory()
            .clone()
            .with_block(destination.base.clone(), layout.size()),
    );
    state.set_memory(copy_aggregate_fields(
        state.memory().clone(),
        &state.program_point(),
        &source,
        &destination,
        layout,
    ));
    state.next_local_frame = frame.saturating_add(1);
    Ok(ProgramValue::typed_pointer(
        destination,
        function.return_type(),
    ))
}

/// The undefined behavior of the implicit conversion a `return` performs when
/// it converts a pointer into a freed allocation to a non-pointer return type
/// such as `_Bool`; see [`freed_pointer_use`]. Returning the pointer from a
/// pointer-returning function only moves it and is not refused. `state` is the
/// state at the `return`.
pub(super) fn freed_pointer_return_conversion(
    state: &ExecutionState,
    function: &ProgramFunction,
    value: &StoredExecutionValue,
    assumptions: &PureFactContext,
) -> Option<UndefinedBehavior> {
    let pointer = value.shared_pointer()?;
    let return_type = function.return_type();
    if return_type == ProgramType::Void
        || return_type.is_pointer()
        || function.return_aggregate_layout().is_some()
        || state.memory().heap_has_no_deallocations()
    {
        return None;
    }
    freed_shared_pointer_use(state, pointer, assumptions)
}

/// The undefined behavior of the implicit conversion a call performs when it
/// passes a pointer into a freed allocation to a non-pointer parameter such as
/// `_Bool`; see [`freed_pointer_use`]. Passing the pointer to a pointer
/// parameter only moves it and is not refused. `state` is the caller state the
/// arguments were evaluated in.
pub(super) fn freed_pointer_argument_conversion(
    state: &ExecutionState,
    interface: &FunctionContractInterface,
    values: &[ProgramValue],
    assumptions: &PureFactContext,
) -> Option<UndefinedBehavior> {
    if state.memory().heap_has_no_deallocations() {
        return None;
    }
    interface
        .parameters()
        .iter()
        .zip(values)
        .filter(|(parameter, _)| {
            parameter.aggregate_layout().is_none() && !parameter.program_type().is_pointer()
        })
        .find_map(|(_, value)| freed_pointer_use(state, value, assumptions))
}

/// The refusal of a call that passes a pointer to an object whose known
/// type the parameter's pointee type cannot designate
/// (`design/effective-types.md`). The callee is verified accessing the
/// object through that type, so the caller must not hand it another.
pub(super) fn incompatible_pointer_argument(
    state: &ExecutionState,
    function_name: &str,
    interface: &FunctionContractInterface,
    values: &[ProgramValue],
    assumptions: &PureFactContext,
) -> Option<RuntimeError> {
    interface
        .parameters()
        .iter()
        .zip(values)
        .find_map(|(parameter, value)| {
            let pointee = parameter.pointee_class()?;
            let ProgramValue::Pointer(pointer) = value else {
                return None;
            };
            let object = state
                .memory()
                .declared_class(pointer.address())
                .or_else(|| pointer.object_class())?;
            if pointee.may_designate(&object) || pointer.is_null() {
                return None;
            }
            if assumptions.decide_boolean_operand(
                crate::kernel::StoredConditionTerm::address_equal(
                    pointer.address(),
                    &Address::null(),
                )
                .producer_view(),
            ) == Some(true)
            {
                return None;
            }
            Some({
                RuntimeError::FunctionContract(format!(
                    "call to `{function_name}` passes an object of type `{}` to parameter \
                     `{}`, which points to `{}`: the callee accesses it through that type, \
                     and an object may be accessed only through its own type, up to \
                     signedness and qualifiers, or a character type (C11 6.5p7)",
                    object.spelling(),
                    parameter.name(),
                    pointee.spelling(),
                ))
            })
        })
}

/// The refusal of a return whose pointer designates an object of a known
/// type that the declared return type's pointee cannot designate; callers
/// access the object through that type (`design/effective-types.md`).
pub(super) fn incompatible_pointer_return(
    state: &ExecutionState,
    function: &ProgramFunction,
    value: &StoredExecutionValue,
    assumptions: &PureFactContext,
) -> Option<RuntimeError> {
    let value = value.native_payload()?;
    let pointee = function.contract_interface().return_pointee_class()?;
    let ProgramValue::Pointer(pointer) = value else {
        return None;
    };
    let object = state
        .memory()
        .declared_class(pointer.address())
        .or_else(|| pointer.object_class())?;
    if pointee.may_designate(&object) || pointer.is_null() {
        return None;
    }
    if assumptions.decide_boolean_operand(
        crate::kernel::StoredConditionTerm::address_equal(pointer.address(), &Address::null())
            .producer_view(),
    ) == Some(true)
    {
        return None;
    }
    Some({
        RuntimeError::FunctionContract(format!(
            "`{}` returns a pointer to an object of type `{}` as a pointer to `{}`: its \
             callers access the object through that type, and an object may be accessed \
             only through its own type, up to signedness and qualifiers, or a character \
             type (C11 6.5p7)",
            function.name(),
            object.spelling(),
            pointee.spelling(),
        ))
    })
}

pub(in crate::kernel) fn coerce_retained_function_return_value(
    value: StoredExecutionValue,
    function: &ProgramFunction,
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Option<StoredExecutionValue> {
    if value.shared().is_some()
        && matches!(
            value.program_type(),
            ProgramType::Bool
                | ProgramType::Float32
                | ProgramType::Float64
                | ProgramType::Parameter(_)
                | ProgramType::Int8
                | ProgramType::UInt8
                | ProgramType::Int16
                | ProgramType::UInt16
                | ProgramType::Int32
                | ProgramType::UInt32
                | ProgramType::Int64
                | ProgramType::UInt64
        )
        && value.program_type() == function.return_type()
    {
        return Some(value);
    }
    // C short-circuit expressions carry a Boolean conversion to int. When
    // the function returns a wider integer, the same Boolean gives the two
    // representable return values without deciding the condition.
    if let Some(MachineIntegerType::Int64) =
        MachineIntegerType::from_program_type(function.return_type())
        && let Some((MachineIntegerType::Int32, word)) = value.written_machine()
        && let Some((_, truth)) = word.boolean_conversion()
    {
        let root = KernelTerm::boolean_cast(MachineIntegerType::Int64, truth.kernel_operand());
        return Some(ExecutionValue::from(root).into());
    }
    let converted = coerce_function_return_value(
        value.native().into_owned(),
        function,
        obligations,
        assumptions,
    )?;
    // Aggregate ABI conversion deliberately forms its own complete payload.
    if function.return_aggregate_layout().is_some() {
        Some(converted.into())
    } else {
        Some(value.retain_checked_pointer(converted).into())
    }
}

pub(super) fn coerce_function_return_value(
    value: ProgramValue,
    function: &ProgramFunction,
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Option<ProgramValue> {
    // Plain struct returns use `uint8*` as their internal ABI slot, while the
    // source expression that supplies the value retains the pointee type of
    // the object it addresses (for example, `int32*` for `return *source`).
    // The aggregate return materializer copies through the pointer and is the
    // type boundary that validates the complete object. The C struct model
    // uses `int32*` for a struct pointer and `uint8*` for an address-backed
    // struct value, so only those two data-pointer views cross this boundary.
    if function.return_aggregate_layout().is_some()
        && let ProgramValue::Pointer(pointer) = &value
        && matches!(
            pointer.program_type(),
            ProgramType::Int32Pointer | ProgramType::UInt8Pointer
        )
        && !pointer.address().base.is_function()
    {
        return Some(ProgramValue::typed_pointer(
            pointer.address().clone(),
            function.return_type(),
        ));
    }
    coerce_program_value_to_type(value, function.return_type(), obligations, assumptions)
}

#[cfg(test)]
pub(super) fn symbolic_function_result(
    function: &ProgramFunction,
    variable: Variable,
) -> ProgramValue {
    symbolic_contract_result(function.contract_interface(), variable)
}

pub(super) fn symbolic_contract_result(
    interface: &FunctionContractInterface,
    variable: Variable,
) -> ProgramValue {
    symbolic_contract_result_with_freshness(
        interface,
        variable,
        interface.fresh_result_allocation(),
    )
}

/// The result of a call whose `allocates` holds exactly when `fresh`: a
/// guarded `allocates`, `if sizeof(T) != 0 { allocates(result, sizeof(T));
/// }`, makes a new block only where the call shows its guard.
pub(super) fn symbolic_contract_result_with_freshness(
    interface: &FunctionContractInterface,
    variable: Variable,
    fresh: bool,
) -> ProgramValue {
    // An aggregate returned by value is not a pointer the callee handed over:
    // it is a fresh object the C abstract machine creates for the caller to
    // copy out of, and the program has no name and no prior pointer for it.
    // Giving it a `Temporary` identity rather than a symbolic one is what lets
    // `AddressBase::proven_distinct` separate it from every other block, so a
    // read of one of its fields is framed across an unrelated store by
    // structure alone. A symbolic block would be separated from nothing, and a
    // load through it would then need aliasing evidence that no honest contract
    // about a returned struct can state.
    if interface.return_aggregate_layout().is_some() {
        return ProgramValue::typed_pointer(
            Address::verifier_temporary(variable),
            interface.return_type(),
        );
    }
    // A contract that `allocates(result, n)` returns a block the call
    // creates, so the result takes a heap identity, which
    // `AddressBase::proven_distinct` separates from every other block, as
    // it does `malloc`'s. Identities come from the kernel's one variable
    // allocator, so no other block has this one.
    if fresh && interface.return_type().is_pointer() {
        let identity = if interface.fresh_result_allocation_possibly_empty() {
            AddressBase::possibly_empty_heap_identity(variable.0)
        } else {
            variable.0
        };
        return ProgramValue::typed_pointer(
            Address::new(AddressBase::Heap(identity), AddressOffset::constant(0)),
            interface.return_type(),
        )
        .with_pointer_declared_object_class(interface.return_pointee_class());
    }
    symbolic_call_result(interface.return_type(), variable)
        .complete_word(Address::symbolic(variable))
        .with_pointer_declared_object_class(interface.return_pointee_class())
}

pub(crate) fn symbolic_call_result(program_type: ProgramType, variable: Variable) -> ProgramValue {
    match program_type {
        ProgramType::Parameter(name) => ProgramValue::Parameter(Box::new(AlgebraicTerm {
            algebraic_type: name.algebraic_type(),
            node: AlgebraicTermNode::Variable(variable),
        })),
        ProgramType::Void => ProgramValue::Void,
        // A `bool` is a binder of the kernel sort `Bool` (Stage 5), carried
        // as its cast (rule C1), so the binder is the parameter's own name.
        ProgramType::Bool => ProgramValue::bool_variable(variable),
        ProgramType::VoidPointer | ProgramType::VoidPointerPointer | ProgramType::Pointer => {
            ProgramValue::typed_pointer(Address::symbolic(variable), program_type)
        }
        ProgramType::Int8 => MachineIntegerType::Int8.symbolic_value(variable),
        ProgramType::Int16 => MachineIntegerType::Int16.symbolic_value(variable),
        ProgramType::Int32 => MachineIntegerType::Int32.symbolic_value(variable),
        ProgramType::UInt8 => MachineIntegerType::UInt8.symbolic_value(variable),
        ProgramType::UInt16 => MachineIntegerType::UInt16.symbolic_value(variable),
        ProgramType::UInt32 => MachineIntegerType::UInt32.symbolic_value(variable),
        ProgramType::Int64 => MachineIntegerType::Int64.symbolic_value(variable),
        ProgramType::UInt64 => MachineIntegerType::UInt64.symbolic_value(variable),
        ProgramType::Int128 => MachineIntegerType::Int128.symbolic_value(variable),
        ProgramType::UInt128 => MachineIntegerType::UInt128.symbolic_value(variable),
        ProgramType::Float32 => crate::kernel::float32(OldMachineTerm::var(variable)),
        ProgramType::Float64 => crate::kernel::float64(OldMachineTerm::var(variable)),
        ProgramType::Int8Pointer | ProgramType::Int8PointerPointer => {
            ProgramValue::typed_pointer(Address::symbolic(variable), program_type)
        }
        ProgramType::ParameterPointer(_)
        | ProgramType::Int16Pointer
        | ProgramType::UInt16Pointer
        | ProgramType::Int32Pointer
        | ProgramType::UInt8Pointer
        | ProgramType::UInt32Pointer
        | ProgramType::Int128Pointer
        | ProgramType::Int64Pointer
        | ProgramType::UInt128Pointer
        | ProgramType::UInt64Pointer
        | ProgramType::Int16PointerPointer
        | ProgramType::UInt16PointerPointer
        | ProgramType::Int32PointerPointer
        | ProgramType::UInt8PointerPointer
        | ProgramType::UInt32PointerPointer
        | ProgramType::Int128PointerPointer
        | ProgramType::Int64PointerPointer
        | ProgramType::UInt128PointerPointer
        | ProgramType::UInt64PointerPointer
        | ProgramType::Float32Pointer
        | ProgramType::Float64Pointer
        | ProgramType::Float32PointerPointer
        | ProgramType::Float64PointerPointer => {
            ProgramValue::typed_pointer(Address::symbolic(variable), program_type)
        }
        ProgramType::FunctionPointer(_) => {
            ProgramValue::typed_pointer(Address::symbolic_function(variable), program_type)
        }
        // A slice named by one variable names its element count from it
        // (`design/rust-slice-values.md`, step 2b-iii-a): the thin part is the
        // variable's address, as for a thin pointer, and the count is the
        // variable's count, so the one name gives both components.
        ProgramType::SlicePointer(element) => ProgramValue::Pointer(
            Pointer::new(Address::symbolic(variable), element.thin_pointer_type())
                .with_element_count_variable(variable.element_count())
                .with_type(program_type),
        ),
        ProgramType::Int8Array(_) => {
            unreachable!("C functions cannot return array values")
        }
        ProgramType::Int32Array(_)
        | ProgramType::UInt8Array(_)
        | ProgramType::Int16Array(_)
        | ProgramType::UInt16Array(_)
        | ProgramType::UInt32Array(_)
        | ProgramType::Int128Array(_)
        | ProgramType::Int64Array(_)
        | ProgramType::UInt128Array(_)
        | ProgramType::UInt64Array(_)
        | ProgramType::Float32Array(_)
        | ProgramType::Float64Array(_) => {
            unreachable!("C functions cannot return array values")
        }
        ProgramType::PointerArray(_, _) => {
            unreachable!("C functions cannot return array values")
        }
    }
}

pub(in crate::kernel) fn add_memory_store_obligation(
    state: &ExecutionState,
    pointer: &Address,
    value: &CertifiedStoreValue,
    mut obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Option<Vec<ProofObligation>> {
    let memory = state.memory();
    if memory.can_store_concretely(pointer, value) {
        return Some(obligations);
    }

    add_proof_obligation(
        &mut obligations,
        assumptions,
        Proposition::MemoryCanStore {
            memory: memory.clone(),
            point: state.memory_point(),
            pointer: pointer.clone(),
            byte_width: value.byte_width(),
        },
    )?;
    Some(obligations)
}

/// Native compatibility for builtin operations whose argument descriptors
/// remain native. Runtime function calls use the retained carrier directly.
pub(in crate::kernel) fn evaluate_program_arguments_paths(
    state: &ExecutionState,
    arguments: &[ProgramExpression],
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
    environment: Option<&ExecutionEnvironment>,
) -> ExecutionResult<Vec<ArgumentsPath>> {
    Ok(evaluate_retained_program_arguments_paths(
        state,
        arguments,
        assumptions,
        budget,
        environment,
    )?
    .into_iter()
    .map(|path| ArgumentsPath {
        values: path
            .values
            .into_iter()
            .map(ExecutionValue::into_native)
            .collect(),
        outcome: path.outcome,
        facts: path.facts,
        obligations: path.obligations,
    })
    .collect())
}

pub(in crate::kernel) fn evaluate_retained_program_arguments_paths<'a>(
    state: &ExecutionState,
    arguments: impl IntoIterator<Item = &'a ProgramExpression>,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
    environment: Option<&ExecutionEnvironment>,
) -> ExecutionResult<Vec<ArgumentsPath<ExecutionValue>>> {
    let mut paths = vec![ArgumentsPath {
        values: Vec::new(),
        outcome: None,
        facts: Vec::new().into(),
        obligations: Vec::new(),
    }];

    for argument in arguments {
        let mut next_paths = Vec::new();
        for path in paths {
            if path.outcome.is_some() {
                next_paths.push(path);
                continue;
            }

            let argument_assumptions =
                assumptions_with_path_context(assumptions, &path.facts, &path.obligations);
            let mut successors = crate::kernel::eval::evaluate_expression_value_paths(
                state,
                argument,
                &argument_assumptions,
                budget,
            )?
            .into_iter()
            .peekable();
            let mut accumulated = path.values;
            while let Some(argument_path) = successors.next() {
                let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations(
                    &path.facts,
                    &path.obligations,
                    &argument_path.facts,
                    &argument_path.obligations,
                    assumptions,
                ) else {
                    continue;
                };

                // Only a fork needs a copy of the values already evaluated.
                let mut values = if successors.peek().is_some() {
                    accumulated.clone()
                } else {
                    std::mem::take(&mut accumulated)
                };
                match argument_path.outcome {
                    ExpressionOutcome::Value(value) => {
                        let value = if matches!(argument, ProgramExpression::FunctionAddress(_)) {
                            let typed = type_function_address_value(
                                argument,
                                value.native().into_owned(),
                                environment,
                            );
                            value.retain_checked_pointer(typed)
                        } else {
                            value
                        };
                        values.push(value);
                        next_paths.push(ArgumentsPath {
                            values,
                            outcome: None,
                            facts,
                            obligations,
                        });
                    }
                    ExpressionOutcome::UndefinedBehavior(undefined_behavior) => {
                        next_paths.push(ArgumentsPath {
                            values,
                            outcome: Some(FunctionOutcome::UndefinedBehavior(undefined_behavior)),
                            facts,
                            obligations,
                        })
                    }
                    ExpressionOutcome::RuntimeError(error) => next_paths.push(ArgumentsPath {
                        values,
                        outcome: Some(FunctionOutcome::RuntimeError(error)),
                        facts,
                        obligations,
                    }),
                }
            }
        }
        budget.check_path_width(next_paths.len())?;
        paths = next_paths;
    }

    budget.check_path_width(paths.len())?;
    Ok(paths)
}

pub(super) fn type_function_address_value(
    expression: &ProgramExpression,
    value: ProgramValue,
    environment: Option<&ExecutionEnvironment>,
) -> ProgramValue {
    let ProgramExpression::FunctionAddress(name) = expression else {
        return value;
    };
    let Some(environment) = environment else {
        return value;
    };
    let Some(function) = environment.get_function(name) else {
        return value;
    };
    match value {
        ProgramValue::Pointer(pointer)
            if pointer.base.is_function()
                && pointer.program_type()
                    == ProgramType::FunctionPointer(CallbackSignature::UNSPECIFIED) =>
        {
            // Return and parameter qualifications belong to the callback
            // signature, not to the function-pointer object's pointee view.
            ProgramValue::typed_pointer(pointer.into_pointer(), function.function_pointer_type())
        }
        value => value,
    }
}

pub(super) fn argument_binding_error(
    function: &ProgramFunction,
    values: &[ProgramValue],
) -> String {
    contract_argument_binding_error(function.contract_interface(), function.name(), values)
}

pub(super) fn contract_argument_binding_error(
    interface: &FunctionContractInterface,
    name: &str,
    values: &[ProgramValue],
) -> String {
    if interface
        .parameters()
        .iter()
        .zip(values)
        .any(|(parameter, value)| {
            matches!(
                (parameter.program_type(), value),
                (ProgramType::FunctionPointer(expected), ProgramValue::Pointer(actual))
                    if actual.base.is_function()
                        && actual.program_type() != ProgramType::FunctionPointer(expected)
            )
        })
    {
        format!(
            "incompatible signature for function pointer argument to {}",
            name
        )
    } else if let Some(parameter) =
        interface
            .parameters()
            .iter()
            .zip(values)
            .find_map(|(parameter, value)| {
                let ProgramValue::Pointer(pointer) = value else {
                    return None;
                };
                (parameter.aggregate_layout().is_some()
                    && pointer.base.prepared_argument_binding().is_none()
                    && pointer.base != AddressBase::ExternalArgument)
                    .then_some(parameter)
            })
    {
        format!(
            "could not bind arguments for {name}: its by-value aggregate argument `{}` is not a parameter object prepared before the call (a frontend defect)",
            parameter.name()
        )
    } else {
        format!("could not bind arguments for {name}")
    }
}

/// A function-level path carries the loadability of its own string literals
/// across the call boundary. This is intentionally derived from the function
/// metadata rather than by scanning all read-only memory, so a call summary
/// cannot accidentally certify an unrelated block.
pub(super) fn append_string_literal_loadable_facts(
    function: &ProgramFunction,
    outcome: &FunctionOutcome,
    facts: &mut ExecutionFacts,
) {
    let state = match outcome {
        FunctionOutcome::Return { state, .. } | FunctionOutcome::Throw { state, .. } => state,
        _ => return,
    };
    for literal in function.string_literals() {
        let base = SymbolicMemory::string_literal_pointer(literal.identity(), literal.bytes());
        let proposition = Proposition::MemoryLoadable {
            point: state.memory_point(),
            memory: state.memory().clone(),
            base,
            bytes: (OldMachineTerm::constant(literal.bytes().len() as u32)).into(),
            wide: false,
        };
        if !facts.iter().any(|fact| fact.proposition() == &proposition) {
            facts.push(ExecutionPureFact::certified(proposition));
        }
    }
}

/// The only aggregate arguments whose constructor has already initialized
/// the parameter object itself are frontend-created prepared destinations.
/// Verify the address is the caller's live destination, so an ordinary
/// by-value copy inside the callee cannot reuse its parameter.
pub(super) fn is_prepared_aggregate_argument(
    caller: &ExecutionState,
    address: &Address,
    layout: &AggregateLayout,
) -> bool {
    let Some(binding) = address.base.prepared_argument_binding() else {
        return false;
    };
    let name = BindingName::from(binding.clone());
    crate::instrumentation::record_deterministic_work(1);
    caller.locals.slot(&name) == Some(address)
        && caller.locals.aggregate_layout(&name) == Some(layout)
        && caller.memory().has_block(&address.base)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AggregateArgumentBinding {
    Call,
    ProofEntry,
    IntroduceProofInputs,
}

/// A top-level execution's arguments as an external caller passes them:
/// each by-value aggregate argument that is not already a prepared object
/// is copied into one in `state`, before the call, as a frontend prepares a
/// program call's. The call then receives the objects and is one transition.
pub(in crate::kernel) fn prepare_external_aggregate_arguments(
    state: &ExecutionState,
    function: &ProgramFunction,
    mut arguments: Vec<ProgramExpression>,
) -> (ExecutionState, Vec<ProgramExpression>) {
    let mut state = state.clone();
    for (index, parameter) in function.parameters().iter().enumerate() {
        let Some(layout) = parameter.aggregate_layout() else {
            continue;
        };
        let Some(pointer) = arguments
            .get(index)
            .and_then(ProgramExpression::pointer_literal)
        else {
            continue;
        };
        if pointer.is_null()
            || pointer.base == AddressBase::ExternalArgument
            || is_prepared_aggregate_argument(&state, pointer.address(), layout)
        {
            continue;
        }
        let Ok(ordinal) = u32::try_from(index) else {
            continue;
        };
        let name = BindingName::from(LocalBindingId::prepared_argument(
            crate::kernel::LocalFunctionId::new(None, "external caller".into()),
            ordinal,
        ));
        let slot = SymbolicMemory::frame_local_pointer(state.next_local_frame(), name.clone());
        register_block_alignment(&slot.base, layout.alignment_bytes());
        let memory = copy_aggregate_fields(
            state.memory().clone(),
            &state.program_point(),
            pointer.address(),
            &slot,
            layout,
        )
        .with_block(slot.base.clone(), layout.size());
        state.set_memory(memory);
        state
            .locals
            .set_aggregate_object_at(name, layout.clone(), slot.clone());
        arguments[index] =
            ProgramExpression::value(ProgramValue::typed_pointer(slot, ProgramType::UInt8Pointer));
    }
    (state, arguments)
}

pub(in crate::kernel) fn bind_program_function_arguments(
    caller_state: &ExecutionState,
    function: &ProgramFunction,
    values: &[impl ContractArgumentValue],
) -> Option<ExecutionState> {
    bind_program_function_arguments_with(caller_state, function, values, false).ok()
}

pub(super) fn bind_program_function_arguments_retained(
    caller_state: &ExecutionState,
    function: &ProgramFunction,
    values: &[ProgramValue],
    roots: &[ExecutionValue],
    obligations: &mut Vec<ProofObligation>,
) -> Option<ExecutionState> {
    bind_program_function_arguments_impl(
        caller_state,
        function,
        values,
        AggregateArgumentBinding::Call,
        Some(roots),
        Some(obligations),
    )
    .ok()
}

/// [`bind_program_function_arguments`], except that with `input_aggregates` each
/// by-value aggregate parameter's object is declared and not copied into:
/// it is the function's input itself, whose cells the producer of a proof's
/// entry names as their own entry values.
pub(in crate::kernel) fn bind_program_function_arguments_with(
    caller_state: &ExecutionState,
    function: &ProgramFunction,
    values: &[impl ContractArgumentValue],
    input_aggregates: bool,
) -> Result<ExecutionState, EntryBindingRefusal> {
    let binding = if input_aggregates {
        AggregateArgumentBinding::IntroduceProofInputs
    } else {
        AggregateArgumentBinding::ProofEntry
    };
    bind_program_function_arguments_impl(caller_state, function, values, binding, None, None)
}

fn bind_program_function_arguments_impl(
    caller_state: &ExecutionState,
    function: &ProgramFunction,
    values: &[impl ContractArgumentValue],
    aggregate_binding: AggregateArgumentBinding,
    roots: Option<&[ExecutionValue]>,
    obligations: Option<&mut Vec<ProofObligation>>,
) -> Result<ExecutionState, EntryBindingRefusal> {
    // Preserve the value-only representation for parameters whose addresses
    // never escape. Besides avoiding unnecessary memory cells, this
    // keeps ordinary call summaries unchanged. A frame is needed only when
    // the function body actually contains an address-taking expression for a
    // parameter.
    let address_taken = function.address_taken_locals();
    let address_taken_parameters = function
        .parameters()
        .iter()
        // Taking the address of a pointer parameter's pointee (for example
        // `&p[1]`) mentions `p` while addressing the pointed-to object, not the
        // parameter object itself. A volatile pointer parameter is different:
        // its own object is the access, so it needs an address-backed slot for
        // the volatile event to name.
        .filter(|parameter| {
            (address_taken.contains(parameter.binding_name()) || parameter.is_volatile())
                && (parameter.is_volatile() && parameter.program_type().is_pointer()
                    || matches!(
                        parameter.program_type(),
                        ProgramType::Int8
                            | ProgramType::Int16
                            | ProgramType::Int32
                            | ProgramType::UInt8
                            | ProgramType::UInt16
                            | ProgramType::UInt32
                            | ProgramType::Float32
                            | ProgramType::Float64
                    ))
        })
        .map(|parameter| parameter.binding_name())
        .collect::<BTreeSet<_>>();
    let frame = caller_state.next_local_frame();
    let has_aggregate_parameters = function
        .parameters()
        .iter()
        .any(|parameter| parameter.aggregate_layout().is_some());
    // The frame is the caller's state at the call, seen through the callee's
    // parameter names: it stands at the caller's point.
    let mut callee_state = ExecutionState::at_state(caller_state)
        .with_resource_context(caller_state.resources.clone())
        .with_next_local_frame(
            if address_taken_parameters.is_empty() && !has_aggregate_parameters {
                frame
            } else {
                frame.saturating_add(1)
            },
        )
        .with_next_local_lifetime(caller_state.next_local_lifetime())
        // The body below declares its locals into the caller's memory with
        // this fresh locals map, which cannot see the caller's objects. Pass
        // down whether there are any to collide with, so each declaration
        // that could take a caller's `local:<name>` takes its own identity
        // instead. A frame that has bound nothing owns nothing, which is what
        // makes the outermost one answer no.
        .with_enclosing_frame_holds_locals(
            caller_state.enclosing_frame_holds_locals() || !caller_state.locals.is_empty(),
        );
    callee_state.mutex_ledger = caller_state.mutex_ledger.clone();
    callee_state.mutex_input_reservations = caller_state.mutex_input_reservations.clone();
    callee_state.opaque_mutex_acquisitions = caller_state.opaque_mutex_acquisitions.clone();
    callee_state.named_mutex_authorities = caller_state.named_mutex_authorities.clone();
    // The caller's outstanding workers stay outstanding across the call. A
    // callee cannot join them (each completion right names the caller's borrow
    // participant), and returning its ledger must not erase their rights or
    // the population changes they defer to join.
    callee_state.thread_ledger = caller_state.thread_ledger.clone();
    // The frame goes on from the caller's path, with the mints it made and
    // the origins of the model fields they drew.
    callee_state.mint_log = caller_state.mint_log.clone();
    callee_state.preserves_mutex_protocols = caller_state.preserves_mutex_protocols
        || preserves_mutex_protocols(function.contract_interface());
    callee_state.population_access = caller_state.population_access.clone();
    callee_state.observed_population_families = caller_state.observed_population_families.clone();
    Arc::make_mut(&mut callee_state.population_effects).creation = caller_state
        .population_effects
        .creation
        .as_ref()
        .map(|events| events.enter_call());
    // A function entry is a lexical/frame rebind, not an authority reset.
    // Preserve an already-active candidate borrow through calls whose resource
    // interface is empty; the resource-transfer planner may replace these
    // fields with a checked callee participant when it lends new views.
    callee_state.borrow_ledger = caller_state.borrow_ledger.clone();
    callee_state.borrow_participant = caller_state.borrow_participant;
    callee_state = initialize_program_function_globals(&callee_state, function);
    // The incoming aggregate fields stand for values the caller already
    // supplied. Keep their reads at a recorded point before the synthetic
    // input objects exist, so pointer provenance retains that ordering.
    if aggregate_binding == AggregateArgumentBinding::IntroduceProofInputs
        && callee_state.program_point().id().is_none()
    {
        let start = ProgramPoint::starting_at(callee_state.memory());
        *callee_state.path_link_mut() = start.path_link().clone();
    }
    for (index, (parameter, value)) in function.parameters().iter().zip(values).enumerate() {
        if let Some(layout) = parameter.aggregate_layout() {
            let pointer = value.pointer().ok_or(EntryBindingRefusal::Unbound)?;
            if pointer.is_null() {
                return Err(EntryBindingRefusal::Unbound);
            }
            let source = pointer.address().clone();
            if aggregate_binding == AggregateArgumentBinding::ProofEntry
                && let Some(
                    input @ LocalBinding::AggregateObject {
                        layout: input_layout,
                        slot,
                        proof_input_for: Some(owner),
                        ..
                    },
                ) = caller_state.locals.binding(parameter.binding_name())
                && owner.as_ref() == function.name()
                && slot == &source
                && input_layout == layout
                && caller_state.memory().has_block(&slot.base)
            {
                // Requirement lowering has already named this object's identity.
                // Carry the existing binding so entry and exit use that identity.
                callee_state
                    .locals
                    .insert_binding(parameter.binding_name().clone(), input.clone());
                let owner = private_aggregate_storage_owner(source, layout);
                if callee_state.resources.exact_count(&owner) == 0 {
                    callee_state.resources =
                        callee_state.resources.clone().unchecked_with_fact(owner);
                }
                continue;
            }
            if is_prepared_aggregate_argument(caller_state, &source, layout) {
                callee_state.locals.set_aggregate_object_at(
                    parameter.binding_name().clone(),
                    layout.clone(),
                    source,
                );
                continue;
            }
            // A call receives a by-value aggregate as the object its frontend
            // prepared before the call, so the call is one transition. Only a
            // proof's entry builds its own input objects here.
            if aggregate_binding == AggregateArgumentBinding::Call {
                return Err(EntryBindingRefusal::Unbound);
            }
            let slot = SymbolicMemory::frame_local_pointer(frame, parameter.binding_name());
            register_block_alignment(&slot.base, layout.alignment_bytes());
            // A proof's input object holds its own entry values: each field
            // is the read of that field before the object is declared, so
            // the value has the parameter's own spelling and no other
            // object stands behind it.
            let source = if aggregate_binding == AggregateArgumentBinding::IntroduceProofInputs {
                slot.clone()
            } else {
                register_aggregate_argument_source(&slot.base, &source);
                source
            };
            // Preserve the caller's memory state for symbolic source
            // loads. Declaring the destination first would make an unknown
            // external field load depend on the callee's fresh block and
            // prevent entry facts from relating it to the caller's value.
            callee_state.set_memory(copy_aggregate_fields(
                callee_state.memory().clone(),
                &callee_state.program_point(),
                &source,
                &slot,
                layout,
            ));
            callee_state.set_memory(
                callee_state
                    .memory()
                    .clone()
                    .with_block(slot.base.clone(), layout.size()),
            );
            callee_state.locals.set_aggregate_object_at(
                parameter.binding_name().clone(),
                layout.clone(),
                slot.clone(),
            );
            // A by-value parameter owns its fresh private bytes, just as an
            // aggregate local does. This grants no authority over pointers
            // stored inside it or over the caller's original object.
            callee_state.resources = callee_state
                .resources
                .clone()
                .unchecked_with_fact(private_aggregate_storage_owner(slot, layout));
            continue;
        }
        let value = match roots.and_then(|roots| roots.get(index)) {
            Some(source) => {
                let converted = coerce_program_function_argument_without_obligations(
                    value.written(),
                    parameter,
                )
                .ok_or(EntryBindingRefusal::Unbound)?
                .with_pointer_declared_object_class(parameter.pointee_class());
                source.retain_coerced_argument(converted)
            }
            None => value
                .coerced(parameter)
                .ok_or(EntryBindingRefusal::Unbound)?,
        };
        if address_taken_parameters.contains(parameter.binding_name()) {
            let slot = SymbolicMemory::frame_local_pointer(frame, parameter.binding_name());
            register_block_alignment(&slot.base, parameter.program_type().abi_alignment());
            callee_state.set_memory(
                callee_state
                    .memory()
                    .clone()
                    .with_block(slot.base.clone(), value.byte_width())
                    .store_retained(slot.clone(), value.clone()),
            );
            callee_state
                .locals
                .set_retained_typed_qualified_with_all_qualifiers(
                    parameter.binding_name().clone(),
                    value,
                    parameter.program_type(),
                    slot,
                    parameter.is_volatile(),
                    parameter.pointee_is_volatile(),
                    parameter.is_constant(),
                    parameter.pointee_is_constant(),
                );
        } else {
            callee_state
                .locals
                .set_retained_typed_qualified_with_all_qualifiers(
                    parameter.binding_name().clone(),
                    value,
                    parameter.program_type(),
                    SymbolicMemory::value_parameter_pointer(parameter.binding_name()),
                    parameter.is_volatile(),
                    parameter.pointee_is_volatile(),
                    parameter.is_constant(),
                    parameter.pointee_is_constant(),
                );
        }
    }
    // A contract's value parameters, such as `let n: uint64;`, follow the
    // C arguments when a proof is entered: at fresh values, as the C
    // parameters are, so the proof holds for every value.
    let value_parameters = function.contract_interface().value_parameters();
    let c_count = function.parameters().len();
    if !value_parameters.is_empty() && values.len() == c_count + value_parameters.len() {
        super::super::api::bind_contract_value_parameters(
            &mut callee_state,
            value_parameters,
            &values[c_count..],
        );
    }
    construction_return::bind(
        caller_state,
        function.contract_interface(),
        &mut callee_state,
        obligations,
    )?;
    Ok(callee_state)
}

/// Binds only the locals needed to instantiate a body-independent contract
/// interface. This intentionally does not inspect a statement body or collect
/// address-taken locals. A direct application can additionally supply its
/// concrete declaration identity so global and static names in the interface
/// resolve to the program's stable storage; that identity is not body-proof
/// evidence. Named callbacks supply no concrete storage.
pub(super) fn bind_contract_arguments(
    caller_state: &ExecutionState,
    interface: &FunctionContractInterface,
    values: &VerifiedCallArguments,
    storage: Option<&ProgramFunction>,
    roots: &[ExecutionValue],
    obligations: &mut Vec<ProofObligation>,
) -> Option<ExecutionState> {
    let native = values.native_values();
    if native.map_or(roots.len(), <[_]>::len) != interface.parameters().len() {
        return None;
    }
    let frame = caller_state.next_local_frame();
    let has_aggregate_parameters = interface
        .parameters()
        .iter()
        .any(|parameter| parameter.aggregate_layout().is_some());
    // The frame is the caller's state at the call, seen through the callee's
    // parameter names: it stands at the caller's point.
    let mut callee_state = ExecutionState::at_state(caller_state)
        .with_resource_context(caller_state.resources.clone())
        .with_next_local_frame(if has_aggregate_parameters {
            frame.saturating_add(1)
        } else {
            frame
        })
        .with_next_local_lifetime(caller_state.next_local_lifetime())
        .with_enclosing_frame_holds_locals(
            caller_state.enclosing_frame_holds_locals() || !caller_state.locals.is_empty(),
        );
    callee_state.mutex_ledger = caller_state.mutex_ledger.clone();
    callee_state.mutex_input_reservations = caller_state.mutex_input_reservations.clone();
    callee_state.opaque_mutex_acquisitions = caller_state.opaque_mutex_acquisitions.clone();
    callee_state.named_mutex_authorities = caller_state.named_mutex_authorities.clone();
    // The caller's outstanding workers stay outstanding across the call. A
    // callee cannot join them (each completion right names the caller's borrow
    // participant), and returning its ledger must not erase their rights or
    // the population changes they defer to join.
    callee_state.thread_ledger = caller_state.thread_ledger.clone();
    // The frame goes on from the caller's path, with the mints it made and
    // the origins of the model fields they drew.
    callee_state.mint_log = caller_state.mint_log.clone();
    callee_state.preserves_mutex_protocols =
        caller_state.preserves_mutex_protocols || preserves_mutex_protocols(interface);
    callee_state.population_access = caller_state.population_access.clone();
    callee_state.observed_population_families = caller_state.observed_population_families.clone();
    Arc::make_mut(&mut callee_state.population_effects).creation = caller_state
        .population_effects
        .creation
        .as_ref()
        .map(|events| events.enter_call());
    callee_state.borrow_ledger = caller_state.borrow_ledger.clone();
    callee_state.borrow_participant = caller_state.borrow_participant;
    if let Some(function) = storage {
        callee_state = initialize_callee_globals(&callee_state, function);
    }
    for (index, parameter) in interface.parameters().iter().enumerate() {
        let value = native.map(|values| &values[index]);
        if let Some(layout) = parameter.aggregate_layout() {
            let Some(ProgramValue::Pointer(pointer)) = value else {
                return None;
            };
            if pointer.is_null() {
                return None;
            }
            let source = pointer.address().clone();
            if is_prepared_aggregate_argument(caller_state, &source, layout) {
                callee_state.locals.set_aggregate_object_at(
                    parameter.binding_name().clone(),
                    layout.clone(),
                    source,
                );
                continue;
            }
            // A program call receives a by-value aggregate as the object its
            // frontend prepared before the call, so the call is one
            // transition. Only an external argument, which no program region
            // passes, is copied here.
            if source.base != AddressBase::ExternalArgument {
                return None;
            }
            let slot = SymbolicMemory::frame_local_pointer(frame, parameter.binding_name());
            register_block_alignment(&slot.base, layout.alignment_bytes());
            // Argument preparation checked the read in the caller. The fresh
            // callee slot and any earlier parameter copies leave caller storage
            // intact, so use that point for the uncached source fields.
            let caller_point = caller_state.program_point();
            callee_state.set_memory(copy_aggregate_fields_from(
                callee_state.memory().clone(),
                &callee_state.program_point(),
                &source,
                &slot,
                layout,
                Some(&caller_point),
            ));
            callee_state.set_memory(
                callee_state
                    .memory()
                    .clone()
                    .with_block(slot.base.clone(), layout.size()),
            );
            callee_state.locals.set_aggregate_object_at(
                parameter.binding_name().clone(),
                layout.clone(),
                slot,
            );
            continue;
        }
        let root = roots.get(index);
        let value = if let Some(value) = value {
            let value = coerce_program_function_argument_without_obligations(value, parameter)?
                .with_pointer_declared_object_class(parameter.pointee_class());
            match root {
                Some(source)
                    if parameter.program_type() == ProgramType::UInt32
                        && source.program_type() == ProgramType::UInt32
                        && source.shared().is_some() =>
                {
                    source.clone()
                }
                Some(source) => source.retain_coerced_argument(value),
                None => ExecutionValue::from(value),
            }
        } else {
            root?.clone()
        };
        callee_state
            .locals
            .set_retained_typed_qualified_with_all_qualifiers(
                parameter.binding_name().clone(),
                value,
                parameter.program_type(),
                SymbolicMemory::value_parameter_pointer(parameter.binding_name()),
                parameter.is_volatile(),
                parameter.pointee_is_volatile(),
                parameter.is_constant(),
                parameter.pointee_is_constant(),
            );
    }
    construction_return::bind(
        caller_state,
        interface,
        &mut callee_state,
        Some(obligations),
    )
    .ok()?;
    Some(callee_state)
}

pub(super) fn coerce_program_function_argument_without_obligations(
    value: &ProgramValue,
    parameter: &ProgramParameter,
) -> Option<ProgramValue> {
    coerce_contract_argument_without_obligations(value, parameter)
}

pub(super) fn coerce_contract_argument_without_obligations(
    value: &ProgramValue,
    parameter: &ProgramParameter,
) -> Option<ProgramValue> {
    let mut obligations = Vec::new();
    let value = coerce_program_value_to_type(
        value.clone(),
        parameter.program_type(),
        &mut obligations,
        &PureFactContext::new(),
    )?;
    obligations.is_empty().then_some(value)
}

pub(super) fn coerce_program_function_arguments(
    function: &ProgramFunction,
    values: &[ProgramValue],
    existing_obligations: &[ProofObligation],
    assumptions: &PureFactContext,
) -> Option<(Vec<ProgramValue>, Vec<ProofObligation>)> {
    coerce_contract_arguments(
        function.contract_interface(),
        values,
        existing_obligations,
        assumptions,
    )
}

pub(super) fn coerce_contract_arguments(
    interface: &FunctionContractInterface,
    values: &[ProgramValue],
    existing_obligations: &[ProofObligation],
    assumptions: &PureFactContext,
) -> Option<(Vec<ProgramValue>, Vec<ProofObligation>)> {
    if values.len() != interface.parameters().len() {
        return None;
    }
    let mut obligations = existing_obligations.to_vec();
    let mut coerced = Vec::with_capacity(values.len());
    for (parameter, value) in interface.parameters().iter().zip(values) {
        if parameter.aggregate_layout().is_some() {
            coerced.push(value.clone());
        } else {
            // A contract stated over one integer type's cells accepts a
            // pointer to the other signedness of the same width: C11 6.5p7
            // lets either read the object, and loads read a cell of either
            // signedness through either type (`ProgramType::read_cell`). This is
            // how a byte contract such as `strlen`'s serves a signed plain
            // `char *`.
            let value = match value {
                ProgramValue::Pointer(pointer)
                    if parameter.program_type() != pointer.program_type()
                        && parameter
                            .program_type()
                            .is_signedness_view_of(pointer.program_type()) =>
                {
                    ProgramValue::Pointer(pointer.clone().with_type(parameter.program_type()))
                }
                value => value.clone(),
            };
            coerced.push(coerce_program_value_to_type(
                value,
                parameter.program_type(),
                &mut obligations,
                assumptions,
            )?);
        }
    }
    Some((coerced, obligations))
}

#[cfg(test)]
mod retained_result_scaling_tests {
    include!("../../scaling_tests/kernel/functions/call_arguments/tests.rs");
}

#[cfg(test)]
mod pointer_argument_tests {
    use super::*;

    #[test]
    fn algebraic_arguments_returns_and_caller_results_keep_roots() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = TypeParameterName::intern("ArgumentAlgebraicT");
        let root = KernelTermImport::default().algebraic(&AlgebraicTerm {
            algebraic_type: ty.algebraic_type(),
            node: AlgebraicTermNode::PureFunctionApplication {
                name: "algebraic_argument".into(),
                arguments: vec![],
            },
        });
        let source = ExecutionValue::Shared(root.clone());
        let native = source.clone().into_native();
        let function = program_function(
            ProgramType::Parameter(ty),
            "identity",
            vec![program_parameter("x", ProgramType::Parameter(ty))],
            program_return(crate::kernel::program_expression::variable("x")),
        );
        let state = ExecutionState::new();
        let callee = bind_program_function_arguments_retained(
            &state,
            &function,
            std::slice::from_ref(&native),
            std::slice::from_ref(&source),
            &mut Vec::new(),
        )
        .unwrap();
        let bound = callee.locals.get("x").unwrap();
        assert_eq!(bound.shared(), Some(&root));
        let legacy =
            bind_program_function_arguments(&state, &function, std::slice::from_ref(&native))
                .unwrap();
        assert_eq!(bound, legacy.locals.get("x").unwrap());
        let returned = coerce_retained_function_return_value(
            bound.clone(),
            &function,
            &mut vec![],
            &PureFactContext::new(),
        )
        .unwrap();
        assert_eq!(returned.shared(), Some(&root));
        let mut caller = ExecutionState::new();
        set_function_result(&mut caller, &function, returned.clone());
        assert_eq!(
            caller.locals.get(CONTRACT_RESULT).unwrap().shared(),
            Some(&root)
        );
        crate::kernel::loops::assign_call_result(
            &mut caller,
            &("received").into(),
            returned,
            &mut vec![],
            &PureFactContext::new(),
        )
        .unwrap();
        assert_eq!(caller.locals.get("received").unwrap().shared(), Some(&root));
    }

    #[test]
    fn float_arguments_returns_and_caller_results_keep_roots() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [
            crate::kernel::KernelFloatType::Float32,
            crate::kernel::KernelFloatType::Float64,
        ] {
            let root = KernelTerm::float_call(format, "float_argument".into(), vec![]);
            let source = ExecutionValue::Shared(root.clone());
            let native = source.clone().into_native();
            let function = program_function(
                format.program_type(),
                "identity",
                vec![program_parameter("x", format.program_type())],
                program_return(crate::kernel::program_expression::variable("x")),
            );
            let state = ExecutionState::new();
            let callee = bind_program_function_arguments_retained(
                &state,
                &function,
                std::slice::from_ref(&native),
                std::slice::from_ref(&source),
                &mut Vec::new(),
            )
            .unwrap();
            let bound = callee.locals.get("x").unwrap();
            assert_eq!(bound.shared(), Some(&root));
            let legacy =
                bind_program_function_arguments(&state, &function, std::slice::from_ref(&native))
                    .unwrap();
            assert_eq!(bound, legacy.locals.get("x").unwrap());
            let returned = coerce_retained_function_return_value(
                bound.clone(),
                &function,
                &mut vec![],
                &PureFactContext::new(),
            )
            .unwrap();
            assert_eq!(returned.shared(), Some(&root));
            let mut caller = ExecutionState::new();
            set_function_result(&mut caller, &function, returned.clone());
            assert_eq!(
                caller.locals.get(CONTRACT_RESULT).unwrap().shared(),
                Some(&root)
            );
            crate::kernel::loops::assign_call_result(
                &mut caller,
                &("received").into(),
                returned,
                &mut vec![],
                &PureFactContext::new(),
            )
            .unwrap();
            assert_eq!(caller.locals.get("received").unwrap().shared(), Some(&root));
        }
    }

    #[test]
    fn boolean_arguments_returns_and_caller_results_keep_roots() {
        let _session = crate::kernel::VerificationSession::enter();
        let root = KernelTermImport::default().boolean_call(&SharedPureApplication::intern(
            "boolean_argument".into(),
            vec![],
        ));
        let source = ExecutionValue::Shared(root.clone());
        let native = source.clone().into_native();
        let function = program_function(
            ProgramType::Bool,
            "identity",
            vec![program_parameter("x", ProgramType::Bool)],
            program_return(crate::kernel::program_expression::variable("x")),
        );
        let state = ExecutionState::new();
        let callee = bind_program_function_arguments_retained(
            &state,
            &function,
            std::slice::from_ref(&native),
            std::slice::from_ref(&source),
            &mut Vec::new(),
        )
        .unwrap();
        let bound = callee.locals.get("x").unwrap();
        assert_eq!(bound.shared(), Some(&root));
        let legacy =
            bind_program_function_arguments(&state, &function, std::slice::from_ref(&native))
                .unwrap();
        assert_eq!(bound, legacy.locals.get("x").unwrap());
        let returned = coerce_retained_function_return_value(
            bound.clone(),
            &function,
            &mut vec![],
            &PureFactContext::new(),
        )
        .unwrap();
        assert_eq!(returned.shared(), Some(&root));
        let mut caller = ExecutionState::new();
        set_function_result(&mut caller, &function, returned.clone());
        assert_eq!(
            caller.locals.get(CONTRACT_RESULT).unwrap().shared(),
            Some(&root)
        );
        crate::kernel::loops::assign_call_result(
            &mut caller,
            &("received").into(),
            returned,
            &mut vec![],
            &PureFactContext::new(),
        )
        .unwrap();
        assert_eq!(caller.locals.get("received").unwrap().shared(), Some(&root));
        // Changed-type coercion uses the existing native conversion result.
        let converted = crate::kernel::int32(OldMachineTerm::bool_literal_word(
            MachineIntegerType::Int32,
            true,
        ));
        assert_eq!(
            source
                .retain_coerced_argument(converted.clone())
                .into_native(),
            converted
        );
        let raw = ProgramValue::from_written_bool(OldMachineTerm::literal_word(
            MachineIntegerType::UInt8,
            2,
        ));
        assert_eq!(
            ExecutionValue::Native(raw.clone())
                .retain_coerced_argument(raw.clone())
                .into_native(),
            raw
        );
    }

    #[test]
    fn pointer_execution_arguments_keep_selected_roots_and_native_bindings() {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Pointer::new(
            Address::symbolic(Variable(1027100)),
            ProgramType::Int32Pointer,
        );
        let root = KernelTerm::shared_pointer_call(
            KernelTerm::checked_call(
                KernelType::Program(ProgramType::Int32Pointer),
                "argument_source".into(),
                vec![],
            ),
            pointer.shared().clone(),
        );
        let mut state = ExecutionState::new();
        state.locals.set_retained_typed_with_all_qualifiers(
            "p",
            ExecutionValue::Shared(root.clone()),
            ProgramType::Int32Pointer,
            false,
            false,
            false,
            false,
        );
        let arguments = evaluate_retained_program_arguments_paths(
            &state,
            &[crate::kernel::program_expression::variable("p")],
            &PureFactContext::new(),
            &mut ExecutionBudget::default(),
            None,
        )
        .unwrap();
        assert_eq!(arguments.len(), 1);
        assert!(arguments[0].outcome.is_none());
        assert_eq!(arguments[0].values[0].shared(), Some(&root));
        let function = program_function(
            ProgramType::Int32Pointer,
            "identity",
            vec![program_parameter("x", ProgramType::Int32Pointer)],
            program_return(crate::kernel::program_expression::variable("x")),
        );
        let native = vec![ProgramValue::Pointer(pointer)];
        let retained = bind_program_function_arguments_retained(
            &state,
            &function,
            &native,
            &arguments[0].values,
            &mut Vec::new(),
        )
        .unwrap();
        let legacy = bind_program_function_arguments(&state, &function, &native).unwrap();
        let retained = retained.locals.get("x").unwrap();
        let legacy = legacy.locals.get("x").unwrap();
        assert!(matches!(
            retained.shared().unwrap().node(),
            KernelTermNode::PointerCall { .. }
        ));
        assert_eq!(retained, legacy);
        assert!(
            retained
                .shared()
                .unwrap()
                .pointer_payload()
                .unwrap()
                .same_source_payload(&legacy.pointer().unwrap().shared().clone())
        );
    }

    // A pointer argument whose address spelling differs from its origin (a
    // cast word proven equal to an owned pointer keeps that owner's origin) must
    // keep the origin in the contract's argument view. Built from the address
    // alone, the view claims the spelling as its origin, and a contract argument
    // read through it fails the supplier's provenance check that the same access
    // at the call site passes.
    #[test]
    fn a_contract_argument_view_keeps_the_arguments_origin() {
        let _session = crate::kernel::VerificationSession::enter();
        let function = ProgramFunction::new(
            ProgramType::Int32Pointer,
            "callee",
            vec![program_parameter("old", ProgramType::Int32Pointer)],
            program_return(crate::kernel::program_expression::variable("old")),
        );
        let owner = Address::symbolic(Variable(918_001));
        let spelling = Address::symbolic(Variable(918_002));
        let argument =
            Pointer::new(owner.clone(), ProgramType::Int32Pointer).with_address(spelling.clone());
        assert_eq!(argument.address(), &spelling);
        assert_eq!(argument.provenance(), &owner);
        let state = with_contract_argument_views(
            &ExecutionState::new(),
            &function,
            &[ProgramValue::Pointer(argument)],
        );
        let views = state
            .resources()
            .facts()
            .iter()
            .filter_map(|fact| fact.memory_range())
            .filter(|range| range.base == spelling)
            .collect::<Vec<_>>();
        assert_eq!(views.len(), 1, "one argument view");
        assert_eq!(views[0].access_provenance().0, &owner);
    }
}

#[cfg(test)]
mod pointer_return_tests {
    use super::*;
    #[test]
    fn pointer_returns_keep_complete_payload() {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Pointer::new(
            Address::symbolic(Variable(1027400)),
            ProgramType::Int32Pointer,
        );
        let root = KernelTerm::shared_pointer_call(
            KernelTerm::checked_call(
                KernelType::Program(ProgramType::Int32Pointer),
                "source".into(),
                vec![],
            ),
            pointer.shared().clone(),
        );
        let plain = program_function(
            ProgramType::Int32Pointer,
            "result",
            Vec::new(),
            program_return(crate::kernel::program_expression::int32_literal(0)),
        );
        let retained = || StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
        let constant = plain.with_return_pointee_constant(true);
        let result = coerce_retained_function_return_value(
            retained(),
            &constant,
            &mut Vec::new(),
            &PureFactContext::new(),
        )
        .unwrap();
        assert_eq!(result.shared(), Some(&root));
        let expected = coerce_function_return_value(
            ProgramValue::Pointer(pointer),
            &constant,
            &mut Vec::new(),
            &PureFactContext::new(),
        )
        .unwrap();
        assert_eq!(result.native().as_ref(), &expected);
        let mut state = ExecutionState::new();
        set_function_result(&mut state, &constant, result.clone());
        let bound = state.locals.get(CONTRACT_RESULT).unwrap();
        assert!(bound.shared().is_some());
        state.locals.set_typed(
            "mutable",
            ProgramValue::typed_pointer(Address::null(), ProgramType::Int32Pointer),
            ProgramType::Int32Pointer,
        );
        crate::kernel::loops::assign_call_result(
            &mut state,
            &("fresh").into(),
            result,
            &mut Vec::new(),
            &PureFactContext::new(),
        )
        .unwrap();
        assert!(state.locals.get("fresh").unwrap().shared().is_some());
    }
}
