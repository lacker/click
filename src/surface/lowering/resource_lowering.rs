use super::*;
use crate::kernel::{OffsetTree, OffsetView};
use crate::kernel::{ResourceFieldSchema, ResourceTerm};

pub(in crate::surface) fn construction_result_layout(
    parsed: &crate::languages::interface::ImportedFunction,
) -> Option<&crate::kernel::AggregateLayout> {
    let interface = parsed.prelowered_kernel_function()?.contract_interface();
    (interface.aggregate_return_mode() == crate::kernel::AggregateReturnMode::Construction)
        .then(|| interface.return_aggregate_layout())
        .flatten()
}

/// The frontend's result object is an implicit in/out resource. Its authority
/// originates with the caller's storage, not with the destination binding.
pub(in crate::surface) fn construction_result_resource(
    parsed: &crate::languages::interface::ImportedFunction,
) -> Result<Option<ResourceSpec>, ClickError> {
    let Some(layout) = construction_result_layout(parsed) else {
        return Ok(None);
    };
    let result = crate::kernel::program_expression::variable(crate::kernel::CONTRACT_RESULT);
    let segment = match layout.size() {
        crate::kernel::LayoutSize::Bytes(size) => {
            if size > i32::MAX as u32 {
                return Err(ClickError::new(
                    "construction result exceeds the supported byte-range size",
                ));
            }
            MemorySegment::new(
                result,
                crate::kernel::program_expression::int32_literal(0),
                crate::kernel::program_expression::int32_literal(size),
            )
        }
        // A symbolic struct's result is its `sizeof` bytes, as a value of
        // the struct held whole reaches.
        crate::kernel::LayoutSize::Of(layout) => MemorySegment::new(
            crate::kernel::program_expression::cast(result, ProgramType::UInt8.ptr()),
            crate::kernel::program_expression::uint64_literal(0),
            layout.size_expression(),
        ),
    };
    Ok(Some(ResourceSpec::owned_memory(
        segment.with_element_width(1),
    )))
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::surface) struct ConcreteMemoryRangeSeed {
    pub(in crate::surface) base: Address,
    pub(in crate::surface) bytes: u32,
    pub(in crate::surface) element_width: u32,
    /// `None` denotes a range whose logical elements are aggregates, such as
    /// C structs. Those ranges are materialized one typed field at a time
    /// using `struct_layout`.
    pub(in crate::surface) element_type: Option<ProgramType>,
    pub(in crate::surface) struct_layout: Option<crate::languages::interface::RecordLayout>,
}

impl ConcreteMemoryRangeSeed {
    /// A typed element wider than the contract segment's stride, such as a
    /// pointer field owned as two `int32` halves, is one cell of its own
    /// width: seeding one per stride would overlap each with the next.
    fn with_element_cells(mut self) -> Self {
        if let Some(element_type) = self.element_type
            && self.struct_layout.is_none()
        {
            let width = element_type.byte_width();
            if width > self.element_width && width != 0 && self.bytes.is_multiple_of(width) {
                self.element_width = width;
            }
        }
        self
    }
}

// Input addresses from different function proofs must not share load/type
// metadata. Derive their identities from the function and parameter, so adding
// unrelated functions cannot change proof search order. This range lies above
// frontend/termination/callback names and below scalar loads: input addresses
// remain preferred canonical representatives. Hash collisions are reported,
// never resolved by allocation order or by aliasing two inputs.
const INPUT_VARIABLE_BASE: u64 = 1 << 34;
const INPUT_VARIABLE_CEILING: u64 = 1 << 40;
thread_local! {
    static INPUT_SCOPES: std::cell::RefCell<std::collections::HashMap<u64, String>> = Default::default();
    static INPUT_POINTER_PLACES: std::cell::RefCell<std::collections::HashMap<Variable, (u64, usize, crate::kernel::Pointer)>> = Default::default();
    static INPUT_VARIABLE_OWNERS: std::cell::RefCell<std::collections::HashMap<Variable, (u64, usize)>> = Default::default();
    static INPUT_VARIABLES: std::cell::RefCell<std::collections::HashMap<(u64, usize), Variable>> = Default::default();
}

pub(in crate::surface) fn input_scope(name: &str) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    name.hash(&mut hasher);
    let mut slot = hasher.finish();
    INPUT_SCOPES.with(|scopes| {
        let mut scopes = scopes.borrow_mut();
        loop {
            match scopes.get(&slot) {
                Some(known) if known == name => return slot,
                Some(_) => slot = slot.wrapping_add(1),
                None => {
                    scopes.insert(slot, name.to_string());
                    return slot;
                }
            }
        }
    })
}

/// Clears input metadata with the kernel's session tables. Content-based names
/// survive session resets; metadata about previous proofs does not.
pub(in crate::surface) fn reset_input_identities() {
    INPUT_SCOPES.with(|scopes| scopes.borrow_mut().clear());
    INPUT_POINTER_PLACES.with(|places| places.borrow_mut().clear());
    INPUT_VARIABLES.with(|variables| variables.borrow_mut().clear());
    INPUT_VARIABLE_OWNERS.with(|owners| owners.borrow_mut().clear());
}

/// Prepares input metadata for all functions before any proof runs, including
/// selected-unit verification. Names depend only on the function and parameter;
/// failures remain the responsibility of the function's entry lowering.
pub(in crate::surface) fn reserve_input_identities(
    function: &crate::languages::interface::ImportedFunction,
) {
    let scope = input_scope(function.kernel_name());
    if input_arguments(scope, function.parameters(), |_| None).is_ok()
        && function.returns_by_construction()
    {
        let _ = input_pointer_variable(scope, function.parameters().len());
    }
}

/// The input names this thread holds for the function `name`, by parameter
/// index.
#[cfg(test)]
pub(in crate::surface) fn input_identities_of(name: &str) -> Vec<(usize, Variable)> {
    let scopes = INPUT_SCOPES.with(|scopes| {
        scopes
            .borrow()
            .iter()
            .filter(|(_, known)| known.as_str() == name)
            .map(|(scope, _)| *scope)
            .collect::<Vec<_>>()
    });
    let mut identities = INPUT_VARIABLES.with(|variables| {
        variables
            .borrow()
            .iter()
            .filter(|((scope, _), _)| scopes.contains(scope))
            .map(|((_, index), variable)| (*index, *variable))
            .collect::<Vec<_>>()
    });
    identities.sort();
    identities
}

fn input_pointer_variable(scope: u64, index: usize) -> Result<Variable, ClickError> {
    INPUT_VARIABLES.with(|variables| {
        let mut variables = variables.borrow_mut();
        if let Some(variable) = variables.get(&(scope, index)) {
            return Ok(*variable);
        }
        use std::hash::{Hash, Hasher};
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        (scope, index as u64).hash(&mut hasher);
        let variable = Variable(
            INPUT_VARIABLE_BASE + hasher.finish() % (INPUT_VARIABLE_CEILING - INPUT_VARIABLE_BASE),
        );
        INPUT_VARIABLE_OWNERS.with(|owners| {
            let mut owners = owners.borrow_mut();
            match owners.entry(variable) {
                std::collections::hash_map::Entry::Vacant(entry) => {
                    entry.insert((scope, index));
                    Ok(())
                }
                std::collections::hash_map::Entry::Occupied(entry)
                    if *entry.get() == (scope, index) =>
                {
                    Ok(())
                }
                _ => Err(ClickError::new("pointer input variable identity collision")),
            }
        })?;
        variables.insert((scope, index), variable);
        Ok(variable)
    })
}

// Resolve only an exact universal input, including its physical stride and type.
// This index is populated during lowering, so expansion scopes may be entered
// before the function is verified. No unrelated function inputs are searched.
pub(in crate::surface) fn input_pointer_parameter(
    scope: u64,
    pointer: &crate::kernel::Pointer,
) -> Option<usize> {
    let variable = input_pointer_identity(pointer)?;
    crate::instrumentation::record_deterministic_work(1);
    INPUT_POINTER_PLACES.with(|places| {
        let places = places.borrow();
        let (owner, index, original) = places.get(&variable)?;
        (*owner == scope && original == pointer).then_some(*index)
    })
}

fn input_pointer_identity(pointer: &crate::kernel::Pointer) -> Option<Variable> {
    if pointer.address().base != AddressBase::ExternalArgument {
        return None;
    }
    match pointer.address().offset.view() {
        OffsetView::Int32Scaled { index, .. } => index.operand_view().variable().copied(),
        _ => None,
    }
}

/// Keep the declaration class on the symbolic caller argument as well as
/// on the checked callee binding. Contract evaluation still needs that
/// information after the callee frame has been popped.
fn initial_pointer_argument(
    pointer: Address,
    parameter: &crate::languages::interface::ImportedParameter,
    index: usize,
    scope: u64,
    required: Option<crate::kernel::effective_type::CAccessClass>,
) -> ProgramExpression {
    let parameter = parameter.to_kernel_parameter();
    ProgramExpression::value(
        ProgramValue::typed_pointer(pointer, parameter.program_type())
            .with_contract_pointer_object_class(parameter.pointee_class(), required, index, scope),
    )
}

/// The symbolic argument each parameter receives at function entry, naming
/// the inputs that need a scoped identity. `required` gives the object
/// class the contract requires of a pointer parameter; reserving names
/// before any proof runs passes none, since classes do not affect names.
fn input_arguments(
    scope: u64,
    parameters: &[crate::languages::interface::ImportedParameter],
    required: impl Fn(usize) -> Option<crate::kernel::effective_type::CAccessClass>,
) -> Result<Vec<ProgramExpression>, ClickError> {
    let mut arguments = Vec::with_capacity(parameters.len());
    for (index, parameter) in parameters.iter().enumerate() {
        let variable = Variable(index as u64);
        let pointer_argument =
            |address| initial_pointer_argument(address, parameter, index, scope, required(index));
        let external = |width| {
            Ok::<_, ClickError>(pointer_argument(Address::new(
                AddressBase::ExternalArgument,
                scale_int32_variable(input_pointer_variable(scope, index)?, width),
            )))
        };
        let argument = match parameter.interface_type() {
            _ if parameter.is_struct_value() => external(1)?,
            InterfaceType::Pointer(interned!(InterfaceType::Void))
            | InterfaceType::Pointer(
                interned!(InterfaceType::Pointer(interned!(InterfaceType::Void))),
            )
            | InterfaceType::Pointer(interned!(InterfaceType::Opaque)) => external(1)?,
            InterfaceType::Pointer(interned!(InterfaceType::Function(_))) => pointer_argument(
                Address::symbolic_function(input_pointer_variable(scope, index)?),
            ),
            ty if ty.is_object_pointer()
                || matches!(
                    ty,
                    InterfaceType::Pointer(interned!(InterfaceType::Parameter(_)))
                ) =>
            {
                // Struct arrays use byte-pointer identity. Their stride belongs to
                // indexing and resource clauses.
                let width = if parameter.array_element_width().is_some() {
                    1
                } else {
                    ty.pointee_type()
                        .expect("pointer parameter has a pointee")
                        .to_kernel_type()
                        .byte_width()
                };
                external(i64::from(width))?
            }
            // A slice parameter is one wide pointer (`design/rust-slice-values.md`,
            // step 3b). Its data pointer is the external argument a thin
            // pointer parameter of its element type would receive; its count
            // is named by the same input variable, so one name gives both.
            ty if ty.is_slice_pointer() => {
                let thin = ty.to_kernel_type().slice_data_type();
                let variable = input_pointer_variable(scope, index)?;
                let width = thin
                    .pointee_type()
                    .expect("a slice's thin part has a pointee")
                    .byte_width();
                let ProgramValue::Pointer(data) = ProgramValue::typed_pointer(
                    Address::new(
                        AddressBase::ExternalArgument,
                        scale_int32_variable(variable, i64::from(width)),
                    ),
                    thin,
                )
                .with_contract_pointer_object_class(
                    parameter.to_kernel_parameter().pointee_class(),
                    required(index),
                    index,
                    scope,
                ) else {
                    unreachable!("a typed pointer is a pointer")
                };
                let slice = data
                    .with_element_count_variable(variable.element_count())
                    .with_type(ty.to_kernel_type());
                ProgramExpression::value(ProgramValue::Pointer(slice))
            }
            InterfaceType::Void => {
                return Err(ClickError::new(format!(
                    "parameter `{}` cannot have type void",
                    parameter.name()
                )));
            }
            ty if ty.array_length().is_some() => {
                return Err(ClickError::new(format!(
                    "array parameter `{}` should have lowered to a pointer",
                    parameter.name()
                )));
            }
            ty @ (InterfaceType::Parameter(_)
            | InterfaceType::Bool
            | InterfaceType::Float32
            | InterfaceType::Float64) => ProgramExpression::value(
                crate::kernel::symbolic_call_result(ty.to_kernel_type(), variable),
            ),
            ty @ (InterfaceType::Int64(_) | InterfaceType::UInt64(_)) => ProgramExpression::value(
                crate::kernel::symbolic_call_result(ty.to_kernel_type(), variable)
                    .complete_word(Address::symbolic(input_pointer_variable(scope, index)?)),
            ),
            // The other integer inputs retain the shared variable root.
            ty => {
                let root = crate::kernel::KernelTerm::variable(
                    crate::kernel::KernelType::Program(ty.to_kernel_type()),
                    variable,
                );
                ProgramExpression::value(crate::kernel::ExecutionValue::Shared(root))
            }
        };
        arguments.push(argument);
    }
    Ok(arguments)
}

pub(in crate::surface) fn initial_call_state(
    requires: &[Requirement],
    parameters: &[crate::languages::interface::ImportedParameter],
    globals: &crate::languages::interface::GlobalDeclarations,
    function: &ProgramFunction,
    composite_definitions: &[CompositeResourceDefinition],
    spec_definitions: SpecDefinitions<'_>,
) -> Result<(ExecutionState, Vec<ProgramExpression>, PureFactContext), ClickError> {
    let aggregate_parameters = parameters
        .iter()
        .filter(|parameter| parameter.is_struct_value())
        .map(|parameter| parameter.name())
        .collect::<BTreeSet<_>>();
    for requirement in requires {
        if let Requirement::Resource(resource) = requirement {
            reject_aggregate_parameter_storage_resource(resource, &aggregate_parameters)?;
        }
    }
    let required = |index: usize| {
        function
            .contract_interface()
            .object_type_requirements()
            .get(&index)
            .cloned()
    };
    let initial_pointer_argument = |pointer, parameter, index, scope| {
        initial_pointer_argument(pointer, parameter, index, scope, required(index))
    };
    let scope = input_scope(function.name());
    let mut arguments = input_arguments(scope, parameters, required)?;

    // Install ordinary function storage before adding symbolic loadable
    // cells. Otherwise a loadable clause can create a block first and leave
    // entry initialization unable to install its stable typed cells. The
    // path starts at the function's entry point, and all of the setup below
    // is that point's view of the memory it builds: reads made while it
    // builds the entry state (input objects copied from by-value arguments)
    // are named at the entry point, where `requires` and `old(...)` read.
    let initial = ExecutionState::new()
        .begin_function_entry_setup()
        .with_population_creation_tracking();
    // The entry point records the globals' and string literals' contents.
    // Everything setup adds after them (the input objects and loadable
    // cells) holds the entry point's own reads of its cells, which its
    // recorded memory must not hold: such a read would resolve to itself.
    let mut state = crate::kernel::initialize_program_function_globals(&initial, function)
        .record_function_entry_memory();
    if function.contract_interface().aggregate_return_mode()
        == crate::kernel::AggregateReturnMode::Construction
    {
        let layout = function
            .contract_interface()
            .return_aggregate_layout()
            .ok_or_else(|| ClickError::new("construction result has no layout"))?
            .clone();
        // A construction-return destination is caller-owned storage passed in
        // at entry, so it is distinct from callee locals and keeps its read
        // versions across local scope exits.
        let destination = Address::new(
            AddressBase::ExternalObject(input_pointer_variable(scope, parameters.len())?),
            AddressOffset::constant(0),
        );
        crate::kernel::register_block_alignment(&destination.base, layout.alignment_bytes());
        let memory = state
            .memory()
            .clone()
            .with_uninitialized_block_of(destination.base.clone(), layout.size());
        state = state.with_memory(memory);
        state = state.with_aggregate_return_destination(destination.clone(), layout.clone());
        // Resource preparation evaluates the implicit contract segment before
        // the checked function-entry binder installs its aggregate local.
        state = state.with_local(
            crate::kernel::CONTRACT_RESULT,
            ProgramValue::typed_pointer(destination.clone(), function.return_type()),
        );
        let storage = ResourceFact::own_memory(MemoryRange::object(destination, layout.size()));
        // Materializing by-value arguments also binds the function's selected
        // return destination. Install its existing implicit byte owner with
        // the raw storage, before that checked binding; requirement lowering
        // below retains the owner rather than manufacturing a second one.
        let resources = state.resources().clone().unchecked_with_fact(storage);
        state = state.with_resource_context(resources);
    }
    if let Some((index, layout)) = function.contract_interface().construction_parameter() {
        let parameter = parameters
            .get(index)
            .ok_or_else(|| ClickError::new("constructor destination parameter is missing"))?;
        // A symbolic block is an arbitrary input identity, not a fresh local.
        // Record the raw footprint before resource naming can seed typed cells.
        // The constructor can target a subobject, so do not fix its containing
        // allocation's size. Field liveness comes from the entry contract.
        let destination = Address::symbolic(input_pointer_variable(scope, index)?);
        crate::kernel::register_block_alignment(&destination.base, layout.alignment_bytes());
        arguments[index] = initial_pointer_argument(destination.clone(), parameter, index, scope);
        let memory = state
            .memory()
            .clone()
            .with_uninitialized_object(destination, layout.size_bytes());
        state = state.with_memory(memory);
    }
    if parameters
        .iter()
        .any(|parameter| parameter.is_struct_value())
    {
        // A by-value argument is an already-evaluated C value. Materialize its
        // parameter object before resource clauses name its address or follow
        // its pointer fields.
        state = crate::kernel::program_function_input_objects_state(&state, function, &arguments)
            .ok_or_else(|| {
            ClickError::new("could not materialize aggregate argument values")
        })?;
        for (index, (parameter, argument)) in parameters.iter().zip(&mut arguments).enumerate() {
            if parameter.is_struct_value() {
                *argument = initial_pointer_argument(
                    state
                        .locals()
                        .aggregate_object_pointer(parameter.name())
                        .expect("materialized aggregate argument")
                        .clone(),
                    parameter,
                    index,
                    scope,
                );
            }
        }
    }
    // Every pass below lowers one requirement at a time; the index lets each
    // read only the parameters that requirement names.
    let parameter_index = crate::surface::ParameterIndex::new(parameters);
    let parameter_binding = ParameterBinding::new(parameters, &arguments)
        .with_index(&parameter_index)
        .with_globals(globals);
    let mut loadable_ranges = BTreeMap::new();
    for requirement in requires {
        if let Some((name, bytes)) = concrete_loadable_block(requirement, parameter_binding)? {
            loadable_ranges.insert(name, bytes);
        }
        if let Requirement::Resource(resource) = requirement {
            for (name, bytes) in concrete_access_resource_blocks(resource, parameter_binding)? {
                loadable_ranges.insert(name, bytes);
            }
        }
    }

    let memory = memory_with_symbolic_loadable_cells(
        state.memory().clone(),
        &state.program_point(),
        &loadable_ranges,
    );
    // In particular, a resource such as `pointer[0..1]` must follow the
    // pointer value already present in the entry state, rather than deriving
    // a second pointer from the raw memory-load term for the pointer slot.
    let memory =
        materialize_symbolic_access_resource_cells(memory, &state, requires, parameter_binding)?;
    let (memory, unplaced_padding) =
        mark_uninitialized_resource_memory(memory, &state, requires, parameter_binding)?;
    let state = state.with_function_entry_memory(memory);
    // Resource endpoints are named under the entry's declared pure premises.
    // Calls still discharge these requirements before transferring ownership.
    let entry_propositions = crate::surface::proof::available_initial_requirement_propositions(
        requires,
        parameter_binding,
        &state,
        spec_definitions,
    );
    let entry_assumptions =
        crate::surface::verification::assumptions_from_propositions(&entry_propositions);
    let mut opened_padding = Vec::new();
    let resources = resource_context_visiting_clauses(
        requires,
        parameter_binding,
        &state,
        &entry_assumptions,
        Some(spec_definitions),
        |index, facts| {
            // One fact for each segment of a memory clause.
            for (fact, padding) in facts
                .iter()
                .zip(unplaced_padding.get(&index).into_iter().flatten())
            {
                if let (Some(range), Some(padding)) = (fact.memory_range(), padding) {
                    opened_padding.push((range.clone(), padding.clone()));
                }
            }
        },
    )?;
    let state = state.with_clause_padding(&opened_padding, &entry_assumptions);
    let mut state = crate::kernel::execution_state_with_assumed_mutex_inputs(
        state
            .with_resource_context(resources)
            .recording_unwritten_holdings(),
    );
    if !aggregate_parameters.is_empty() {
        state = crate::kernel::with_resource_keyed_aggregate_proof_inputs(state, function);
    }
    {
        // A standalone helper is proved for an arbitrary population supplied
        // by its caller. Import only the explicitly declared ownership, with
        // no exact total or C creation right; the call site later checks the actual
        // authority and member transfer against its concrete ledger.
        // Index this entry's member inputs by their complete authority scope,
        // not just family: another pool's member is an ordinary frame, not
        // evidence for this pool's population. Include unsupported quantities
        // so they fail checked import instead of becoming authority-only input.
        let mut wildcard_members =
            BTreeMap::<crate::kernel::ResourceDescription, Vec<ResourceFact>>::new();
        for fact in state.resources().facts() {
            let ResourceFact::Own(Resource::Composite { name, arguments }, _) = fact else {
                continue;
            };
            if arguments.len() < 2 {
                continue;
            }
            let scope = crate::kernel::ResourceDescription::new(
                name.clone(),
                crate::kernel::ResourceArguments::from_stored(arguments.stored_field(0)),
                ResourceFieldSchema::new(vec![]).expect("empty resource schema"),
            )
            .with_population_arity(arguments.len());
            if let Ok(scope) = scope {
                wildcard_members
                    .entry(scope)
                    .or_default()
                    .push(fact.clone());
            }
        }
        let authorities = state
            .resources()
            .facts()
            .iter()
            .filter(|fact| matches!(fact.resource(), Resource::PopulationAuthority(_)))
            .cloned()
            .collect::<Vec<_>>();
        for authority in authorities {
            let Resource::PopulationAuthority(description) = authority.resource() else {
                unreachable!();
            };
            if description.population_arity().is_some() {
                let Some(members) = wildcard_members.get(description) else {
                    state = state
                        .import_opaque_wildcard_authority(&authority)
                        .map_err(ClickError::new)?;
                    continue;
                };
                if members.len() != 1 {
                    return Err(ClickError::new(
                        "wildcard helper entry currently supports one concrete member",
                    ));
                }
                state = state
                    .import_opaque_wildcard_population(&authority, &members[0])
                    .map_err(ClickError::new)?;
                continue;
            }
            state = state
                .import_opaque_population_inputs(&authority)
                .map_err(ClickError::new)?;
        }
        let controls = state
            .resources()
            .facts()
            .iter()
            .filter_map(|fact| {
                let Resource::Composite { name, .. } = fact.resource() else {
                    return None;
                };
                let definition = composite_definitions
                    .iter()
                    .find(|definition| definition.name() == name)?;
                definition
                    .contains()
                    .iter()
                    .any(|child| matches!(child.term(), ResourceTerm::PopulationAuthority { .. }))
                    .then(|| (fact.clone(), definition))
            })
            .collect::<Vec<_>>();
        for (control, definition) in controls {
            state = state
                .import_opaque_control_wrapper(
                    &control,
                    definition,
                    &PureFactContext::new(),
                    &wildcard_members,
                )
                .map_err(ClickError::new)?;
        }
    }
    INPUT_POINTER_PLACES.with(|places| {
        let mut places = places.borrow_mut();
        for (index, argument) in arguments.iter().take(parameters.len()).enumerate() {
            if let Some(pointer) = argument.pointer_literal()
                && let Some(variable) = input_pointer_identity(pointer)
            {
                places.insert(variable, (scope, index, pointer.clone()));
            }
        }
    });
    state
        .memory()
        .prepare_parameter_store_partition(state.resources(), &entry_assumptions);
    Ok((state, arguments, entry_assumptions))
}

/// A contract may transfer memory reached through a copied pointer value,
/// but cannot borrow or transfer the callee's private parameter object.
fn reject_aggregate_parameter_storage_resource(
    resource: &ResourceClause,
    parameters: &BTreeSet<&str>,
) -> Result<(), ClickError> {
    fn root(expression: &ProgramExpression) -> Option<&str> {
        match expression {
            ProgramExpression::Variable(name) => name.named(),
            ProgramExpression::PointerOffsetBytes { pointer, .. }
            | ProgramExpression::Subobject { pointer, .. }
            | ProgramExpression::AddressOf(pointer)
            | ProgramExpression::CheckedObjectAddress(_, pointer) => root(pointer),
            ProgramExpression::Add(pointer, _) | ProgramExpression::Subtract(pointer, _) => {
                root(pointer)
            }
            ProgramExpression::TypedLoad {
                pointer,
                value_type,
                ..
            } if value_type.array_element_type().is_some() => root(pointer),
            _ => None,
        }
    }
    let segments = match resource {
        ResourceClause::Named { resource, .. } => {
            return reject_aggregate_parameter_storage_resource(resource, parameters);
        }
        ResourceClause::OwnMemory(segment) | ResourceClause::ViewMemory(segment) => {
            std::slice::from_ref(segment)
        }
        ResourceClause::MemoryAggregate { segments, .. } => segments,
        _ => return Ok(()),
    };
    for segment in segments {
        if let Some(parameter) = root(&segment.base).filter(|name| parameters.contains(name)) {
            return Err(ClickError::new(format!(
                "by-value parameter `{parameter}` supplies its field values directly; its private storage cannot be an input resource"
            )));
        }
    }
    Ok(())
}

// Use the original entry when it can name the typed read. Detached and
// unsupported producers retain the existing naming view.
fn entry_cell_source<'a>(
    entry: &'a crate::kernel::ProgramPoint,
    fallback: &'a crate::kernel::ProgramPoint,
    pointer: &Address,
    ty: ProgramType,
) -> &'a crate::kernel::ProgramPoint {
    if entry.entry_cell_version(pointer, ty).is_some()
        || ((ty == ProgramType::Bool
            || crate::kernel::KernelFloatType::from_program_type(ty).is_some())
            && entry.has_certified_read_view())
    {
        entry
    } else {
        fallback
    }
}

pub(in crate::surface) fn memory_with_symbolic_loadable_cells(
    mut memory: SymbolicMemory,
    entry: &crate::kernel::ProgramPoint,
    loadable_ranges: &BTreeMap<String, ConcreteMemoryRangeSeed>,
) -> SymbolicMemory {
    for range in loadable_ranges.values() {
        if let Some(layout) = &range.struct_layout {
            let mut offset: u32 = 0;
            while offset
                .checked_add(range.element_width)
                .is_some_and(|end| end <= range.bytes)
            {
                let element_pointer = offset_pointer_by_constant_elements(
                    range.base.clone(),
                    offset / range.element_width,
                    range.element_width,
                );
                memory = visit_struct_object_cells(
                    layout,
                    &element_pointer,
                    memory,
                    |memory, pointer, element_type| {
                        if !seeds_symbolic_field_cell(element_type)
                            || matches!(memory.load(&pointer), ExpressionOutcome::Value(_))
                        {
                            return memory;
                        }
                        // A value of an abstract type is a cell of its
                        // own, seeded as a field owned alone is.
                        if let ProgramType::Parameter(_) = element_type {
                            return memory.with_seeded_cells_at(
                                pointer,
                                element_type.byte_width(),
                                element_type,
                                0,
                                1,
                                entry.clone(),
                            );
                        }
                        memory.materialize_cell_at(pointer, element_type, entry)
                    },
                );
                offset += range.element_width;
            }
            continue;
        }

        let Some(element_type) = range.element_type else {
            continue;
        };
        // Every whole element of the range, as one run: the cells it holds
        // are exactly the typed source loads seeded in element
        // order, skipping elements that already hold a cell, at a cost that
        // does not depend on how many elements there are.
        let count = range.bytes.checked_div(range.element_width).unwrap_or(0);
        memory = memory.with_seeded_cells_at(
            range.base.clone(),
            range.element_width,
            element_type,
            0,
            count,
            entry.clone(),
        );
    }
    memory
}

/// Visits each cell of one struct object at `element_pointer` with its
/// type: every scalar leaf at its own offset, the fields of an embedded
/// struct flattened to its scalar leaves. A union field has no cell: which
/// member its bytes hold, and so their type, is chosen by each read.
pub(in crate::surface) fn visit_struct_object_cells(
    layout: &crate::languages::interface::RecordLayout,
    element_pointer: &Address,
    mut memory: SymbolicMemory,
    mut visit: impl FnMut(SymbolicMemory, Address, ProgramType) -> SymbolicMemory,
) -> SymbolicMemory {
    for (_, offset_bytes, interface_type) in layout.typed_leaf_fields() {
        memory = visit_typed_cells(
            element_pointer.offset_by_bytes(offset_bytes),
            interface_type.to_kernel_type(),
            memory,
            &mut visit,
        );
    }
    memory
}

/// Visits the cells of one value of `field_type` at `field_pointer`: the
/// value itself, or the cells of each element of an array, whose elements
/// can be arrays too.
fn visit_typed_cells(
    field_pointer: Address,
    field_type: ProgramType,
    mut memory: SymbolicMemory,
    visit: &mut impl FnMut(SymbolicMemory, Address, ProgramType) -> SymbolicMemory,
) -> SymbolicMemory {
    let Some((element_type, length)) = field_type.array_parts() else {
        return visit(memory, field_pointer, field_type);
    };
    for index in 0..length {
        memory = visit_typed_cells(
            field_pointer.offset_by_bytes(
                index
                    .checked_mul(element_type.byte_width())
                    .expect("validated array field stride must fit in the pointer offset"),
            ),
            element_type,
            memory,
            visit,
        );
    }
    memory
}

/// Whether a field cell of `element_type` has a symbolic seeded value. A
/// `void *` cell has none: its pointee has no width to scale the loaded
/// value by, and the kernel's symbolic loads do not model one, so the cell
/// stays unseeded, as static-storage seeding leaves it. A slice is a data
/// pointer and a count, not one scalar cell, so it stays unseeded too.
fn seeds_symbolic_field_cell(element_type: ProgramType) -> bool {
    element_type != ProgramType::Void.ptr() && !element_type.is_slice_pointer()
}

fn materialize_symbolic_access_resource_cells(
    mut memory: SymbolicMemory,
    state: &ExecutionState,
    requires: &[Requirement],
    parameter_binding: ParameterBinding<'_>,
) -> Result<SymbolicMemory, ClickError> {
    let mut entry_frame = ExecutionState::new();
    entry_frame.keep_memory_of(state);
    // A segment based at a static pointer reads it before seeding the cells
    // it points at; keep that read so a later read of the pointer is the
    // same value rather than a question of whether those cells alias it.
    let seed = |memory: SymbolicMemory, segment: &ContractSegment| {
        let memory = match &segment.base {
            ProgramExpression::Variable(name) => {
                crate::kernel::with_static_pointer_read_cached(state, memory, name)
            }
            _ => memory,
        };
        materialize_access_segment_cells(memory, &entry_frame, segment, parameter_binding)
    };
    for requirement in requires {
        let Requirement::Resource(resource) = requirement else {
            continue;
        };
        match resource {
            // A resource held only under a condition seeds nothing: its
            // memory is not known to be held at entry.
            ResourceClause::Conditional { .. } | ResourceClause::Named { .. } => {}
            ResourceClause::ViewMemory(segment) | ResourceClause::OwnMemory(segment) => {
                if !segment.is_uninitialized() {
                    memory = seed(memory, segment)?;
                }
            }
            ResourceClause::MemoryAggregate { segments, .. } => {
                for segment in segments
                    .iter()
                    .filter(|segment| !segment.is_uninitialized())
                {
                    memory = seed(memory, segment)?;
                }
            }
            ResourceClause::Declared { .. }
            | ResourceClause::Quantified { .. }
            | ResourceClause::Iterated(_) => {}
        }
    }
    Ok(memory)
}

/// The padding of each requirement's segments whose objects have no place yet.
type UnplacedPadding = BTreeMap<usize, Vec<Option<crate::kernel::ObjectPadding>>>;

/// An uninitialized ownership clause or view holds bytes the caller makes no claim to have
/// initialized, so the proof starts with them unwritten: a read needs a store
/// or `defined` evidence first, as for a fresh local.
///
/// A clause such as `owns o[k][0..1]` names its object by a cell only the
/// entry's facts allow it to read, so its place is not known yet. Its padding
/// is returned by the requirement's index, one entry for each segment, to be
/// marked where the clause itself is lowered.
fn mark_uninitialized_resource_memory(
    mut memory: SymbolicMemory,
    state: &ExecutionState,
    requires: &[Requirement],
    parameter_binding: ParameterBinding<'_>,
) -> Result<(SymbolicMemory, UnplacedPadding), ClickError> {
    let mut entry_frame = ExecutionState::new();
    entry_frame.keep_memory_of(state);
    let mut unplaced = UnplacedPadding::new();
    for (index, requirement) in requires.iter().enumerate() {
        let Requirement::Resource(resource) = requirement else {
            continue;
        };
        let segments = match resource {
            ResourceClause::OwnMemory(segment) | ResourceClause::ViewMemory(segment) => {
                std::slice::from_ref(segment)
            }
            ResourceClause::MemoryAggregate { segments, .. } => segments,
            _ => continue,
        };
        for (position, segment) in segments.iter().enumerate() {
            if !segment.is_uninitialized() {
                let Some(padding) = contract_segment_padding(segment) else {
                    continue;
                };
                let state = entry_frame
                    .clone()
                    .with_function_entry_memory(memory.clone());
                memory = match evaluate_requirement_segment(parameter_binding, &state, segment) {
                    Ok(evaluated) => memory.with_range_padding(&evaluated.range, &padding),
                    // Wide bounds: every object from the base on.
                    Err(_) => {
                        match evaluate_requirement_segment_base(parameter_binding, &state, segment)
                        {
                            Ok(base) => memory.with_object_padding(&base, None, &padding),
                            Err(_) => {
                                unplaced
                                    .entry(index)
                                    .or_insert_with(|| vec![None; segments.len()])[position] =
                                    Some(padding);
                                continue;
                            }
                        }
                    }
                };
                continue;
            }
            let state = entry_frame
                .clone()
                .with_function_entry_memory(memory.clone());
            let element_width = segment_cell_width(segment)?;
            let (start, span) =
                match evaluate_requirement_segment(parameter_binding, &state, segment) {
                    Ok(evaluated) => {
                        let (start, end) = evaluated.range.retained_bounds();
                        let span = match (
                            start.operand_view().written_input_view().written_word32(),
                            end.operand_view().written_input_view().written_word32(),
                        ) {
                            (Some(start), Some(end)) => {
                                // Bounds are signed: `p[-2..0]` holds two cells.
                                let (start, end) = (start as i32, end as i32);
                                if end <= start {
                                    continue;
                                }
                                end.abs_diff(start)
                                    .checked_mul(element_width)
                                    .ok_or_else(|| {
                                        ClickError::new(
                                            "`uninitialized` segment overflows byte count",
                                        )
                                    })?
                            }
                            _ => SymbolicMemory::UNBOUNDED_UNWRITTEN_SPAN,
                        };
                        let start = evaluated.written_start_pointer();
                        (start, span)
                    }
                    // Wide bounds, such as `buffer[0..size]` with a `uint64`
                    // size: mark from the start, or from the base, which covers
                    // the segment.
                    Err(_) => {
                        let start = evaluate_requirement_segment_start(
                            parameter_binding,
                            &state,
                            segment,
                            element_width,
                        )
                        .map_err(|message| {
                            ClickError::new(format!(
                                "could not lower `{}`: {message}",
                                crate::surface::diagnostics::describe_contract_segment(segment)
                            ))
                        })?;
                        (start, SymbolicMemory::UNBOUNDED_UNWRITTEN_SPAN)
                    }
                };
            memory = memory.with_uninitialized_object(start, span);
        }
    }
    Ok((memory, unplaced))
}

/// Refuses a resource clause whose segment is addressed through a cell the
/// contract does not hold. `views old->left->augmented` reads the parameter
/// cell `old->left` to name its segment, so the entry state must justify
/// that read exactly as it justifies a `requires old->left != 0` reading
/// the same cell. Without this check a clause could address memory through
/// an arbitrary parameter link while a requirement naming the same link was
/// refused, which is how adding a guard to a contract used to make it fail.
///
/// The entry state already carries what every clause of the section supplies,
/// including the cells a folded composite holds, so this decides the whole
/// clause set at once and clause order does not enter into it. That is the
/// same question the kernel's section evaluator answers when it cannot read a
/// clause's base at all, so a refusal here identifies the clause -- or the
/// clauses that stall together -- in the kernel's wording
/// (`resource_clause_position_note`, `resource_clause_stall_note`) rather
/// than inventing a second one for one defect.
pub(in crate::surface) fn check_resource_segment_base_loadability(
    function_block: &FunctionBlock,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Result<(), ClickError> {
    let clauses = function_block
        .requires()
        .iter()
        .filter_map(|requirement| match requirement {
            Requirement::Resource(resource) => Some(resource),
            _ => None,
        })
        .collect::<Vec<_>>();
    // Positions are the clauses the author wrote: a flattened aggregate's
    // members share one, the same numbering the kernel evaluator carries.
    let positions = function_block.resource_requirement_positions();
    let clause_count = positions.first().map_or(clauses.len(), |(_, count)| *count);
    let mut stalled = Vec::new();
    for (flattened, resource) in clauses.iter().enumerate() {
        let position = positions
            .get(flattened)
            .map_or(flattened, |(position, _)| *position);
        if stalled
            .iter()
            .any(|(seen, _, _): &(usize, String, String)| *seen == position)
        {
            continue;
        }
        let segments: &[ContractSegment] = match resource {
            ResourceClause::ViewMemory(segment) | ResourceClause::OwnMemory(segment) => {
                std::slice::from_ref(segment)
            }
            ResourceClause::MemoryAggregate { segments, .. } => segments,
            ResourceClause::Named { .. }
            | ResourceClause::Conditional { .. }
            | ResourceClause::Declared { .. }
            | ResourceClause::Quantified { .. }
            | ResourceClause::Iterated(_) => continue,
        };
        for segment in segments {
            let Err(message) = check_segment_base_loadability(
                &segment.base,
                parameter_binding,
                state,
                assumptions,
            ) else {
                continue;
            };
            stalled.push((
                position,
                crate::surface::diagnostics::describe_contract_segment(segment),
                message,
            ));
            break;
        }
    }
    let Some((position, segment, message)) = stalled.first() else {
        return Ok(());
    };
    // One unaddressed clause is that clause's own problem. Two or more stall
    // together: no order of them supplies what they read, so name a second
    // position instead of sending the user to whichever was written first.
    let note = match stalled.get(1) {
        Some((other, _, _)) => crate::kernel::resource_clause_stall_note(*position, *other),
        None => crate::kernel::resource_clause_position_note(*position, clause_count),
    };
    Err(ClickError::new(format!(
        "could not address resource clause `{segment}` ({note}): {message}"
    ))
    .with_proof_refusal(crate::surface::ProofRefusal::Contract))
}

/// Checks the loads a segment base performs, innermost first, so a chain
/// such as `old->left->augmented` reports the first cell the contract does
/// not hold rather than the last.
fn check_segment_base_loadability(
    base: &ProgramExpression,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Result<(), String> {
    let ProgramExpression::TypedLoad {
        pointer,
        value_type,
        ..
    } = base
    else {
        return Ok(());
    };
    check_segment_base_loadability(pointer, parameter_binding, state, assumptions)?;
    // An inline array field is addressed by a typed load of the array
    // itself. That reads no cell: the elements are the struct's own storage,
    // and the segment covers them directly.
    if matches!(value_type, ProgramType::Array(..)) {
        return Ok(());
    }
    let Ok(values) = parameter_values(parameter_binding) else {
        return Ok(());
    };
    let array_refs = array_refs_for_parameters(
        parameter_binding.parameters,
        &values,
        &state.program_point(),
    );
    // The address of the cell, not its content: a base whose address this
    // entry cannot evaluate is reported by the clause's own lowering.
    let Ok(value) = crate::surface::proof::evaluate_program_expression_through_kernel(
        pointer,
        assumptions,
        ContractEnvironment::new(&values, &array_refs).with_parameters(parameter_binding),
        state,
        None,
    ) else {
        return Ok(());
    };
    let Some(cell) = value.pointer() else {
        return Ok(());
    };
    let obligation = Proposition::MemoryLoadable {
        point: state.memory_point(),
        memory: state.memory().clone(),
        base: cell.address().clone(),
        bytes: crate::kernel::StoredMachineTerm::from(value_type.byte_width()),
        wide: false,
    };
    if crate::kernel::execution_state_justifies_loadability_obligation(
        state,
        &obligation,
        assumptions,
    ) {
        return Ok(());
    }
    Err(format!(
        "{}{}",
        crate::surface::diagnostics::describe_missing_pure_fact(
            &obligation,
            &[],
            &[],
            parameter_binding,
            &[],
        ),
        folded_matched_instance_note(state, parameter_binding, assumptions)
    ))
}

/// Says why the cells a folded matched instance owns are unreadable here.
///
/// A resource whose body is `match model { ... }` exposes nothing until one
/// arm is selected, so a requirement or a resource clause that reads through
/// it fails for a loadability that names no resource at all. Name the instance
/// and the evidence that would select an arm, rather than leaving the reader
/// with an unexplained missing fact.
///
/// The note costs the contract's own resource clauses, never the project: it
/// reads the clause set this entry state already holds.
pub(in crate::surface) fn folded_matched_instance_note(
    state: &ExecutionState,
    parameter_binding: ParameterBinding<'_>,
    assumptions: &PureFactContext,
) -> String {
    // Only an instance whose arm nothing selects explains a missing cell. One
    // whose arm is selected already published its cells, so naming it here
    // would send the reader to a clause that is fine.
    fn undecided<'a>(
        instance: &'a crate::kernel::ResourceInstance,
        assumptions: &PureFactContext,
    ) -> Option<(&'a str, Vec<String>)> {
        instance
            .schema()
            .fields()
            .iter()
            .zip(instance.fields())
            .filter_map(|((name, _), value)| match value {
                crate::kernel::ResourceFieldValue::Algebraic(model) => Some((name.as_str(), model)),
                _ => None,
            })
            .find_map(|(name, model)| {
                let possible = match crate::kernel::decide_resource_model_arm(model, assumptions) {
                    crate::kernel::ResourceModelArmDecision::Selected(_) => return None,
                    crate::kernel::ResourceModelArmDecision::Possible(possible) => possible,
                    crate::kernel::ResourceModelArmDecision::Open => Vec::new(),
                };
                let possible = possible
                    .iter()
                    .map(|variant| format!("{}::{variant}", model.algebraic_type.name()))
                    .collect::<Vec<_>>();
                Some((name, possible))
            })
    }
    let Some((instance, field, possible)) = state
        .resources()
        .facts()
        .iter()
        .filter_map(|fact| match fact.resource() {
            Resource::Instance(instance) => Some(instance),
            _ => None,
        })
        .find_map(|instance| {
            undecided(instance, assumptions).map(|(field, possible)| (instance, field, possible))
        })
    else {
        return String::new();
    };
    let declared = crate::surface::proof_diagnostics::render::render_resource_diagnostic(
        &Resource::Instance(instance.clone()),
        parameter_binding,
    );
    // The premises may have refuted some arms without deciding one. Then the
    // cells every surviving arm owns are readable and this cell is not one of
    // them, so name the arms the reader has to reconcile rather than repeating
    // that no arm is selected.
    if possible.len() > 1 {
        return format!(
            "\n  `{declared}` stays folded: the requirements leave the arms {} possible, and this \
             cell is not owned by every one of them, so it is not readable here",
            possible
                .iter()
                .map(|variant| format!("`{variant}`"))
                .collect::<Vec<_>>()
                .join(" and ")
        );
    }
    format!(
        "\n  `{declared}` stays folded: no requirement of this contract selects one arm of its \
         `{field}` field, so the cells its arms own are not readable here",
    )
}

fn materialize_access_segment_cells(
    mut memory: SymbolicMemory,
    entry_frame: &ExecutionState,
    segment: &ContractSegment,
    parameter_binding: ParameterBinding<'_>,
) -> Result<SymbolicMemory, ClickError> {
    let state = entry_frame
        .clone()
        .with_function_entry_memory(memory.clone());
    let source_segment = segment;
    // A whole object of a symbolic layout, `[p, p + sizeof(S))`, has its
    // fields at their offsets, fixed or `offsetof` terms: each is observed
    // as a concrete object's is.
    if let (Some(start), Some(end)) = (
        source_segment
            .start
            .machine_word(crate::kernel::MachineIntegerType::UInt64),
        source_segment
            .end
            .machine_word(crate::kernel::MachineIntegerType::UInt64),
    ) && start.uint64_constant() == Some(0)
        && let Some((layout, None)) = crate::kernel::SymbolicLayoutName::of_operand(end)
    {
        let Ok(base) = crate::surface::checking::evaluate_requirement_segment_base(
            parameter_binding,
            &state,
            source_segment,
        ) else {
            return Ok(memory);
        };
        let entry = entry_frame.program_point();
        // The memory being filled is a materialized view of the entry
        // state's, and `state` stands at that view.
        let fallback = state.program_point();
        for field in 0..layout.field_count() {
            let Some(field_type) = layout
                .field_type(field)
                .filter(|field_type| seeds_symbolic_field_cell(*field_type))
            else {
                continue;
            };
            let pointer = base.offset_by_layout(layout.field_offset(field));
            if !matches!(memory.load(&pointer), ExpressionOutcome::Value(_)) {
                let source = entry_cell_source(&entry, &fallback, &pointer, field_type);
                memory = memory.materialize_cell_at(pointer, field_type, source);
            }
        }
        return Ok(memory);
    }
    let Ok(segment) = evaluate_requirement_segment(parameter_binding, &state, source_segment)
    else {
        return Ok(memory);
    };
    let Some((start, end)) = segment.written_seed_bounds() else {
        return Ok(memory);
    };
    if end < start {
        return Err(ClickError::new(format!(
            "resource segment has an end before its start: {start}..{end}"
        ))
        .with_proof_refusal(crate::surface::ProofRefusal::Contract));
    }

    let entry = entry_frame.program_point();
    // The memory being filled is a materialized view of the entry state's,
    // and `state` stands at that view.
    let fallback = state.program_point();

    // A complete object (`*p`) is one struct at the base: its cells
    // take the field types of the layout, so a `uint64` or pointer field
    // reads back with its own type rather than as int32 words.
    if let Some(layout) = object_segment_layout(source_segment) {
        memory = visit_struct_object_cells(
            layout,
            segment.range.base(),
            memory,
            |memory, pointer, element_type| {
                if !seeds_symbolic_field_cell(element_type)
                    || matches!(memory.load(&pointer), ExpressionOutcome::Value(_))
                {
                    return memory;
                }
                let source = entry_cell_source(&entry, &fallback, &pointer, element_type);
                memory.materialize_cell_at(pointer, element_type, source)
            },
        );
        return Ok(memory);
    }
    if let Some(layout) =
        contract_segment_struct_layout(parameter_binding.parameters, source_segment)
            .filter(|layout| layout.size().bytes().is_some())
    {
        for index in start..end {
            let element_pointer = offset_pointer_by_constant_elements(
                segment.range.base().clone(),
                index,
                layout.size_bytes(),
            );
            memory = visit_struct_object_cells(
                layout,
                &element_pointer,
                memory,
                |memory, pointer, element_type| {
                    if !seeds_symbolic_field_cell(element_type)
                        || matches!(memory.load(&pointer), ExpressionOutcome::Value(_))
                    {
                        return memory;
                    }
                    let source = entry_cell_source(&entry, &fallback, &pointer, element_type);
                    memory.materialize_cell_at(pointer, element_type, source)
                },
            );
        }
        return Ok(memory);
    }

    let element_type = segment_cell_type(&segment.source)?;
    let mut element_width = segment_cell_width(&segment.source)?;
    let (mut start, mut end) = (start, end);
    // A typed element wider than the segment's stride is one cell of its
    // own width (see `ConcreteMemoryRangeSeed::with_element_cells`).
    let width = element_type.byte_width();
    if width > element_width
        && width != 0
        && (start * element_width).is_multiple_of(width)
        && (end * element_width).is_multiple_of(width)
    {
        start = start * element_width / width;
        end = end * element_width / width;
        element_width = width;
    }
    let source = entry_cell_source(&entry, &fallback, segment.range.base(), element_type);
    // One run for the segment's elements, spelled from the segment's own
    // base as each element's pointer is (see `memory_with_symbolic_loadable_cells`).
    Ok(memory.with_seeded_cells_at(
        segment.range.base().clone(),
        element_width,
        element_type,
        start,
        end,
        source.clone(),
    ))
}

pub(in crate::surface) fn requirement_propositions(
    requires: &[Requirement],
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    spec_definitions: SpecDefinitions<'_>,
) -> Result<Vec<Proposition>, ClickError> {
    requirement_propositions_with_assumptions(
        requires,
        parameter_binding,
        state,
        spec_definitions,
        &PureFactContext::new(),
    )
}

pub(in crate::surface) fn requirement_propositions_with_assumptions(
    requires: &[Requirement],
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    spec_definitions: SpecDefinitions<'_>,
    initial_assumptions: &PureFactContext,
) -> Result<Vec<Proposition>, ClickError> {
    Ok(requirement_propositions_with_sources_and_assumptions(
        requires,
        parameter_binding,
        state,
        spec_definitions,
        initial_assumptions,
    )?
    .into_iter()
    .map(|fact| fact.proposition)
    .collect())
}

/// One fact emitted while lowering the function's written requirement list.
///
/// This is a construction-time record, before later entry-context passes
/// add resource observations or definedness consequences.  Keeping the outer
/// source ordinal here avoids trying to reconstruct it from the final fact
/// vector, whose ordering deliberately differs from requirement order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::surface) struct LoweredRequirementFact {
    pub(in crate::surface) source_ordinal: usize,
    pub(in crate::surface) role: LoweredRequirementFactRole,
    pub(in crate::surface) proposition: Proposition,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::surface) enum LoweredRequirementFactRole {
    Principal,
    Guard(usize),
}

pub(in crate::surface) fn requirement_propositions_with_sources_and_assumptions(
    requires: &[Requirement],
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    spec_definitions: SpecDefinitions<'_>,
    initial_assumptions: &PureFactContext,
) -> Result<Vec<LoweredRequirementFact>, ClickError> {
    requirement_propositions_sharing_lowering_state(
        requires,
        parameter_binding,
        state,
        spec_definitions,
        initial_assumptions,
        &RequirementLoweringState::default(),
    )
}

/// The state proposition requirements are lowered at
/// (`requirement_lowering_state`), built on first use. Every requirement
/// lowered at one entry state with one parameter binding lowers at the same
/// state, so a caller lowering them one list at a time shares one.
#[derive(Default)]
pub(in crate::surface) struct RequirementLoweringState(
    std::cell::OnceCell<Result<ExecutionState, String>>,
);

pub(in crate::surface) fn requirement_propositions_sharing_lowering_state(
    requires: &[Requirement],
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    spec_definitions: SpecDefinitions<'_>,
    initial_assumptions: &PureFactContext,
    lowering_state: &RequirementLoweringState,
) -> Result<Vec<LoweredRequirementFact>, ClickError> {
    // A proposition requirement may contain a memory read whose range is
    // justified by another requirement, such as `1 <= n` before
    // `a[0] == 7` under `views a[0..n]`. Lower requirements independently
    // used to make this valid dependency invisible. Retry clauses that need
    // more facts after successfully lowered clauses have contributed their
    // propositions to the local assumption context. Keeping the result in
    // source order preserves the contract-to-kernel mapping.
    let mut lowered = (0..requires.len())
        .map(|_| None)
        .collect::<Vec<Option<Vec<Proposition>>>>();
    let mut errors = (0..requires.len())
        .map(|_| None)
        .collect::<Vec<Option<ClickError>>>();
    let mut pending = (0..requires.len()).collect::<Vec<_>>();
    // These are the function's own entry requirements: a member selected
    // through a pointer argument was checked by the caller, so it is
    // assumed and recorded (`PureFactContext::assume_entry_clause_spans`).
    let mut assumptions = initial_assumptions.clone().assume_entry_clause_spans();

    // Requirements may be written in either order, so use one retry pass
    // after the first pass has published the facts it could lower. A bounded
    // retry keeps setup work linear in the explicit requirement list rather
    // than turning a long dependency chain into repeated whole-list scans.
    for _ in 0..2 {
        if pending.is_empty() {
            break;
        }
        let mut next_pending = Vec::new();
        let mut made_progress = false;
        for index in std::mem::take(&mut pending) {
            let requirement = &requires[index];
            let result = match requirement {
                Requirement::LoadableSegment { .. } => {
                    loadable_requirement_props(requirement, parameter_binding, state, &assumptions)
                        .map(Some)
                }
                Requirement::Proposition(proposition) => lowering_state
                    .0
                    .get_or_init(|| {
                        requirement_lowering_state(parameter_binding, state)
                            .map_err(|error| error.message().to_string())
                    })
                    .as_ref()
                    .map_err(|message| ClickError::new(message.clone()))
                    .and_then(|lowering_state| {
                        requirement_proposition_and_facts_with_assumptions(
                            parameter_binding,
                            state,
                            lowering_state,
                            proposition,
                            spec_definitions,
                            &assumptions,
                        )
                    })
                    .map(|(proposition, facts)| {
                        Some(std::iter::once(proposition).chain(facts).collect())
                    }),
                Requirement::Resource(resource) => resource_clause_loadable_props_at_state(
                    resource,
                    parameter_binding,
                    state,
                    &assumptions,
                ),
            };
            let result = match result {
                Ok(Some(propositions)) => Ok(propositions),
                Ok(None) => continue,
                Err(error) => Err(error),
            };
            match result {
                Ok(propositions) => {
                    for proposition in &propositions {
                        assumptions = assumptions.assume_proposition(proposition.clone());
                    }
                    lowered[index] = Some(propositions);
                    made_progress = true;
                }
                Err(error) => {
                    errors[index] = Some(error);
                    next_pending.push(index);
                }
            }
        }
        if !made_progress {
            if next_pending.is_empty() {
                break;
            }
            pending = next_pending;
            break;
        }
        pending = next_pending;
    }

    if let Some(index) = pending.first() {
        return Err(errors[*index]
            .take()
            .expect("pending requirement always has a lowering error"));
    }

    let mut facts = Vec::new();
    let mut guards = Vec::new();
    for (source_ordinal, propositions) in lowered.into_iter().enumerate() {
        let Some(propositions) = propositions else {
            continue;
        };
        let mut propositions = propositions.into_iter();
        if let Some(fact) = propositions.next() {
            facts.push(LoweredRequirementFact {
                source_ordinal,
                role: LoweredRequirementFactRole::Principal,
                proposition: fact,
            });
        }
        guards.extend(
            propositions
                .enumerate()
                .map(|(guard_ordinal, proposition)| LoweredRequirementFact {
                    source_ordinal,
                    role: LoweredRequirementFactRole::Guard(guard_ordinal),
                    proposition,
                }),
        );
    }
    facts.extend(guards);
    Ok(facts)
}

/// Checked definedness facts implicit in accepting arithmetic requirements.
///
/// Evaluating a C comparison containing partial arithmetic first establishes
/// that arithmetic's evaluator guards. Record those guards explicitly so a
/// later call certificate can name the exact fact it consumed instead of
/// asking a simple statement step to repeat arithmetic reasoning.
pub(in crate::surface) fn requirement_definedness_surfaces(
    requires: &[Requirement],
) -> Vec<SyntaxProposition> {
    fn contains_partial_arithmetic(expression: &SyntaxTerm) -> bool {
        match expression {
            SyntaxTerm::Add(_, _)
            | SyntaxTerm::Subtract(_, _)
            | SyntaxTerm::Multiply(_, _)
            | SyntaxTerm::Divide(_, _)
            | SyntaxTerm::Remainder(_, _)
            | SyntaxTerm::ShiftLeft(_, _)
            | SyntaxTerm::RustShiftLeft(_, _)
            | SyntaxTerm::ShiftRight(_, _)
            | SyntaxTerm::RustShiftRight(_, _) => true,
            SyntaxTerm::BitwiseAnd(left, right)
            | SyntaxTerm::BitwiseOr(left, right)
            | SyntaxTerm::BitwiseXor(left, right) => {
                contains_partial_arithmetic(left) || contains_partial_arithmetic(right)
            }
            SyntaxTerm::BitwiseNot(body) => contains_partial_arithmetic(body),
            _ => false,
        }
    }

    fn collect<'a>(proposition: &'a SyntaxProposition, expressions: &mut Vec<&'a SyntaxTerm>) {
        match proposition {
            SyntaxProposition::Value(expression) => {
                if let SyntaxTerm::Proposition(body) = expression {
                    collect(body, expressions);
                }
            }
            SyntaxProposition::Comparison { left, right, .. } => {
                if contains_partial_arithmetic(left) {
                    expressions.push(left);
                }
                if contains_partial_arithmetic(right) {
                    expressions.push(right);
                }
            }
            SyntaxProposition::FloatClassification { expression, .. } => {
                if contains_partial_arithmetic(expression) {
                    expressions.push(expression);
                }
            }
            SyntaxProposition::And(left, right)
            | SyntaxProposition::Or(left, right)
            | SyntaxProposition::Implies(left, right) => {
                collect(left, expressions);
                collect(right, expressions);
            }
            SyntaxProposition::Not(body) => collect(body, expressions),
            // Bound-variable definedness must remain under its quantifier.
            SyntaxProposition::ForAll { .. }
            | SyntaxProposition::Exists { .. }
            | SyntaxProposition::RangeAll { .. }
            | SyntaxProposition::RangeAny { .. }
            | SyntaxProposition::Separate { .. }
            | SyntaxProposition::ResourceViewable { .. }
            | SyntaxProposition::Contains { .. }
            | SyntaxProposition::Loadable { .. }
            | SyntaxProposition::Defined { .. }
            | SyntaxProposition::IsA { .. }
            | SyntaxProposition::At { .. }
            | SyntaxProposition::PredicateCall { .. } => {}
        }
    }

    let mut result = Vec::new();
    for requirement in requires {
        let Requirement::Proposition(proposition) = requirement else {
            continue;
        };
        let mut expressions = Vec::new();
        collect(proposition, &mut expressions);
        for expression in expressions {
            if contract_expression_to_program_expression(expression).is_none() {
                continue;
            }
            let surface = SyntaxProposition::Defined {
                expression: expression.clone(),
            };
            if !result.contains(&surface) {
                result.push(surface);
            }
        }
    }
    result
}

pub(in crate::surface) fn requirement_definedness_propositions(
    requires: &[Requirement],
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    spec_definitions: SpecDefinitions<'_>,
) -> Result<Vec<(SyntaxProposition, Proposition)>, ClickError> {
    let mut result = Vec::new();
    for surface in requirement_definedness_surfaces(requires) {
        let kernel =
            requirement_proposition_prop(parameter_binding, state, &surface, spec_definitions)?;
        if matches!(normalize_proposition(&kernel), NormalizedProposition::True)
            || result
                .iter()
                .any(|(_, fact): &(SyntaxProposition, Proposition)| fact == &kernel)
        {
            continue;
        }
        result.push((surface, kernel));
    }
    Ok(result)
}

#[cfg(test)]
pub(in crate::surface) fn resource_context_from_requirements(
    requires: &[Requirement],
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    base_assumptions: &PureFactContext,
    definitions: Option<SpecDefinitions<'_>>,
) -> Result<ResourceContext, ClickError> {
    resource_context_visiting_clauses(
        requires,
        parameter_binding,
        state,
        base_assumptions,
        definitions,
        |_, _| {},
    )
}

/// The resources `requires` supplies at entry, showing `visit` each resource
/// requirement's index and the facts it lowered to.
fn resource_context_visiting_clauses(
    requires: &[Requirement],
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    base_assumptions: &PureFactContext,
    definitions: Option<SpecDefinitions<'_>>,
    mut visit: impl FnMut(usize, &[ResourceFact]),
) -> Result<ResourceContext, ClickError> {
    let mut context = state.resources().clone();
    // One section-local state, moved forward after each owning requirement.
    // Later references can select earlier binders without cloning the state
    // for every clause or introducing ownership beyond these requirements.
    let mut lowering_state = state.clone();
    // Moving the state forward changes only its resources, so every clause
    // reads the same parameter values and array references.
    let values =
        parameter_values(parameter_binding).map_err(|error| ClickError::new(error.message))?;
    let clause_parameters = ClauseParameters::new(parameter_binding.parameters, &values, state)
        .with_index(parameter_binding.index)
        .with_definitions(definitions);
    for (index, requirement) in requires.iter().enumerate() {
        // A resource consumed under a condition, `if sizeof(T) != 0 {
        // consumes allocation(b, sizeof(T)); }`, is not held at entry: the
        // call takes it only where its guard holds, and an entry that holds
        // less than the caller gave up is sound.
        if let Requirement::Resource(ResourceClause::Conditional { .. }) = requirement {
            continue;
        }
        if let Requirement::Resource(resource) = requirement {
            // This builds a provisional context under declared entry premises.
            // Resource arguments may contain
            // loads whose authority is supplied by another clause, so keep
            // those arguments symbolic here.  The entry context is checked by
            // the kernel section evaluator once all pure requirements and
            // clause supplies are available.
            let facts = ClauseLowering {
                parameters: &clause_parameters,
                entry_state: &lowering_state,
                state: &lowering_state,
                result: None,
                allow_symbolic_resource_arguments: true,
                base_assumptions,
            }
            .facts(resource)?;
            visit(index, &facts);
            context = context.unchecked_with_facts(facts);
            lowering_state = lowering_state.with_resource_context(context.clone());
        }
    }
    Ok(context)
}

#[cfg(test)]
pub(in crate::surface) fn lower_resource_clause(
    resource: &ResourceClause,
    parameter_binding: ParameterBinding<'_>,
    memory: &SymbolicMemory,
) -> Result<ResourceFact, ClickError> {
    let values = resource_clause_parameter_values(resource, parameter_binding)?;
    // A clause lowered against a bare memory stands at its own root point.
    let state = ExecutionState::at_point(&crate::kernel::ProgramPoint::starting_at(memory));
    lower_single_proof_clause(
        resource,
        &ClauseParameters::new(parameter_binding.parameters, &values, &state)
            .with_index(parameter_binding.index),
        &state,
        &state,
        None,
        &PureFactContext::new(),
    )
}

pub(in crate::surface) fn lower_resource_clause_at_state(
    resource: &ResourceClause,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Result<ResourceFact, ClickError> {
    lower_resource_clause_at_state_with_assumptions(
        resource,
        parameter_binding,
        state,
        None,
        &PureFactContext::new(),
        None,
    )
}

pub(in crate::surface) fn lower_resource_clause_facts_at_state(
    resource: &ResourceClause,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Result<Vec<ResourceFact>, ClickError> {
    let values = resource_clause_parameter_values(resource, parameter_binding)?;
    lower_resource_clause_facts_with_values(resource, parameter_binding, &values, state)
}

pub(in crate::surface) fn lower_resource_clause_at_state_with_result(
    resource: &ResourceClause,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    result: &crate::kernel::StoredExecutionValue,
) -> Result<ResourceFact, ClickError> {
    lower_resource_clause_at_state_with_assumptions(
        resource,
        parameter_binding,
        state,
        Some(FixedStateResult::Retained(result)),
        &PureFactContext::new(),
        None,
    )
}

/// Lowers a live proof operation's resource clause under its checked context.
/// Retain the persistent assumption handle, including its trusted equality
/// graph; do not reconstruct facts or publish ambient resources at this query.
pub(in crate::surface) fn lower_resource_clause_at_state_with_assumptions(
    resource: &ResourceClause,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    result: Option<FixedStateResult<'_>>,
    assumptions: &PureFactContext,
    definitions: Option<SpecDefinitions<'_>>,
) -> Result<ResourceFact, ClickError> {
    let values = resource_clause_parameter_values(resource, parameter_binding)?;
    let parameters = ClauseParameters::new(parameter_binding.parameters, &values, state)
        .with_index(parameter_binding.index)
        .with_definitions(definitions);
    lower_single_proof_clause(resource, &parameters, state, state, result, assumptions)
}

/// Lower a join interface at the current C bindings, under the proof's facts.
/// Its parameter names denote their current values, just as in `fold`.
pub(in crate::surface) fn lower_interface_resource_clause(
    resource: &ResourceClause,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    assumptions: &PureFactContext,
    definitions: SpecDefinitions<'_>,
) -> Result<ResourceFact, ClickError> {
    lower_resource_clause_at_current_locals_with_assumptions(
        resource,
        parameter_binding,
        state,
        None,
        assumptions,
        definitions,
    )
}

/// Lower a proof resource argument at the current C bindings, retaining only
/// the facts already checked at this frontier. These facts can identify an
/// owned cell through an alias; they do not assume the proposed fold's body.
pub(in crate::surface) fn lower_resource_clause_at_current_locals_with_assumptions(
    resource: &ResourceClause,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    result: Option<FixedStateResult<'_>>,
    assumptions: &PureFactContext,
    definitions: SpecDefinitions<'_>,
) -> Result<ResourceFact, ClickError> {
    lower_resource_clause_at_current_locals_with_entry_and_assumptions(
        resource,
        parameter_binding,
        state,
        state,
        result,
        assumptions,
        definitions,
    )
}

/// Explicit state arguments keep their function-entry state while ordinary
/// arguments use the current C bindings. Both states reach the existing typed
/// resource-argument evaluator; no argument is rewritten to a different cursor.
pub(in crate::surface) fn lower_resource_clause_at_current_locals_with_entry_and_assumptions(
    resource: &ResourceClause,
    parameter_binding: ParameterBinding<'_>,
    entry_state: &ExecutionState,
    state: &ExecutionState,
    result: Option<FixedStateResult<'_>>,
    assumptions: &PureFactContext,
    definitions: SpecDefinitions<'_>,
) -> Result<ResourceFact, ClickError> {
    let values = resource_clause_parameter_values(resource, parameter_binding)?;
    let array_refs = array_refs_for_values(parameter_binding, &values, &state.program_point());
    let (values, _) = contract_environment_at_state(&values, &array_refs, state);
    let parameters = ClauseParameters::new(parameter_binding.parameters, &values, state)
        .with_index(parameter_binding.index)
        .with_definitions(Some(definitions));
    lower_single_proof_clause(
        resource,
        &parameters,
        entry_state,
        state,
        result,
        assumptions,
    )
}

// Both explicit constructions and ordinary resource exchanges must resolve
// function calls in the argument list with the proof's specification scope.
fn lower_single_proof_clause(
    resource: &ResourceClause,
    parameters: &ClauseParameters<'_>,
    entry_state: &ExecutionState,
    state: &ExecutionState,
    result: Option<FixedStateResult<'_>>,
    assumptions: &PureFactContext,
) -> Result<ResourceFact, ClickError> {
    let lowering = ClauseLowering {
        parameters,
        entry_state,
        state,
        result,
        allow_symbolic_resource_arguments: false,
        base_assumptions: assumptions,
    };
    if matches!(resource, ResourceClause::MemoryAggregate { .. }) {
        let mut facts = lowering.facts(resource)?;
        if facts.len() != 1 {
            return Err(ClickError::new(format!(
                "resource clause expands to {} typed memory facts where one fact is required",
                facts.len()
            )));
        }
        return Ok(facts.pop().expect("resource clause fact count was checked"));
    }
    lowering.single(resource)
}

pub(in crate::surface) fn lower_resource_clause_facts_at_state_with_result_and_entry(
    resource: &ResourceClause,
    parameter_binding: ParameterBinding<'_>,
    entry_state: &ExecutionState,
    state: &ExecutionState,
    result: &crate::kernel::StoredExecutionValue,
    base_assumptions: &PureFactContext,
    definitions: Option<SpecDefinitions<'_>>,
) -> Result<Vec<ResourceFact>, ClickError> {
    let values = resource_clause_parameter_values(resource, parameter_binding)?;
    ClauseLowering {
        parameters: &ClauseParameters::new(parameter_binding.parameters, &values, state)
            .with_index(parameter_binding.index)
            .with_definitions(definitions),
        entry_state,
        state,
        result: Some(FixedStateResult::Retained(result)),
        allow_symbolic_resource_arguments: false,
        base_assumptions,
    }
    .facts(resource)
}

/// The parameters and argument values every resource clause lowered over one
/// memory reads, with the array references over that memory built on
/// first use. The clauses of one entry share it, so lowering each clause does
/// not rebuild a map over every parameter.
struct ClauseParameters<'a> {
    definitions: Option<SpecDefinitions<'a>>,
    parameters: &'a [crate::languages::interface::ImportedParameter],
    values: &'a ProgramValueBindings,
    state: &'a ExecutionState,
    index: Option<&'a crate::surface::ParameterIndex>,
    array_refs: std::cell::OnceCell<ClickArrayRefs>,
}

impl<'a> ClauseParameters<'a> {
    fn new(
        parameters: &'a [crate::languages::interface::ImportedParameter],
        values: &'a ProgramValueBindings,
        state: &'a ExecutionState,
    ) -> Self {
        Self {
            definitions: None,
            parameters,
            values,
            state,
            index: None,
            array_refs: std::cell::OnceCell::new(),
        }
    }

    /// These parameters with the binding's index, so the array references
    /// cover only the parameters `values` binds.
    fn with_index(self, index: Option<&'a crate::surface::ParameterIndex>) -> Self {
        Self { index, ..self }
    }

    fn with_definitions(self, definitions: Option<SpecDefinitions<'a>>) -> Self {
        Self {
            definitions,
            ..self
        }
    }

    fn array_refs(&self) -> &ClickArrayRefs {
        self.array_refs.get_or_init(|| {
            let binding = ParameterBinding {
                parameters: self.parameters,
                arguments: &[],
                index: self.index,
                naming: None,
                globals: None,
                mints: None,
            };
            array_refs_for_values(binding, self.values, &self.state.program_point())
        })
    }
}

struct ClauseLowering<'a> {
    parameters: &'a ClauseParameters<'a>,
    entry_state: &'a ExecutionState,
    state: &'a ExecutionState,
    result: Option<FixedStateResult<'a>>,
    allow_symbolic_resource_arguments: bool,
    base_assumptions: &'a PureFactContext,
}

impl ClauseLowering<'_> {
    fn argument_assumptions(&self) -> PureFactContext {
        if self.allow_symbolic_resource_arguments {
            self.base_assumptions
                .clone()
                .allow_symbolic_contract_loads()
                .prefer_symbolic_external_loads()
        } else {
            self.base_assumptions.clone()
        }
    }

    fn quantity(
        &self,
        original: &SyntaxTerm,
    ) -> Result<crate::kernel::StoredMachineTerm, ClickError> {
        let (quantity, quantity_state_source) =
            resource_argument_to_typed_program_expression_with_state(
                original,
                crate::languages::interface::InterfaceType::Int32,
            )?;
        let assumptions = self.argument_assumptions();
        let array_refs = self.parameters.array_refs();
        let quantity = evaluate_resource_argument_with_state(
            original,
            &quantity,
            quantity_state_source,
            &assumptions,
            ContractEnvironment::new(self.parameters.values, array_refs),
            self.entry_state,
            self.state,
            self.result,
        )
        .map_err(|error| error.with_context("could not lower declared resource quantity"))?;
        stored_resource_quantity(quantity)
    }

    fn memory_fact(
        &self,
        access: ResourceAccessMode,
        segment: &ContractSegment,
    ) -> Result<ResourceFact, ClickError> {
        let name = match access {
            ResourceAccessMode::Own => "write",
            ResourceAccessMode::View => "read",
        };
        // A projected segment names the address and bounds evaluated at
        // entry. The obligation still asks for ownership at this exit.
        let captured;
        let (state, parameters, result) = match segment.state {
            ContractSegmentState::Current => (self.state, self.parameters, self.result),
            ContractSegmentState::Old => {
                captured = ClauseParameters::new(
                    self.parameters.parameters,
                    self.parameters.values,
                    self.entry_state,
                )
                .with_index(self.parameters.index);
                (self.entry_state, &captured, None)
            }
        };
        let range = lower_resource_segment_with_values(
            name,
            segment,
            ContractEnvironment::new(parameters.values, parameters.array_refs()),
            state,
            result,
            segment_cell_width(segment)?,
            self.base_assumptions,
        )?;
        Ok(match access {
            ResourceAccessMode::Own => ResourceFact::own_memory(range),
            ResourceAccessMode::View => ResourceFact::view_memory(range),
        })
    }

    fn facts(&self, resource: &ResourceClause) -> Result<Vec<ResourceFact>, ClickError> {
        match resource {
            ResourceClause::MemoryAggregate { access, segments } => segments
                .iter()
                .map(|segment| self.memory_fact(*access, segment))
                .collect(),
            ResourceClause::Quantified { quantity, resource } => {
                let quantity = self.quantity(quantity)?;
                self.facts(resource)?
                    .into_iter()
                    .map(|lowered| {
                        let ResourceFact::Own(resource, _) = lowered else {
                            return Err(ClickError::new(
                                "declared resource quantity requires owned authority",
                            ));
                        };
                        Ok(ResourceFact::own_quantity(resource, quantity.clone()))
                    })
                    .collect()
            }
            _ => Ok(vec![self.single(resource)?]),
        }
    }

    fn single(&self, resource: &ResourceClause) -> Result<ResourceFact, ClickError> {
        let clause_parameters = self.parameters;
        let (entry_state, state, result) = (self.entry_state, self.state, self.result);
        let (parameters, values) = (clause_parameters.parameters, clause_parameters.values);
        match resource {
            ResourceClause::Conditional { .. } => Err(ClickError::new(
                "a verified function cannot yet consume a resource under a condition; a library or extern contract can, `if sizeof(T) != 0 { consumes allocation(b, sizeof(T)); }`",
            )),
            ResourceClause::Named { binding, resource } if binding.from_call => {
                // The produced instance records the arguments its call took; the
                // clause names it by binder only.
                let held = match binding.identity {
                    crate::kernel::ResourceBinder::Instance(identity) => state
                        .owned_resource_instance(identity)
                        .map(|instance| ResourceFact::own(Resource::Instance(instance.clone()))),
                    crate::kernel::ResourceBinder::Authority(identity) => {
                        state.resolve_named_authority(identity).cloned()
                    }
                };
                held.ok_or_else(|| {
                    ClickError::new(format!(
                        "no `{}` instance is held under the name `{}`; its arguments came \
                         from the call that produced it, so only that held instance can \
                         stand for it",
                        match resource.as_ref() {
                            ResourceClause::Declared { name, .. } => name.as_str(),
                            _ => "resource",
                        },
                        binding.name
                    ))
                })
            }
            ResourceClause::Named { binding, resource } => {
                let lowered = self.single(resource)?;
                if matches!(
                    lowered.resource(),
                    Resource::Memory(_)
                        | Resource::MutexGuard(_)
                        | Resource::MutexLive(_)
                        | Resource::MutexUse(_)
                ) {
                    // This lowering constructs the independent precondition. The
                    // kernel subsequently binds its name to the rooted occurrence.
                    return Ok(lowered);
                }
                let ResourceFact::Own(Resource::Composite { name, arguments }, _) = lowered else {
                    return Err(ClickError::new(
                        "named instance requires an owned resource definition",
                    ));
                };
                let schema = binding
                    .schema
                    .clone()
                    .ok_or_else(|| ClickError::new("resource instance has no checked schema"))?;
                // Ownership names select current fields, but the clause still
                // determines the required resource family, arguments, and schema.
                // Fields the binding minted introduce the contract's entry
                // model here, which its instance records.
                let held = state
                    .owned_resource_instance(binding.instance()?)
                    .map(|instance| instance.fields().clone());
                let introduces = held.is_none() && binding.fields.is_some();
                let introduction = if introduces {
                    crate::kernel::InstanceIntroduction::at(
                        state.program_point().id(),
                        &crate::kernel::model_fields::ModelMint::ContractEntry {
                            owner: std::sync::Arc::from(binding.name.as_str()),
                        },
                        None,
                    )
                } else {
                    crate::kernel::InstanceIntroduction::default()
                };
                let fields = held.or_else(|| binding.fields.clone()).ok_or_else(|| {
                    ClickError::new(format!(
                        "no `{}` instance is held under the name `{}`; name the instance a call \
                         produces with `let {{ binder: {} }} = step(callee, {{ ... }})`, or fold \
                         one under that name",
                        name, binding.name, binding.name
                    ))
                })?;
                let instance = crate::kernel::ResourceInstance::new_with_resource_arguments(
                    binding.instance()?,
                    name,
                    arguments,
                    schema,
                    fields,
                    lower_resource_reference_arguments(resource, state)?,
                )
                .ok_or_else(|| {
                    ClickError::new("resource instance fields do not match the declared schema")
                })?
                .introduced(introduction);
                // The contract's binder names the instance it introduces; an
                // unnamed clause is spelled as its resource call.
                let instance = if !introduces {
                    instance
                } else if binding.unnamed {
                    match resource.as_ref() {
                        ResourceClause::Declared {
                            name, arguments, ..
                        } => instance.with_source_name(
                            &crate::surface::diagnostics::describe_contract_expression(
                                &SyntaxTerm::Call {
                                    name: name.clone(),
                                    arguments: arguments.clone().into(),
                                },
                            ),
                        ),
                        _ => instance,
                    }
                } else {
                    instance.with_source_name(&binding.name)
                };
                Ok(ResourceFact::own(Resource::Instance(instance)))
            }
            ResourceClause::MemoryAggregate { .. } => Err(ClickError::new(
                "aggregate resource clauses require batch lowering",
            )),
            ResourceClause::Iterated(clause) => {
                let assumptions = self.argument_assumptions();
                lower_iterated_clause_with_values(
                    clause,
                    parameters,
                    values,
                    state,
                    result,
                    &assumptions,
                )
            }
            ResourceClause::Quantified { quantity, resource } => {
                let quantity = self.quantity(quantity)?;
                let lowered = self.single(resource)?;
                let ResourceFact::Own(resource, _) = lowered else {
                    return Err(ClickError::new(
                        "declared resource quantity requires owned authority",
                    ));
                };
                Ok(ResourceFact::own_quantity(resource, quantity))
            }
            ResourceClause::ViewMemory(segment) => {
                self.memory_fact(ResourceAccessMode::View, segment)
            }
            ResourceClause::OwnMemory(segment) => {
                self.memory_fact(ResourceAccessMode::Own, segment)
            }
            ResourceClause::Declared {
                type_schema: _,
                resource_type_arguments,
                resource_arguments: _,
                access,
                kind,
                name,
                arguments: resource_arguments,
                parameter_types,
            } => {
                if !resource_type_arguments.is_empty()
                    && (!matches!(
                        name.as_str(),
                        "mutex_use" | "authority" | "publisher" | "subscriber"
                    ) || resource_type_arguments.len() != 1)
                {
                    return Err(ClickError::new("unsupported resource type arguments"));
                }
                let assumptions = self.argument_assumptions();
                let array_refs = clause_parameters.array_refs();
                let mut resource_values = Vec::new();
                if resource_arguments.len() != parameter_types.len() {
                    return Err(ClickError::new(format!(
                        "resource `{name}` has malformed argument type metadata"
                    )));
                }
                for (index, (argument, parameter_type)) in
                    resource_arguments.iter().zip(parameter_types).enumerate()
                {
                    let (inner, source) = resource_argument_source(argument);
                    let value = if matches!(inner, SyntaxTerm::Call { .. }) {
                        let selected = match source {
                            crate::kernel::ResourceStateSource::Entry => entry_state,
                            crate::kernel::ResourceStateSource::Current
                            | crate::kernel::ResourceStateSource::Post => state,
                        };
                        crate::surface::proof::evaluate_expression_with_binding_policy(
                            inner,
                            &assumptions,
                            ContractEnvironment::new(values, array_refs),
                            selected,
                            result,
                            true,
                            clause_parameters.definitions,
                        )
                    } else {
                        let lowered =
                            resource_argument_to_typed_program_expression(inner, *parameter_type)?;
                        evaluate_resource_argument_with_state(
                            argument,
                            &lowered,
                            source,
                            &assumptions,
                            ContractEnvironment::new(values, array_refs),
                            entry_state,
                            state,
                            result,
                        )
                    }
                    .map_err(|error| {
                        error.with_context(format!(
                            "could not lower resource `{name}` argument {index}"
                        ))
                    })?;
                    let matches_type =
                        if name == ResourceFact::ALLOCATION_RESOURCE_NAME && index == 0 {
                            resource_value_matches_allocation_pointer(&value)
                        } else if name == ResourceFact::ALLOCATION_RESOURCE_NAME && index == 1 {
                            resource_value_matches_allocation_size(&value)
                        } else {
                            retained_value_matches_click_type(&value, *parameter_type)
                        };
                    if !matches_type {
                        let (naming_parameters, naming_arguments) =
                            crate::surface::diagnostics::value_naming_tables(values);
                        return Err(ClickError::new(format!(
                            "resource `{name}` argument {index} `{}` evaluated to `{}` of type `{}`, which does not match the parameter type `{}`",
                            crate::surface::diagnostics::describe_contract_expression(argument),
                            crate::surface::diagnostics::describe_execution_value(
                                &value,
                                ParameterBinding::new(&naming_parameters, &naming_arguments)
                            ),
                            crate::kernel::program_type_spelling(value.program_type()),
                            crate::surface::validation::describe_interface_type(*parameter_type)
                        )));
                    }
                    resource_values
                        .push(value.resource_argument_at_type(parameter_type.to_kernel_type()));
                }
                let only_pointer = || match resource_values.as_slice() {
                    [value] => value.pointer(),
                    _ => None,
                };
                if name == "mutex_guard" || name == "mutex_live" {
                    let Some(mutex) = only_pointer() else {
                        return Err(ClickError::new(format!("{name} expects one mutex pointer")));
                    };
                    let symbolic = self.allow_symbolic_resource_arguments;
                    let resource = if name == "mutex_guard" {
                        crate::kernel::program_mutex_guard_resource(
                            state,
                            mutex.address(),
                            symbolic,
                        )
                        .ok_or_else(|| ClickError::new("mutex_guard requires a live acquisition"))?
                    } else {
                        crate::kernel::program_mutex_live_resource(state, mutex.address(), symbolic)
                            .ok_or_else(|| {
                                ClickError::new("mutex_live requires a live initialization")
                            })?
                    };
                    return Ok(match access {
                        ResourceAccessMode::Own => resource,
                        ResourceAccessMode::View => ResourceFact::View(resource.resource().clone()),
                    });
                }
                if name == "authority" {
                    let anchor = crate::surface::AuthorityAnchor::new(resource_type_arguments)?;
                    let protected_fact = self.single(&anchor.clause)?;
                    let (family, arguments) = match protected_fact.resource() {
                        Resource::Composite { name, arguments }
                        | Resource::Token { name, arguments } => (name, arguments),
                        _ => {
                            return Err(ClickError::new(
                                "authority requires a declared resource type",
                            ));
                        }
                    };
                    return Ok(ResourceFact::own(
                        crate::kernel::ResourceDescription::population_authority(
                            family.clone(),
                            arguments.clone(),
                            anchor.schema.clone(),
                            anchor.population_arity,
                        )
                        .map_err(ClickError::new)?,
                    ));
                }
                if let Some(side) = crate::kernel::PublicationSide::for_keyword(name) {
                    let Some(flag) = only_pointer() else {
                        return Err(ClickError::new(format!(
                            "{name} expects one atomic flag pointer"
                        )));
                    };
                    let Some(
                        payload @ ResourceClause::Declared {
                            type_schema: Some(schema),
                            ..
                        },
                    ) = resource_type_arguments.first()
                    else {
                        return Err(ClickError::new(format!(
                            "{name} requires the published resource type"
                        )));
                    };
                    let fact = self.single(payload)?;
                    let Resource::Composite {
                        name: payload_name,
                        arguments,
                    } = fact.resource()
                    else {
                        return Err(ClickError::new(
                            "the published resource type must be a composite resource",
                        ));
                    };
                    let right = Resource::Publication(crate::kernel::PublicationRight::new(
                        side,
                        flag.address().clone(),
                        crate::kernel::ResourceDescription::new(
                            payload_name.clone(),
                            arguments.clone(),
                            schema.clone(),
                        ),
                    ));
                    return Ok(match access {
                        ResourceAccessMode::Own => ResourceFact::own(right),
                        ResourceAccessMode::View => ResourceFact::View(right),
                    });
                }
                if name == "mutex_use" {
                    let Some(mutex) = only_pointer() else {
                        return Err(ClickError::new("mutex_use expects one mutex pointer"));
                    };
                    let guard = if let Some(protected) = resource_type_arguments.first() {
                        let ResourceClause::Declared {
                            type_schema: Some(schema),
                            ..
                        } = protected
                        else {
                            return Err(ClickError::new(
                                "protected resource type has no checked schema",
                            ));
                        };
                        let fact = self.single(protected)?;
                        let Resource::Composite { name, arguments } = fact.resource() else {
                            return Err(ClickError::new(
                                "protected resource type must be a composite resource",
                            ));
                        };
                        crate::kernel::program_mutex_use_resource_with_type(
                            state,
                            mutex.address(),
                            crate::kernel::ResourceDescription::new(
                                name.clone(),
                                arguments.clone(),
                                schema.clone(),
                            ),
                        )
                    } else {
                        crate::kernel::program_mutex_use_resource(state, mutex.address())
                    };
                    return Ok(match access {
                        ResourceAccessMode::Own => guard,
                        ResourceAccessMode::View => ResourceFact::View(guard.resource().clone()),
                    });
                }
                let arguments = crate::kernel::ResourceArguments::from_stored(
                    resource_values
                        .into_iter()
                        .map(crate::kernel::StoredResourceField::from_program),
                );
                let resource = match kind {
                    ResourceKind::Composite => Resource::Composite {
                        name: name.clone(),
                        arguments,
                    },
                    ResourceKind::Token => Resource::Token {
                        name: name.clone(),
                        arguments,
                    },
                };
                Ok(match access {
                    ResourceAccessMode::Own => ResourceFact::own(resource),
                    ResourceAccessMode::View => ResourceFact::View(resource),
                })
            }
        }
    }
}

fn stored_resource_quantity(
    value: crate::kernel::ExecutionValue,
) -> Result<crate::kernel::StoredMachineTerm, ClickError> {
    if value.program_type() == ProgramType::Int32
        && let Some(term) = crate::kernel::StoredMachineTerm::from_value(value)
    {
        return Ok(term);
    }
    Err(ClickError::new(
        "declared resource quantity must evaluate to int32",
    ))
}

fn evaluate_resource_argument_with_state(
    original: &SyntaxTerm,
    lowered: &ProgramExpression,
    retained_state: crate::kernel::ResourceStateSource,
    assumptions: &PureFactContext,
    contract_environment: ContractEnvironment<'_>,
    entry_state: &ExecutionState,
    state: &ExecutionState,
    result: Option<FixedStateResult<'_>>,
) -> Result<crate::kernel::ExecutionValue, ClickError> {
    if retained_state == crate::kernel::ResourceStateSource::Entry {
        let (direct, _) =
            crate::surface::proof::capture_fixed_state_retained_expression_with_guards(
                original,
                assumptions,
                contract_environment,
                Default::default(),
                &PersistentBinderMap::default(),
                FixedStateFrame {
                    pre_state: entry_state,
                    state,
                    result,
                    at_exceptional_exit: false,
                    recorded_states: &RecordedStates::new(),
                },
                SpecDefinitions::without_structs(
                    &PredicateEnvironment::new(&[]),
                    &ClickFunctionEnvironment::new(&[]),
                ),
                &BTreeSet::new(),
            )
            .map_err(ClickError::new)?;
        return Ok(direct.into());
    }
    crate::surface::proof::evaluate_resource_argument_through_kernel(
        original,
        lowered,
        assumptions,
        contract_environment,
        state,
        result,
    )
}

fn lower_resource_clause_facts_with_values(
    resource: &ResourceClause,
    parameter_binding: ParameterBinding<'_>,
    values: &ProgramValueBindings,
    state: &ExecutionState,
) -> Result<Vec<ResourceFact>, ClickError> {
    let base_assumptions = PureFactContext::new();
    ClauseLowering {
        parameters: &ClauseParameters::new(parameter_binding.parameters, values, state)
            .with_index(parameter_binding.index),
        entry_state: state,
        state,
        result: None,
        allow_symbolic_resource_arguments: false,
        base_assumptions: &base_assumptions,
    }
    .facts(resource)
}

/// Whether this argument is the C null pointer constant standing at a
/// pointer-typed resource or pure-function parameter.
///
/// A walk that ends at the root of a parent-linked structure reaches a
/// position whose parent is null, and null is the only truthful spelling of
/// that argument: the parameter the body reassigned means its entry value at
/// the boundary, which is a different node. The same holds inside the model:
/// `rb_parent_is(sub, 0)` is how a pure function says "this subtree is the
/// root", and a caller should not have to write the null case out by hand.
/// `0` is already a contract expression, so this is the C null-pointer-constant
/// typing rule rather than new syntax.
pub(in crate::surface) fn argument_is_null_pointer_constant(
    argument: &SyntaxTerm,
    parameter_type: InterfaceType,
) -> bool {
    parameter_type.is_thin_pointer()
        && matches!(argument, SyntaxTerm::IntegerLiteral(text) if text == "0")
}

/// `resource_argument_to_program_expression` with the declared parameter type in
/// hand, so the null pointer constant lowers to that pointer type's null
/// value instead of an `int32` zero.
pub(in crate::surface) fn resource_argument_to_typed_program_expression(
    argument: &SyntaxTerm,
    parameter_type: InterfaceType,
) -> Result<ProgramExpression, ClickError> {
    if argument_is_null_pointer_constant(argument, parameter_type) {
        return Ok(crate::kernel::program_expression::typed_pointer_value(
            Address::null(),
            parameter_type.to_kernel_type(),
        ));
    }
    if let SyntaxTerm::AlgebraicConstructor {
        algebraic_type,
        variant,
        arguments,
    } = argument
        && let InterfaceType::Parameter(enum_type) = parameter_type
        && enum_type.is_enum()
    {
        // The parameter supplies the program enum's instance. Its
        // constructor checks the variant, arity and field types as it
        // does for the same expression in the imported program.
        if crate::surface::AlgebraicTypeApplication::of_enum_interface_type(parameter_type).as_ref()
            != Some(algebraic_type)
        {
            return Err(ClickError::new(
                "constructor does not match the resource's enum type",
            ));
        }
        return Ok(ProgramExpression::EnumConstruct {
            enum_type,
            variant: variant.clone(),
            fields: arguments
                .iter()
                .map(resource_argument_to_program_expression)
                .collect::<Result<_, _>>()?,
        });
    }
    resource_argument_to_program_expression(argument)
}

pub(in crate::surface) fn resource_argument_source(
    argument: &SyntaxTerm,
) -> (&SyntaxTerm, crate::kernel::ResourceStateSource) {
    match argument {
        SyntaxTerm::Old(inner) => (inner, crate::kernel::ResourceStateSource::Entry),
        other => (other, crate::kernel::ResourceStateSource::Current),
    }
}

/// Lowers a declared-resource argument together with the state that supplies
/// its value.  The surrounding resource clause still has its own state
/// (entry for requirements, post for produced resources); `old(...)` selects
/// the entry state for only this argument.
pub(in crate::surface) fn resource_argument_to_typed_program_expression_with_state(
    argument: &SyntaxTerm,
    parameter_type: InterfaceType,
) -> Result<(ProgramExpression, crate::kernel::ResourceStateSource), ClickError> {
    let (inner, source) = resource_argument_source(argument);
    Ok((
        resource_argument_to_typed_program_expression(inner, parameter_type)?,
        source,
    ))
}

pub(in crate::surface) fn resource_argument_to_program_expression(
    argument: &SyntaxTerm,
) -> Result<ProgramExpression, ClickError> {
    match argument {
        SyntaxTerm::MemoryLoad { .. } => {
            super::contract_substitution::contract_expression_as_program_expression(argument)
                .ok_or_else(|| {
                    ClickError::new("a state-dependent load is not a C resource argument")
                })
        }
        SyntaxTerm::MachineContext(..) => super::contract_substitution::contract_expression_to_program_expression(argument)
            .ok_or_else(|| ClickError::new("this machine calculation has no C resource argument form")),
        SyntaxTerm::IntegerContext(_) => Err(ClickError::new(
            "an Integer context is not a C resource argument",
        )),

        SyntaxTerm::Proposition(_) => Err(ClickError::new("a Prop is not a C resource argument")),
        SyntaxTerm::Resource(_) => {
            Err(ClickError::new("a Resource descriptor is not a C argument"))
        }
        SyntaxTerm::Lambda { .. } | SyntaxTerm::Apply { .. } => Err(ClickError::new(
            "a specification lambda application is not a C resource argument",
        )),

        SyntaxTerm::IntegerLiteral(text) => {
            let value = text.parse::<u64>().map_err(|_| {
                ClickError::new("an arbitrary Integer literal requires Integer context")
            })?;
            let value = if value <= i32::MAX as u64 {
                crate::kernel::int32(value as u32)
            } else if value <= i64::MAX as u64 {
                ProgramValue::int64_literal(value as i64)
            } else {
                return Ok(crate::kernel::program_expression::uint64_literal(value));
            };
            Ok(ProgramExpression::value(value))
        }
        SyntaxTerm::Negate(expression) => {
            if let SyntaxTerm::IntegerLiteral(text) = expression.as_ref()
                && let Ok(value) = text.parse::<u64>()
                && value <= (i32::MAX as u64) + 1
            {
                return Ok(ProgramExpression::value(crate::kernel::int32(0u32.wrapping_sub(value as u32))));
            }
            Ok(ProgramExpression::Negate(Box::new(
                resource_argument_to_program_expression(expression)?,
            )))
        }
        SyntaxTerm::ResourceField(_) => Err(ClickError::new(
            "resource fields are symbolic Click values, not C arguments",
        )),
        SyntaxTerm::Package {..} | SyntaxTerm::TypeValue(_) | SyntaxTerm::TypeOf(_) | SyntaxTerm::AlgebraicVariable { .. }
        | SyntaxTerm::AlgebraicConstructor { .. }
        | SyntaxTerm::AlgebraicMatch { .. } => Err(ClickError::new(
            "declared resource arguments do not yet accept algebraic values",
        )),
        SyntaxTerm::SequenceLiteral(_) | SyntaxTerm::SequenceConcat(_, _) => Err(ClickError::new(
            "declared resource arguments do not yet accept sequence values",
        )),
        // A cast, load or offset of an operand with no C form, such as a
        // pure function's value, has no C value to pass.
        SyntaxTerm::CUnary { .. } => {
            super::contract_substitution::contract_expression_as_program_expression(argument)
                .ok_or_else(|| {
                    ClickError::new(
                        "a C operation on a value with no C form is not a C resource argument",
                    )
                })
        }
        SyntaxTerm::QualifiedC {
            lowered: expression,
            ..
        }
        | SyntaxTerm::ProgramExpression(expression) => Ok(expression.clone()),
        SyntaxTerm::Field { lowered, .. } => Ok(lowered.clone()),
        SyntaxTerm::ArrayIndex { lowered, .. } => Ok(lowered.clone()),
        // A loop's pass count is a Click Integer, never a C value; a program
        // variable of that name is `program::iterations`.
        SyntaxTerm::Binding(name) if name == crate::surface::LOOP_ITERATIONS_NAME => Err(
            ClickError::new("a loop's `iterations` is an Integer, not a C value"),
        ),
        SyntaxTerm::Binding(name) | SyntaxTerm::ProgramBinding(name) => {
            Ok(ProgramExpression::Variable((name.clone()).into()))
        }
        SyntaxTerm::Add(left, right) => Ok(ProgramExpression::Add(
            Box::new(resource_argument_to_program_expression(left)?),
            Box::new(resource_argument_to_program_expression(right)?),
        )),
        SyntaxTerm::Subtract(left, right) => Ok(ProgramExpression::Subtract(
            Box::new(resource_argument_to_program_expression(left)?),
            Box::new(resource_argument_to_program_expression(right)?),
        )),
        SyntaxTerm::Multiply(left, right) => Ok(ProgramExpression::Multiply(
            Box::new(resource_argument_to_program_expression(left)?),
            Box::new(resource_argument_to_program_expression(right)?),
        )),
        SyntaxTerm::Divide(left, right) => Ok(ProgramExpression::Divide(
            Box::new(resource_argument_to_program_expression(left)?),
            Box::new(resource_argument_to_program_expression(right)?),
        )),
        SyntaxTerm::Remainder(left, right) => Ok(ProgramExpression::Remainder(
            Box::new(resource_argument_to_program_expression(left)?),
            Box::new(resource_argument_to_program_expression(right)?),
        )),
        SyntaxTerm::ShiftLeft(left, right) => Ok(ProgramExpression::ShiftLeft(
            Box::new(resource_argument_to_program_expression(left)?),
            Box::new(resource_argument_to_program_expression(right)?),
        )),
        SyntaxTerm::RustShiftLeft(left, right) => Ok(ProgramExpression::RustShiftLeft(
            Box::new(resource_argument_to_program_expression(left)?),
            Box::new(resource_argument_to_program_expression(right)?),
        )),
        SyntaxTerm::ShiftRight(left, right) => Ok(ProgramExpression::ShiftRight(
            Box::new(resource_argument_to_program_expression(left)?),
            Box::new(resource_argument_to_program_expression(right)?),
        )),
        SyntaxTerm::RustShiftRight(left, right) => Ok(ProgramExpression::RustShiftRight(
            Box::new(resource_argument_to_program_expression(left)?),
            Box::new(resource_argument_to_program_expression(right)?),
        )),
        SyntaxTerm::BitwiseAnd(left, right) => Ok(ProgramExpression::BitwiseAnd(
            Box::new(resource_argument_to_program_expression(left)?),
            Box::new(resource_argument_to_program_expression(right)?),
        )),
        SyntaxTerm::BitwiseOr(left, right) => Ok(ProgramExpression::BitwiseOr(
            Box::new(resource_argument_to_program_expression(left)?),
            Box::new(resource_argument_to_program_expression(right)?),
        )),
        SyntaxTerm::BitwiseXor(left, right) => Ok(ProgramExpression::BitwiseXor(
            Box::new(resource_argument_to_program_expression(left)?),
            Box::new(resource_argument_to_program_expression(right)?),
        )),
        SyntaxTerm::BitwiseNot(expression) => Ok(ProgramExpression::BitwiseNot(Box::new(
            resource_argument_to_program_expression(expression)?,
        ))),
        SyntaxTerm::Index(base, index) => Ok(ProgramExpression::Index(
            Box::new(resource_argument_to_program_expression(base)?),
            Box::new(resource_argument_to_program_expression(index)?),
        )),
        SyntaxTerm::Old(_)
        | SyntaxTerm::ResourceCount(_)
        | SyntaxTerm::ResourceWildcard
        | SyntaxTerm::RegionResult(_)
        | SyntaxTerm::RegionAllocation(_)
        | SyntaxTerm::RegionParameter { .. }
        | SyntaxTerm::At { .. }
        | SyntaxTerm::If { .. }
        | SyntaxTerm::RangeFold { .. }
        | SyntaxTerm::Call { .. }
        | SyntaxTerm::MethodCall { .. } => Err(ClickError::new(
            "this resource argument requires a C expression; a specification call must be a complete argument of a declared resource in a function contract",
        ).with_kind(crate::surface::ClickErrorKind::Unsupported)),
        SyntaxTerm::Exact(_) => Err(ClickError::new(
            "a declared resource argument is a C expression and has no `exact` read; read the place as ordinary C",
        )),
        SyntaxTerm::Let {
            name, value, body, ..
        } => {
            // A declared resource argument is a C expression, which has no
            // binding form: the let reads as the expression it names.
            let body = super::contract_substitution::substitute_contract_expression(
                body,
                &BTreeMap::from([(name.clone(), value.as_ref().clone())]),
            )
            .map_err(ClickError::new)?;
            resource_argument_to_program_expression(&body)
        }
    }
}

/// Whether the segment's base is `q + n` or `q - n` for a struct pointer `q`,
/// or a place inside the struct there. Clause bases are evaluated without
/// struct sizes, so such a step has no width.
fn steps_a_record_pointer(segment: &ContractSegment) -> bool {
    let mut base = &segment.base;
    let mut in_record = !matches!(segment.surface, ContractSegmentSurface::Range { .. });
    loop {
        base = match base {
            ProgramExpression::PointerOffsetBytes { pointer, .. } => {
                in_record = true;
                pointer
            }
            ProgramExpression::AddressOf(place) => place,
            ProgramExpression::TypedLoad { pointer, .. } => pointer,
            ProgramExpression::Add(..) | ProgramExpression::Subtract(..) => return in_record,
            _ => return false,
        };
    }
}

fn lower_resource_segment_with_values(
    resource_name: &str,
    segment: &ContractSegment,
    contract_environment: ContractEnvironment<'_>,
    state: &ExecutionState,
    result: Option<FixedStateResult<'_>>,
    element_width: u32,
    base_assumptions: &PureFactContext,
) -> Result<MemoryRange, ClickError> {
    // Resource ranges embed field loads symbolically (the canonical
    // `load(arg-memory@...)` forms), so segment evaluation must not
    // demand concrete loadability.
    let assumptions = base_assumptions
        .clone()
        .allow_symbolic_contract_loads()
        .prefer_symbolic_external_loads()
        // This pass names a clause; the kernel checks its establishment
        // against the actual pointer and resources at a call or fold.
        .assume_entry_clause_spans();
    let (surface_base, surface_start, surface_end) = match &segment.surface {
        ContractSegmentSurface::Range { base, start, end }
        | ContractSegmentSurface::RecordRange {
            base, start, end, ..
        } => (Some(base), Some(start), Some(end)),
        _ => (None, None, None),
    };
    let evaluate = |expression: &ProgramExpression, original: Option<&SyntaxTerm>| match original {
        Some(original) => crate::surface::proof::evaluate_resource_argument_through_kernel(
            original,
            expression,
            &assumptions,
            contract_environment,
            state,
            result,
        ),
        None => crate::surface::proof::evaluate_resource_fragment_through_kernel(
            expression,
            &assumptions,
            contract_environment,
            state,
            result,
        )
        .map_err(ClickError::new),
    };
    let base = evaluate(&segment.base, surface_base).map_err(|error| {
        // A parameter or local has no storage a contract can name.
        if let ProgramExpression::AddressOf(variable) = &segment.base
            && let ProgramExpression::Variable(name) = &**variable
        {
            // The contract names no object; it is the contract's mistake,
            // not Click's.
            return ClickError::new(format!(
                "could not lower `{resource_name}` resource: `{name}` alone names the variable itself, which a contract cannot own; write `*{name}` for the object it points at"
            ))
            .with_proof_refusal(crate::surface::ProofRefusal::Contract);
        }
        if steps_a_record_pointer(segment) {
            return ClickError::new(format!(
                "`{}` steps a struct pointer by `+` or `-`, which a resource clause does not support; write the element as a range, as in `q[1..2]` for `*(q + 1)`",
                super::super::diagnostics::describe_contract_segment(segment)
            ))
            .with_kind(crate::surface::ClickErrorKind::Type);
        }
        ClickError::new(format!(
            "could not lower `{resource_name}` resource: {} (segment {})",
            error.raw_summary(),
            super::super::diagnostics::describe_contract_segment(segment)
        ))
    })?;
    let Some(base) = base.pointer().cloned() else {
        return Err(ClickError::new(format!(
            "could not lower `{resource_name}` resource: segment base did not evaluate to a pointer"
        )));
    };
    // A local pointer has no function-parameter entry. Its evaluated typed
    // value still supplies the element width; do not use the legacy int32
    // default for ranges selected through a byte or wide-integer local.
    // Only a named pointer base uses this path. Field/address expressions
    // retain their explicitly supplied frontend layout widths.
    let element_width = if matches!(segment.surface, ContractSegmentSurface::Range { .. })
        && matches!(segment.base, ProgramExpression::Variable(_))
        && segment.stored_element_width().is_none()
    {
        base.program_type()
            .pointee_type()
            .map(ProgramType::byte_width)
            .unwrap_or(element_width)
    } else {
        element_width
    };
    let base_value = base;
    // A clause through a member pointer may not claim past the member
    // (`design/pointer-subobject-bounds.md`, D1). Constant bounds are
    // refused here by name; the kernel decides the rest when it checks
    // the step.
    let refuse_past_bounds = |range: MemoryRange| {
        let (start, end) = range.retained_bounds();
        if start.as_const().is_none() || end.as_const().is_none() {
            return Ok(range);
        }
        match crate::kernel::memory_range_bounds_refusal(
            &base_value,
            &range,
            &crate::kernel::PureFactContext::new(),
        ) {
            Some(message) => Err(ClickError::new(format!(
                "could not lower `{resource_name}` resource: {message}"
            ))),
            None => Ok(range),
        }
    };
    // A bound keeps its own integer type in the contract: a range with a
    // 64-bit bound is wide, and one with two `int32` bounds is not
    // (`design/typed-indices.md`, stage 2).
    let start_value = evaluate(&segment.start, surface_start).map_err(|error| {
        error.with_context(format!("could not lower `{resource_name}` resource"))
    })?;
    let end_value = evaluate(&segment.end, surface_end).map_err(|error| {
        error.with_context(format!("could not lower `{resource_name}` resource"))
    })?;
    // `*p` of a value of an abstract type is its whole object, `[p, p +
    // sizeof(T))`, whose size is the type's and no number Click knows.
    if let Some(ProgramType::Parameter(parameter)) = base_value.program_type().pointee_type()
        && parameter.has_abstract_size()
    {
        let index = |value: &crate::kernel::ExecutionValue| {
            let (format, word) = value.written_machine()?;
            match format {
                crate::kernel::MachineIntegerType::Int32
                | crate::kernel::MachineIntegerType::Int64 => {
                    word.written_input_view().written_word32()
                }
                crate::kernel::MachineIntegerType::UInt64 => {
                    let word = word.written_input_view();
                    word.uint64_constant()
                        .and_then(|n| u32::try_from(n).ok())
                        .or_else(|| word.written_word32())
                }
                _ => None,
            }
        };
        let whole_object = index(&end_value) == Some(1)
            || matches!(end_value.written_machine(), Some((crate::kernel::MachineIntegerType::UInt64, word))
                if crate::kernel::TypeParameterName::of_size_operand(word) == Some(parameter));
        if index(&start_value) != Some(0) || !whole_object {
            return Err(ClickError::new(format!(
                "could not lower `{resource_name}` resource: a range of more than one value of the abstract type `{}` is not supported; own each value as `*p`",
                parameter.name()
            )));
        }
        return Ok(MemoryRange::access_through(
            &base_value,
            ProgramType::Parameter(parameter),
        ));
    }
    let range = match MemoryRange::from_retained_bounds(
        &base_value,
        start_value.clone(),
        end_value.clone(),
        element_width,
    ) {
        Some(range) => range,
        None => {
            let bound = |value: crate::kernel::ExecutionValue, which| {
                value.narrow_range_index().ok_or_else(|| ClickError::new(format!(
                "could not lower `{resource_name}` resource: segment {which} did not evaluate to an integer index"
            )))
            };
            MemoryRange::from_retained_bounds(
                &base_value,
                bound(start_value, "start")?,
                bound(end_value, "end")?,
                element_width,
            )
            .expect("two narrow range indices")
        }
    };
    if range.kind() == crate::kernel::RangeIndexKind::Int32 {
        let (start, end) = range.retained_bounds();
        // Each literal bound is read at its own signedness: a negative
        // start names elements before the base.
        let literal =
            |bound: &crate::kernel::StoredMachineTerm| match bound.operand_view().written_leaf() {
                Some(crate::kernel::WrittenMachineLeaf::Literal(
                    crate::kernel::MachineIntegerType::Int32,
                    bits,
                )) => Some(i64::from(bits as u32 as i32)),
                Some(crate::kernel::WrittenMachineLeaf::Literal(
                    crate::kernel::MachineIntegerType::UInt32,
                    bits,
                )) => Some(i64::from(bits as u32)),
                _ => None,
            };
        if let Some(start) = literal(start)
            && let Some(end) = literal(end).or_else(|| end.as_const().map(i64::from))
            && end < start
        {
            return Err(ClickError::new(format!(
                "`{resource_name}` segment has an end before its start: {start}..{end}"
            ))
            .with_proof_refusal(crate::surface::ProofRefusal::Contract));
        }
    }
    refuse_past_bounds(range)
}

fn loadable_requirement_props(
    requirement: &Requirement,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Result<Vec<Proposition>, ClickError> {
    let memory = state.memory();
    if let Requirement::LoadableSegment { segment } = requirement
        && segment.state == ContractSegmentState::Current
    {
        let values = parameter_values(parameter_binding)?;
        // A requirement names the footprint and its formation conditions.
        // Collect these debts once; callers owe them and function entry
        // assumes them alongside the viewability requirement.
        let (range, formation) = crate::surface::proof::probe_open_obligations(|| {
            lower_resource_segment_with_values(
                "viewable",
                segment,
                ContractEnvironment::new(
                    &values,
                    &array_refs_for_parameters(
                        parameter_binding.parameters,
                        &values,
                        &state.program_point(),
                    ),
                )
                .with_parameters(parameter_binding),
                state,
                None,
                segment_cell_width(segment)?,
                assumptions,
            )
        });
        let range = range?;
        let mut guards = memory_range_loadable_guards(&range);
        guards.extend(
            formation
                .recorded
                .into_iter()
                .map(|requirement| requirement.proposition),
        );
        reject_impossible_range_guards(&guards, assumptions)?;
        let mut propositions = vec![memory_range_loadable_atom_prop(
            memory,
            state.memory_point(),
            &range,
        )];
        propositions.extend(guards);
        return Ok(propositions);
    }
    let (base, bytes, guards) = loadable_base_and_bytes(requirement, parameter_binding)?;
    reject_impossible_range_guards(&guards, assumptions)?;
    let mut propositions = vec![Proposition::MemoryLoadable {
        memory: memory.clone(),
        point: state.memory_point(),
        base,
        bytes,
        wide: false,
    }];
    propositions.extend(guards);
    Ok(propositions)
}

pub(in crate::surface) fn resource_clause_loadable_props_at_state(
    resource: &ResourceClause,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Result<Option<Vec<Proposition>>, ClickError> {
    // Naming an ownership requirement retains its endpoint domains alongside
    // the loadability fact, just as an explicit viewable requirement does.
    let (ranges, formation) = crate::surface::proof::probe_open_obligations(|| {
        resource_clause_memory_ranges_at_state(resource, parameter_binding, state)
    });
    let Some(ranges) = ranges? else {
        return Ok(None);
    };
    let loadable = ranges
        .iter()
        .map(|range| memory_range_loadable_atom_prop(state.memory(), state.memory_point(), range))
        .reduce(|left, right| Proposition::And(Box::new(left), Box::new(right)))
        .expect("memory resource clause has at least one range");
    // Every stated range carries its byte-count guards, whichever clause
    // states it. `owns p[lo..hi]` and an aggregate range mean the same thing
    // about `lo..hi` as `views p[lo..hi]` does, and the loadability rules read
    // all three at element granularity; a guard that rode along with one
    // clause and not another would make the same range mean two things.
    let mut propositions = vec![loadable];
    let guards = ranges
        .iter()
        .flat_map(memory_range_loadable_guards)
        .collect::<Vec<_>>();
    reject_impossible_range_guards(&guards, assumptions)?;
    propositions.extend(guards);
    propositions.extend(formation.recorded.into_iter().map(|debt| debt.proposition));
    Ok(Some(propositions))
}

fn reject_impossible_range_guards(
    guards: &[Proposition],
    assumptions: &PureFactContext,
) -> Result<(), ClickError> {
    if guards.iter().any(|guard| match guard {
        guard if guard.literal_condition() == Some((false, true)) => true,
        Proposition::ConditionIs(condition, true) => {
            assumptions.decide_boolean_operand(condition.producer_view()) == Some(false)
        }
        _ => false,
    }) {
        return Err(ClickError::new(
            "memory range requires the verifier to have assumed a condition fact that cannot hold",
        ));
    }
    Ok(())
}

pub(in crate::surface) fn resource_clause_memory_ranges_at_state(
    resource: &ResourceClause,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Result<Option<Vec<MemoryRange>>, ClickError> {
    let ranges = match resource {
        ResourceClause::Conditional { .. } => return Ok(None),
        ResourceClause::Named { .. } => return Ok(None),
        ResourceClause::ViewMemory(_) | ResourceClause::OwnMemory(_) => {
            let lowered = lower_resource_clause_at_state(resource, parameter_binding, state)?;
            vec![
                lowered
                    .memory_view_range()
                    .or_else(|| lowered.memory_own_range())
                    .expect("memory clause should lower to a memory range")
                    .clone(),
            ]
        }
        ResourceClause::MemoryAggregate { .. } => {
            lower_resource_clause_facts_at_state(resource, parameter_binding, state)?
                .into_iter()
                .map(|lowered| {
                    lowered
                        .memory_view_range()
                        .or_else(|| lowered.memory_own_range())
                        .expect("aggregate memory clause should lower to memory ranges")
                        .clone()
                })
                .collect()
        }
        ResourceClause::Declared { .. }
        | ResourceClause::Quantified { .. }
        | ResourceClause::Iterated(_) => return Ok(None),
    };
    Ok(Some(ranges))
}

pub(in crate::surface) fn memory_range_loadable_prop(
    memory: &SymbolicMemory,
    point: crate::kernel::program_point::PathLink,
    range: &MemoryRange,
) -> Proposition {
    memory_range_loadable_atom_prop(memory, point, range)
}

pub(in crate::surface) fn memory_range_loadable_atom_prop(
    memory: &SymbolicMemory,
    point: crate::kernel::program_point::PathLink,
    range: &MemoryRange,
) -> Proposition {
    range.loadable_fact(memory, point)
}

pub(in crate::surface) fn memory_range_loadable_guards(range: &MemoryRange) -> Vec<Proposition> {
    crate::kernel::memory_range_span_guard_spellings(range)
}

pub(in crate::surface) fn concrete_loadable_block(
    requirement: &Requirement,
    parameter_binding: ParameterBinding<'_>,
) -> Result<Option<(String, ConcreteMemoryRangeSeed)>, ClickError> {
    match requirement {
        Requirement::LoadableSegment { segment } => {
            // A segment's bounds read only parameters: they are evaluated at
            // the entry of an otherwise empty state.
            let state = ExecutionState::new().begin_function_entry_memory();
            let source_segment = segment;
            let Ok(segment) =
                evaluate_requirement_segment(parameter_binding, &state, source_segment)
            else {
                return Ok(None);
            };
            if !matches!(segment.range.base().offset.view(), OffsetView::Constant(0)) {
                return Ok(None);
            }
            let Some((0, end)) = segment.written_seed_bounds() else {
                return Ok(None);
            };
            if let Some(layout) = object_segment_layout(source_segment) {
                return Ok(Some((
                    format!("{:?}", segment.source),
                    object_range_seed(segment.range.base().clone(), layout),
                )));
            }
            let element_width = segment_cell_width(&segment.source)?;
            let bytes = end
                .checked_mul(element_width)
                .ok_or_else(|| ClickError::new("`viewable` segment overflows byte count"))?;
            Ok(Some((
                format!("{:?}", segment.source),
                ConcreteMemoryRangeSeed {
                    base: segment.range.base().clone(),
                    bytes,
                    element_width,
                    element_type: Some(segment_cell_type(&segment.source)?),
                    struct_layout: contract_segment_struct_layout(
                        parameter_binding.parameters,
                        source_segment,
                    )
                    .cloned(),
                }
                .with_element_cells(),
            )))
        }
        Requirement::Resource(_) | Requirement::Proposition(_) => Ok(None),
    }
}

pub(in crate::surface) fn concrete_access_resource_blocks(
    resource: &ResourceClause,
    parameter_binding: ParameterBinding<'_>,
) -> Result<Vec<(String, ConcreteMemoryRangeSeed)>, ClickError> {
    let segments = match resource {
        ResourceClause::Conditional { .. } => return Ok(vec![]),
        ResourceClause::Named { .. } => return Ok(vec![]),
        ResourceClause::ViewMemory(segment) | ResourceClause::OwnMemory(segment) => {
            vec![segment]
        }
        ResourceClause::MemoryAggregate { segments, .. } => segments.iter().collect(),
        ResourceClause::Declared { .. }
        | ResourceClause::Quantified { .. }
        | ResourceClause::Iterated(_) => {
            return Ok(Vec::new());
        }
    };
    let mut result = Vec::new();
    // An uninitialized segment's bytes hold no value to seed.
    for segment in segments
        .into_iter()
        .filter(|segment| !segment.is_uninitialized())
    {
        // A segment's bounds read only parameters: they are evaluated at the
        // entry of an otherwise empty state.
        let state = ExecutionState::new().begin_function_entry_memory();
        let source_segment = segment;
        let Ok(segment) = evaluate_requirement_segment(parameter_binding, &state, source_segment)
        else {
            continue;
        };
        let Some((start, end)) = segment.written_seed_bounds() else {
            continue;
        };
        if end < start {
            return Err(ClickError::new(format!(
                "resource segment has an end before its start: {start}..{end}"
            ))
            .with_proof_refusal(crate::surface::ProofRefusal::Contract));
        }
        if let Some(layout) = object_segment_layout(source_segment)
            && start == 0
        {
            result.push((
                format!("{:?}", segment.source),
                object_range_seed(segment.range.base().clone(), layout),
            ));
            continue;
        }
        let element_width = segment_cell_width(&segment.source)?;
        let element_count = end - start;
        let bytes = element_count
            .checked_mul(element_width)
            .ok_or_else(|| ClickError::new("`write` segment overflows byte count"))?;
        result.push((
            format!("{:?}", segment.source),
            ConcreteMemoryRangeSeed {
                base: segment.written_start_pointer(),
                bytes,
                element_width,
                element_type: Some(segment_cell_type(&segment.source)?),
                struct_layout: contract_segment_struct_layout(
                    parameter_binding.parameters,
                    source_segment,
                )
                .cloned(),
            }
            .with_element_cells(),
        ));
    }
    Ok(result)
}

pub(in crate::surface) fn loadable_base_and_bytes(
    requirement: &Requirement,
    parameter_binding: ParameterBinding<'_>,
) -> Result<(Address, crate::kernel::StoredMachineTerm, Vec<Proposition>), ClickError> {
    match requirement {
        Requirement::LoadableSegment { segment } => {
            // A segment's bounds read only parameters: they are evaluated at
            // the entry of an otherwise empty state.
            let state = ExecutionState::new().begin_function_entry_memory();
            let segment = evaluate_requirement_segment(parameter_binding, &state, segment)
                .map_err(|message| {
                    ClickError::new(format!("could not lower `viewable` segment: {message}"))
                })?;
            if let Some((start, end)) = segment.written_seed_bounds()
                && end < start
            {
                return Err(ClickError::new(format!(
                    "`viewable` segment has an end before its start: {start}..{end}"
                ))
                .with_proof_refusal(crate::surface::ProofRefusal::Contract));
            }
            let bytes = segment.range.loadable_byte_count();
            // A written `viewable(p[a..b])` states the same range a `views
            // p[a..b]` clause does, so it carries the same guards in the same
            // spellings (`memory_range_loadable_guards`): the endpoint form
            // memory reasoning reads and the signed count form a proof can
            // write, such as `n <= 1073741823` for `p[0..n]` of `int32`.
            let guards = memory_range_loadable_guards(&segment.range);
            Ok((segment.written_start_pointer(), bytes, guards))
        }
        Requirement::Proposition(_) | Requirement::Resource(_) => {
            Err(ClickError::new("expected viewable requirement"))
        }
    }
}

/// The struct layout behind `*p` for a struct-pointer parameter `p`.
/// Such a segment is one complete object, not a run of int32 words, so its
/// cells take the field types of the layout.
/// The byte runs, from a memory clause's start, that hold values: a scalar
/// field's leading bytes, or each field of the objects it names. A
/// call checks only these for initialization; the rest of the range is
/// padding. `None` is every byte, which a range whose length is not a
/// constant gets.
pub(in crate::surface) fn contract_segment_value_runs(
    _parameters: &[crate::languages::interface::ImportedParameter],
    segment: &ContractSegment,
) -> Option<std::sync::Arc<[(u32, u32)]>> {
    const OBJECT_LIMIT: u32 = 4096;
    if let Some(width) = segment.scalar_field_value_bytes() {
        return Some(std::sync::Arc::from([(0, width)]));
    }
    let (layout, count) = match &segment.surface {
        ContractSegmentSurface::RecordRange { layout, .. } => {
            (&layout.layout, constant_segment_length(segment)?)
        }
        _ => (object_segment_layout(segment)?, 1),
    };
    if layout.symbolic_layout().is_some() {
        return None;
    }
    if count > OBJECT_LIMIT {
        return None;
    }
    let fields = layout.value_byte_runs();
    let size = layout.size_bytes();
    // A range past 4 GiB is refused where its bytes are counted.
    count.checked_mul(size)?;
    Some(
        (0..count)
            .flat_map(|index| {
                fields
                    .iter()
                    .map(move |(offset, width)| (index * size + offset, *width))
            })
            .collect(),
    )
}

/// The number of cells a segment with literal bounds covers.
fn constant_segment_length(segment: &ContractSegment) -> Option<u32> {
    let bound = |bound: &ProgramExpression| {
        bound
            .machine_word(crate::kernel::MachineIntegerType::Int32)?
            .word32_constant()
    };
    bound(&segment.end)?.checked_sub(bound(&segment.start)?)
}

/// The gaps in each element of a memory clause that hold no value, whatever
/// the number of elements: the padding of a struct, or of a scalar field's
/// slot.
pub(in crate::surface) fn contract_segment_padding(
    segment: &ContractSegment,
) -> Option<crate::kernel::ObjectPadding> {
    if let Some(width) = segment.scalar_field_value_bytes() {
        let slot = constant_segment_length(segment)?.checked_mul(segment.cell_width()?)?;
        return crate::kernel::ObjectPadding::outside_runs(slot, [(0, width)]);
    }
    let layout = match &segment.surface {
        ContractSegmentSurface::RecordRange { layout, .. } => &layout.layout,
        _ => object_segment_layout(segment)?,
    };
    // An object of a symbolic layout has no numbered bytes to call a gap: a
    // byte is known to hold a value only through the field that covers it.
    if layout.symbolic_layout().is_some() {
        return None;
    }
    crate::kernel::ObjectPadding::outside_runs(layout.size_bytes(), layout.value_byte_runs())
}

pub(in crate::surface) fn object_segment_layout(
    segment: &ContractSegment,
) -> Option<&crate::languages::interface::RecordLayout> {
    // A whole object carries the layout its struct declares, whatever
    // reached the pointer to it.
    match &segment.surface {
        ContractSegmentSurface::Object(layout)
        | ContractSegmentSurface::ObjectPlace { layout, .. } => Some(&layout.layout),
        _ => None,
    }
}

/// One complete struct object as a memory range seed: a single element of
/// the layout's size, materialized field by field.
fn object_range_seed(
    base: Address,
    layout: &crate::languages::interface::RecordLayout,
) -> ConcreteMemoryRangeSeed {
    ConcreteMemoryRangeSeed {
        base,
        bytes: layout.size_bytes(),
        element_width: layout.size_bytes(),
        element_type: None,
        struct_layout: Some(layout.clone()),
    }
}

/// The width of the cells `segment` steps by ([`ContractSegment::cell_width`]).
pub(in crate::surface) fn segment_cell_width(segment: &ContractSegment) -> Result<u32, ClickError> {
    segment.cell_width().ok_or_else(|| untyped_segment(segment))
}

/// The type of the cells `segment` covers ([`ContractSegment::cell_type`]).
pub(in crate::surface) fn segment_cell_type(
    segment: &ContractSegment,
) -> Result<ProgramType, ClickError> {
    segment.cell_type().ok_or_else(|| untyped_segment(segment))
}

/// A range elaboration gave no cell type: its base points to no scalar or
/// pointer, such as a function pointer, whose target is code.
fn untyped_segment(segment: &ContractSegment) -> ClickError {
    ClickError::new(untyped_range_message(segment)).with_kind(crate::surface::ClickErrorKind::Type)
}

/// Why a range whose base points to no scalar or pointer cell names no
/// cells, and what to write instead.
pub(in crate::surface) fn untyped_range_message(segment: &ContractSegment) -> String {
    if let Some(ProgramType::Parameter(parameter)) = segment.cell_type() {
        return format!(
            "`{}` steps over the type parameter `{}`, whose size differs between its instances",
            crate::surface::diagnostics::describe_contract_segment(segment),
            parameter.name()
        );
    }
    format!(
        "`{}` has no element type: its base does not point to an integer, float or pointer, \
         so the range names no cells (a function pointer points to code); name the pointer's \
         own cell, as in `memory(s->f)`, or cast the base to a typed pointer",
        crate::surface::diagnostics::describe_contract_segment(segment)
    )
}

pub(in crate::surface) fn set_resource_record_layout(
    cells: &mut crate::kernel::ResourceCellLayout,
    record: &crate::languages::interface::RecordLayout,
) {
    // An embedded record has no scalar decoding. Observe its declared
    // leaves at their offsets, as for an object with a symbolic layout.
    let mut fields: Vec<_> = record
        .typed_leaf_fields()
        .map(|(_, offset, ty)| {
            let ty = ty.to_kernel_type();
            let (ty, count) = ty.flat_array_parts().unwrap_or((ty, 1));
            (offset, ty, count)
        })
        .collect();
    fields.sort_by_key(|&(offset, _, _)| offset);
    // A packed sequence of int32 fields exposes the same word range as an
    // int32 array. Retain the run's read source across a later disjoint store,
    // including when the object is reached through a local pointer.
    let width = ProgramType::Int32.byte_width();
    let covered = fields.iter().try_fold(0u32, |next, &(offset, ty, count)| {
        if next != offset || ty != ProgramType::Int32 {
            return None;
        }
        next.checked_add(count.checked_mul(width)?)
    });
    if covered == Some(record.size_bytes()) && !fields.is_empty() {
        cells.element_type = ProgramType::Int32;
        cells.field_count = Some(record.size_bytes() / width);
        cells.fields = None;
    } else {
        cells.fields = Some(fields.into());
    }
}

pub(in crate::surface) fn resource_cell_layout(
    segment: &ContractSegment,
    plain_body: bool,
) -> Result<crate::kernel::ResourceCellLayout, ClickError> {
    let element_type = segment_cell_type(segment)?;
    let mut layout = crate::kernel::ResourceCellLayout {
        element_type,
        field_count: declared_segment_observation_count(segment),
        fields: None,
        // A resource body that names one integer through a pointer to it.
        plain_integer: plain_body
            && matches!(segment.surface, ContractSegmentSurface::Range { .. })
            && matches!(
                segment.base,
                ProgramExpression::Variable(_) | ProgramExpression::Value(_)
            )
            && element_type == ProgramType::Int32,
        padding: contract_segment_padding(segment),
    };
    if let Some(record) = object_segment_layout(segment)
        && record.symbolic_layout().is_none()
    {
        set_resource_record_layout(&mut layout, record);
    }
    Ok(layout)
}

pub(in crate::surface) fn declared_segment_observation_count(
    segment: &ContractSegment,
) -> Option<u32> {
    segment.field_element_type()?;
    match &segment.base {
        ProgramExpression::TypedLoad {
            value_type: ty @ ProgramType::Array(..),
            ..
        } => ty.flat_array_parts().map(|(_, count)| count),
        _ => Some(1),
    }
}

fn contract_expression_struct_layout<'a>(
    parameters: &'a [crate::languages::interface::ImportedParameter],
    expression: &ProgramExpression,
) -> Option<&'a crate::languages::interface::RecordLayout> {
    match expression {
        ProgramExpression::Variable(name) => parameters
            .iter()
            .find(|parameter| parameter.matches_binding(name))
            .and_then(crate::languages::interface::ImportedParameter::struct_layout),
        ProgramExpression::Add(left, right) => contract_expression_struct_layout(parameters, left)
            .or_else(|| contract_expression_struct_layout(parameters, right)),
        ProgramExpression::Subtract(left, _) => contract_expression_struct_layout(parameters, left),
        _ => None,
    }
}

fn contract_segment_struct_layout<'a>(
    parameters: &'a [crate::languages::interface::ImportedParameter],
    segment: &'a ContractSegment,
) -> Option<&'a crate::languages::interface::RecordLayout> {
    if let ContractSegmentSurface::RecordRange { layout, .. } = &segment.surface {
        return Some(&layout.layout);
    }
    // A field segment already carries the leaf's physical type and width.
    // Treating its base as an aggregate range would expand every struct field
    // at the leaf's address, which can install a different typed cell there.
    if segment.field_element_type().is_some() {
        return None;
    }
    contract_expression_struct_layout(parameters, &segment.base)
}

pub(in crate::surface) fn requirement_proposition_prop(
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    proposition: &SyntaxProposition,
    spec_definitions: SpecDefinitions<'_>,
) -> Result<Proposition, ClickError> {
    requirement_proposition_prop_with_assumptions(
        parameter_binding,
        state,
        proposition,
        spec_definitions,
        &PureFactContext::new(),
    )
}

pub(in crate::surface) fn requirement_proposition_prop_with_assumptions(
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    proposition: &SyntaxProposition,
    spec_definitions: SpecDefinitions<'_>,
    assumptions: &PureFactContext,
) -> Result<Proposition, ClickError> {
    requirement_proposition_and_facts_with_assumptions(
        parameter_binding,
        state,
        &requirement_lowering_state(parameter_binding, state)?,
        proposition,
        spec_definitions,
        assumptions,
    )
    .map(|(proposition, _)| proposition)
}

/// The entry state with the parameters bound to their argument values where
/// it does not bind them: the state every requirement of one list is lowered
/// at, built once for the list.
fn requirement_lowering_state(
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Result<ExecutionState, ClickError> {
    let mut lowering_state = state.clone();
    for (parameter, argument) in parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
    {
        let ProgramExpression::Value(value) = argument else {
            return Err(ClickError::new(format!(
                "could not build contract environment for parameter `{}`",
                parameter.name()
            )));
        };
        if !lowering_state
            .locals()
            .contains_name(parameter.binding_name())
        {
            lowering_state =
                lowering_state.with_retained_local(parameter.binding_name(), value.value().clone());
        }
    }
    Ok(lowering_state)
}

fn requirement_proposition_and_facts_with_assumptions(
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    lowering_state: &ExecutionState,
    proposition: &SyntaxProposition,
    spec_definitions: SpecDefinitions<'_>,
    assumptions: &PureFactContext,
) -> Result<(Proposition, Vec<Proposition>), ClickError> {
    // The requirement is elaborated as the contract elaborates it and
    // lowered by the kernel at the entry state with the parameters bound
    // (`requirement_lowering_state`).
    // A function's requirement is elaborated from its declarations, which
    // its own binding carries.
    let globals = parameter_binding.globals.cloned().ok_or_else(|| {
        ClickError::new("a requirement is lowered without its function's global declarations")
            .with_kind(crate::surface::ClickErrorKind::Internal)
    })?;
    // A clause elaboration refuses is the contract's mistake, refused as a
    // theorem's clause is; only a form elaboration could not type is the
    // verifier's.
    let spec = crate::surface::lowering::elaborate_requirement_proposition(
        parameter_binding,
        state,
        proposition,
        spec_definitions,
        globals,
    )
    .map_err(|error| {
        if matches!(
            error.kind(),
            crate::surface::ClickErrorKind::Internal | crate::surface::ClickErrorKind::Proof
        ) && error.proof_refusal().is_none()
            && !crate::surface::typed_surface::is_unelaborated(error.message())
        {
            error.with_proof_refusal(crate::surface::ProofRefusal::Contract)
        } else {
            error
        }
    })?;
    let (lowered, facts, obligations, _) =
        crate::kernel::program_lower_spec_proposition_with_checked_obligations(
            lowering_state,
            &spec,
            None,
            assumptions,
            assumptions,
        )
        .map_err(|error| {
            let clause = crate::surface::diagnostics::describe_click_proposition(proposition);
            // A cast the profile cannot represent is the contract's own
            // mistake: report it as a contract error with the same reason.
            if error.limit.is_none()
                && let Some(runtime) = error
                    .dropped_runtime_error
                    .as_ref()
                    .filter(|runtime| runtime.is_contract_expression_refusal())
            {
                return ClickError::new(format!(
                    "could not lower requirement `{clause}`: {}",
                    runtime.kernel_summary()
                ))
                .with_proof_refusal(crate::surface::ProofRefusal::Contract);
            }
            let refusal = match error.limit {
                Some(limit) => crate::kernel::ContractEntryRefusal::from_limit(
                    &format!("could not lower requirement `{clause}`"),
                    limit,
                ),
                None => crate::kernel::ContractEntryRefusal::Internal(format!(
                    "could not lower requirement `{clause}`: {}",
                    error.message,
                )),
            };
            crate::surface::proof::contract_entry_refusal(refusal)
        })?;
    // A requirement may read only memory the function's entry justifies:
    // cells the entry holds, a resource it views or owns, or a loadability
    // the requirements state.
    if let Some(obligation) = obligations.iter().find(|obligation| {
        !crate::kernel::execution_state_justifies_loadability_obligation(
            lowering_state,
            obligation.proposition(),
            assumptions,
        )
    }) {
        return Err(ClickError::new(format!(
            "{}{}",
            crate::surface::diagnostics::describe_missing_pure_fact(
                obligation.proposition(),
                &[],
                &[],
                parameter_binding,
                &[],
            ),
            folded_matched_instance_note(lowering_state, parameter_binding, assumptions)
        ))
        .with_proof_refusal(crate::surface::ProofRefusal::Contract));
    }
    // The kernel selected this lowering path, and every outstanding read
    // obligation was checked above. Its auxiliary facts include the checked
    // population lower bound; retaining them avoids losing ownership-derived
    // facts when the written requirement observes a count.
    let facts = { facts };
    Ok((lowered, facts))
}

pub(in crate::surface) fn parameter_values(
    parameter_binding: ParameterBinding<'_>,
) -> Result<ProgramValueBindings, ClickError> {
    crate::instrumentation::record_deterministic_work(parameter_binding.parameters.len());
    parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
        .map(|(parameter, argument)| {
            let ProgramExpression::Value(value) = argument else {
                return Err(ClickError::new(format!(
                    "could not build contract environment for parameter `{}`",
                    parameter.name()
                )));
            };
            Ok((parameter.name().to_string(), value.retained().clone()))
        })
        .collect()
}

/// The values of the parameters among `names`, or of every parameter when
/// the binding has no index. A name that is not a parameter is skipped.
pub(in crate::surface) fn parameter_values_named(
    parameter_binding: ParameterBinding<'_>,
    names: &BTreeSet<String>,
) -> Result<ProgramValueBindings, ClickError> {
    let Some(index) = parameter_binding.index else {
        return parameter_values(parameter_binding);
    };
    names
        .iter()
        .filter_map(|name| {
            let position = index.position(name)?;
            Some((
                &parameter_binding.parameters[position],
                parameter_binding.arguments.get(position)?,
            ))
        })
        .map(|(parameter, argument)| {
            let ProgramExpression::Value(value) = argument else {
                return Err(ClickError::new(format!(
                    "could not build contract environment for parameter `{}`",
                    parameter.name()
                )));
            };
            Ok((parameter.name().to_string(), value.retained().clone()))
        })
        .collect()
}

/// The array references of the parameters `values` binds: with the binding's
/// index, found from those values alone rather than from every parameter.
pub(in crate::surface) fn array_refs_for_values(
    parameter_binding: ParameterBinding<'_>,
    values: &ProgramValueBindings,
    point: &crate::kernel::ProgramPoint,
) -> ClickArrayRefs {
    let Some(index) = parameter_binding.index else {
        return array_refs_for_parameters(parameter_binding.parameters, values, point);
    };
    values
        .iter()
        .filter_map(|(name, value)| {
            let parameter = &parameter_binding.parameters[index.position(name)?];
            let element_type = parameter
                .interface_type()
                .to_kernel_type()
                .subscript_type()?;
            let ProgramValue::Pointer(pointer) = value else {
                return None;
            };
            Some((
                name.clone(),
                ClickArrayRef {
                    point: point.clone(),
                    pointer: pointer.address().clone(),
                    element_type,
                },
            ))
        })
        .collect()
}

/// The parameter names explicitly read by a resource clause. Iterated clauses
/// retain their existing environment construction until their binders are handled.
fn resource_clause_referenced_names(resource: &ResourceClause) -> Option<BTreeSet<String>> {
    match resource {
        ResourceClause::ViewMemory(segment) | ResourceClause::OwnMemory(segment) => Some(
            super::source_layout::contract_segment_referenced_names(segment),
        ),
        ResourceClause::MemoryAggregate { segments, .. } => Some(
            segments
                .iter()
                .flat_map(super::source_layout::contract_segment_referenced_names)
                .collect(),
        ),
        ResourceClause::Declared {
            arguments,
            resource_type_arguments,
            ..
        } => {
            let mut names = BTreeSet::new();
            for argument in arguments {
                collect_contract_expression_referenced_names(argument, &mut names);
            }
            for resource_type in resource_type_arguments {
                names.extend(resource_clause_referenced_names(resource_type)?);
            }
            Some(names)
        }
        ResourceClause::Named { resource, .. } => resource_clause_referenced_names(resource),
        ResourceClause::Quantified { quantity, resource } => {
            let mut names = resource_clause_referenced_names(resource)?;
            collect_contract_expression_referenced_names(quantity, &mut names);
            Some(names)
        }
        ResourceClause::Conditional { .. } | ResourceClause::Iterated(_) => None,
    }
}

/// The parameter values lowering `resource` reads.
pub(in crate::surface) fn resource_clause_parameter_values(
    resource: &ResourceClause,
    parameter_binding: ParameterBinding<'_>,
) -> Result<ProgramValueBindings, ClickError> {
    match resource_clause_referenced_names(resource) {
        Some(names) => parameter_values_named(parameter_binding, &names),
        None => parameter_values(parameter_binding),
    }
}

pub(in crate::surface) fn array_refs_for_parameters(
    parameters: &[crate::languages::interface::ImportedParameter],
    values: &ProgramValueBindings,
    point: &crate::kernel::ProgramPoint,
) -> ClickArrayRefs {
    crate::instrumentation::record_deterministic_work(parameters.len());
    parameters
        .iter()
        .filter_map(|parameter| {
            let element_type = parameter
                .interface_type()
                .to_kernel_type()
                .subscript_type()?;
            let Some(ProgramValue::Pointer(pointer)) = values.get(parameter.name()) else {
                return None;
            };
            Some((
                parameter.name().to_string(),
                ClickArrayRef {
                    point: point.clone(),
                    pointer: pointer.address().clone(),
                    element_type,
                },
            ))
        })
        .collect()
}

/// Capturing an argument preserves only its reference, never its current fields
/// or ownership. The retained scope also contains already transferred instances.
pub(in crate::surface) fn lower_resource_reference_arguments(
    resource: &ResourceClause,
    state: &ExecutionState,
) -> Result<Vec<crate::kernel::ResourceReference>, ClickError> {
    let ResourceClause::Declared {
        resource_arguments, ..
    } = resource
    else {
        return Ok(Vec::new());
    };
    resource_arguments
        .iter()
        .map(|binding| {
            crate::instrumentation::record_deterministic_work(1);
            state
                .resource_instance_fields(binding.instance()?)
                .map(crate::kernel::ResourceReference::from_instance)
                .ok_or_else(|| {
                    ClickError::new(format!("Requires resource reference `{}`", binding.name))
                })
        })
        .collect()
}

#[cfg(test)]
mod input_identity_tests {
    use super::*;

    #[test]
    fn resource_clause_keeps_checked_fields_and_quantities_at_both_states() {
        use crate::kernel::{
            ExecutionValue, KernelTerm, KernelTermExport, KernelType, MachineBinaryOp,
            MachineIntegerType,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let atom =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(10993619));
        let root = KernelTerm::machine_binary_shared(
            MachineIntegerType::Int32,
            MachineBinaryOp::Add,
            [atom.clone(), atom],
        );
        let input = SyntaxTerm::ProgramExpression(ProgramExpression::value(
            ExecutionValue::Shared(root.clone()),
        ));
        let state = ExecutionState::new();
        for expression in [input.clone(), SyntaxTerm::Old(Box::new(input))] {
            let resource = ResourceClause::Quantified {
                quantity: expression.clone(),
                resource: Box::new(ResourceClause::Declared {
                    access: ResourceAccessMode::Own,
                    kind: ResourceKind::Token,
                    name: "checked_token".to_string(),
                    arguments: vec![expression],
                    type_schema: None,
                    resource_type_arguments: Vec::new(),
                    resource_arguments: Vec::new(),
                    parameter_types: vec![InterfaceType::Int32],
                }),
            };
            let exports = KernelTermExport::machine_export_count();
            let fact =
                lower_resource_clause_at_state(&resource, ParameterBinding::default(), &state)
                    .unwrap();
            let ResourceFact::Own(Resource::Token { arguments, .. }, quantity) = fact else {
                panic!("owned token")
            };
            assert_eq!(quantity.root(), Some(&root));
            assert_eq!(arguments.program_value(0).unwrap().shared(), Some(&root));
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn pointer_input_names_are_stable_and_function_specific() {
        let first = input_scope("input-identity-first");
        let second = input_scope("input-identity-second");
        assert_eq!(
            input_pointer_variable(first, 0).unwrap(),
            input_pointer_variable(input_scope("input-identity-first"), 0).unwrap()
        );
        assert_ne!(
            input_pointer_variable(first, 0).unwrap(),
            input_pointer_variable(first, 1).unwrap()
        );
        assert_ne!(
            input_pointer_variable(first, 0).unwrap(),
            input_pointer_variable(second, 0).unwrap()
        );
    }

    #[test]
    fn input_names_ignore_allocation_history_and_cover_large_parameter_lists() {
        let expected = (0..130)
            .map(|index| input_pointer_variable(input_scope("stable-target"), index).unwrap())
            .collect::<Vec<_>>();
        for order in [vec![0, 1, 2, 3], vec![3, 1, 0, 2]] {
            reset_input_identities();
            for function in order {
                for index in 0..130 {
                    input_pointer_variable(input_scope(&format!("unrelated-{function}")), index)
                        .unwrap();
                }
            }
            let actual = (0..130)
                .map(|index| input_pointer_variable(input_scope("stable-target"), index).unwrap())
                .collect::<Vec<_>>();
            assert_eq!(actual, expected);
            assert_eq!(
                actual
                    .iter()
                    .collect::<std::collections::HashSet<_>>()
                    .len(),
                130
            );
            assert!(
                actual
                    .iter()
                    .all(|v| (INPUT_VARIABLE_BASE..INPUT_VARIABLE_CEILING).contains(&v.0))
            );
        }
    }

    #[test]
    fn input_identity_collisions_fail_without_aliasing_or_renumbering() {
        reset_input_identities();
        let scope = input_scope("collision-target");
        let variable = input_pointer_variable(scope, 0).unwrap();
        INPUT_VARIABLES.with(|variables| variables.borrow_mut().clear());
        INPUT_VARIABLE_OWNERS.with(|owners| owners.borrow_mut().insert(variable, (scope, 1)));
        assert!(
            input_pointer_variable(scope, 0)
                .unwrap_err()
                .message()
                .contains("identity collision")
        );
        assert!(INPUT_VARIABLES.with(|variables| variables.borrow().is_empty()));
        reset_input_identities();
        assert_eq!(
            input_pointer_variable(input_scope("collision-target"), 0).unwrap(),
            variable
        );
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/surface/lowering/resource_lowering/input_identity_tests.rs");
        include!("../../scaling_tests/surface/lowering/resource_lowering/entry_setup_tests.rs");
    }
}

#[cfg(test)]
mod entry_cell_tests {
    use super::*;

    #[test]
    fn entry_seeded_float_cells_retain_their_point() {
        let _session = crate::kernel::VerificationSession::enter();
        let entry = ExecutionState::new().begin_function_entry_memory();
        let source = entry.program_point();
        let base = Address::new(
            crate::kernel::AddressBase::ExternalArgument,
            AddressOffset::constant(0),
        );
        for ty in [ProgramType::Float32, ProgramType::Float64] {
            let width = ty.byte_width();
            let ranges = BTreeMap::from([(
                "input".into(),
                ConcreteMemoryRangeSeed {
                    base: base.clone(),
                    bytes: 8 * width,
                    element_width: width,
                    element_type: Some(ty),
                    struct_layout: None,
                },
            )]);
            let memory =
                memory_with_symbolic_loadable_cells(entry.memory().clone(), &source, &ranges);
            let cell = base.offset_by_bytes(4 * width);
            let value = match memory.load(&cell) {
                ExpressionOutcome::Value(value) => value,
                other => panic!("expected a seeded {ty:?} cell, got {other:?}"),
            };
            let Some(crate::kernel::FloatOperandView::Shared(root)) =
                crate::kernel::FloatOperandView::from_value(&value)
            else {
                panic!("expected a retained float");
            };
            let (point, address, kind) = root.float_read_parts().expect("a symbolic float read");
            assert_eq!(point.read_version_id(), source.id());
            assert_eq!(*address, cell);
            assert_eq!(kind, crate::kernel::LoadKind::of_type(ty).unwrap());
        }
    }

    #[test]
    fn entry_seeded_compact_cells_retain_their_point_without_visiting_other_slots() {
        let _session = crate::kernel::VerificationSession::enter();
        let entry = ExecutionState::new().begin_function_entry_memory();
        let source = entry.program_point();
        let address = |variable| {
            Address::new(
                crate::kernel::AddressBase::ExternalArgument,
                AddressOffset::variable(crate::kernel::Variable(variable)),
            )
        };
        let integer_base = address(1_009_104);
        let generic_base = address(1_009_105);
        let generic = ProgramType::Parameter(crate::kernel::TypeParameterName::intern("SeededT"));
        let mut work = Vec::new();
        for count in [4, 16, 64, 256] {
            let typed_range = |base: &Address, ty: ProgramType| ConcreteMemoryRangeSeed {
                base: base.clone(),
                bytes: count * ty.byte_width(),
                element_width: ty.byte_width(),
                element_type: Some(ty),
                struct_layout: None,
            };
            let ranges = BTreeMap::from([
                (
                    "words".into(),
                    typed_range(&integer_base, ProgramType::Int32),
                ),
                ("items".into(), typed_range(&generic_base, generic)),
            ]);
            let memory =
                memory_with_symbolic_loadable_cells(entry.memory().clone(), &source, &ranges);
            let ((word, item), cost) = crate::instrumentation::measure_deterministic_work(|| {
                (
                    memory.load(&integer_base.offset_by_bytes(4)),
                    memory.load(&generic_base.offset_by_bytes(generic.byte_width())),
                )
            });
            let ExpressionOutcome::Value(ProgramValue::Int32(word)) = word else {
                panic!("seeded integer cell");
            };
            let ExpressionOutcome::Value(ProgramValue::Parameter(item)) = item else {
                panic!("seeded generic cell");
            };
            let crate::kernel::AlgebraicTermNode::MemoryLoad { point: generic, .. } = &item.node
            else {
                panic!("generic cell must name its read");
            };
            let (integer, _, _) = word
                .operand_view()
                .written_read_parts()
                .expect("seeded integer cell");
            assert_eq!(integer.read_version_id(), source.id());
            assert_eq!(generic.read_version_id(), source.id());
            let installed = entry.clone().with_function_entry_memory(memory);
            let symbolic_element = integer_base.with_offset(crate::kernel::AddressOffset::add(
                integer_base.offset.clone(),
                crate::kernel::test_terms::int32_var_offset(crate::kernel::Variable(1_009_106), 4),
            ));
            assert_eq!(
                installed
                    .program_point()
                    .ordinary_typed_version(&symbolic_element, ProgramType::Int32),
                Some(integer.clone()),
            );
            work.push(cost);
        }
        assert_eq!(work, vec![work[0]; work.len()]);
    }
}

#[cfg(test)]
mod segment_cell_tests {
    use super::*;

    fn range(element_type: Option<ProgramType>) -> ContractSegment {
        let base = ProgramExpression::Variable(crate::kernel::BindingName::Named("p".into()));
        ContractSegment {
            element_type,
            uninitialized: false,
            state: ContractSegmentState::Current,
            base: base.clone(),
            start: crate::kernel::program_expression::int32_literal(0),
            end: crate::kernel::program_expression::int32_literal(4),
            surface: ContractSegmentSurface::Range {
                base: SyntaxTerm::ProgramExpression(base),
                start: SyntaxTerm::IntegerLiteral("0".into()),
                end: SyntaxTerm::IntegerLiteral("4".into()),
            },
        }
    }

    // A range's cells come from its elaborated type alone: one elaboration
    // left untyped is refused, not read as `int32` words.
    #[test]
    fn a_range_elaboration_left_untyped_has_no_cells() {
        let untyped = range(None);
        let width = segment_cell_width(&untyped).unwrap_err();
        assert!(
            width.message.contains("has no element type"),
            "{}",
            width.message
        );
        assert_eq!(width.kind(), crate::surface::ClickErrorKind::Type);
        assert!(segment_cell_type(&untyped).is_err());
        let bytes = range(Some(ProgramType::UInt8));
        assert_eq!(segment_cell_width(&bytes).unwrap(), 1);
        assert_eq!(segment_cell_type(&bytes).unwrap(), ProgramType::UInt8);
    }
}
