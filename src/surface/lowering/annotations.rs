use super::*;
use crate::kernel::{AlgebraicTermNode, LoopEffectOrigin, SpecIntegerExpression};
use crate::surface::validation::{pointee_less_access_message, pointee_less_pointer_spelling};
use std::sync::Arc;

/// The refusal of `left + right` or `left - right` whose operands are
/// spelled as [`pointee_less_pointer_spelling`] gives: a `void *` stepped by
/// an offset is kept (one-byte steps, as in C), anything else through a
/// pointer without a pointee type is refused.
fn pointee_less_step_refusal(
    left: Option<&'static str>,
    right: Option<&'static str>,
    subtract: bool,
) -> Option<&'static str> {
    match (left, right) {
        (Some("void *"), None) => None,
        (None, Some("void *")) if !subtract => None,
        (left, right) => left.or(right),
    }
}

pub(super) fn typed_let_program_value(
    value: SpecExpression,
    click_type: Option<&ClickType>,
) -> SpecExpression {
    match click_type {
        Some(ClickType::Program(
            ty @ (InterfaceType::Pointer(interned!(InterfaceType::Void))
            | InterfaceType::Pointer(interned!(InterfaceType::Opaque))),
        )) => SpecExpression::PointerCoercion(Box::new(value), ty.to_kernel_type()),
        Some(ClickType::Program(ty)) => value.at_machine_type(ty.to_kernel_type()),
        _ => value,
    }
}

fn cast_pure_function_array_pointer(
    pointer: SpecExpression,
    destination: ProgramType,
) -> SpecExpression {
    use crate::kernel::{AddressBase, ExecutionValue, OffsetTree, OffsetView};
    if let SpecExpression::Value(value) = &pointer
        && let ExecutionValue::Native(ProgramValue::Pointer(literal)) = value.value()
        && matches!(literal.address().base, AddressBase::StringLiteral { .. })
        && matches!(literal.address().offset.view(), OffsetView::Constant(0))
        && matches!(
            (literal.program_type(), destination),
            (
                ProgramType::Pointer(interned!(ProgramType::Int8)),
                ProgramType::Pointer(interned!(ProgramType::UInt8))
            ) | (
                ProgramType::Pointer(interned!(ProgramType::UInt8)),
                ProgramType::Pointer(interned!(ProgramType::Int8))
            )
        )
    {
        // A cast between character pointers keeps the existing byte view.
        // Form this literal's typed value once so each lowering of the
        // elaborated call receives the same exact producer.
        return SpecExpression::value(ProgramValue::Pointer(
            literal.clone().with_type(destination),
        ));
    }
    SpecExpression::Cast(Box::new(pointer), destination)
}

/// The elements a pointer step of `count` moves by: `backward` is the count's
/// type in `p - k`. C moves back by the value of `k`, but `0 - k` of an
/// unsigned `k` wraps in its width, so an unsigned count is negated as an
/// `int64`. A `uint64` count owes that it fits one, as no object is larger.
fn step_elements(count: SpecExpression, backward: Option<ProgramType>) -> SpecExpression {
    let cast = |value, ty| SpecExpression::Cast(Box::new(value), ty);
    let count = match backward {
        None => return count,
        Some(ProgramType::UInt32) => cast(cast(count, ProgramType::UInt64), ProgramType::Int64),
        Some(ProgramType::UInt64) => SpecExpression::Requires {
            requirement: Box::new(SpecProposition::Comparison {
                left: count.clone(),
                operator: crate::kernel::ComparisonOperator::LessEqual,
                right: SpecExpression::value(ProgramValue::uint64_literal(i64::MAX as u64)),
            }),
            value: Box::new(cast(count, ProgramType::Int64)),
        },
        Some(_) => count,
    };
    SpecExpression::Subtract(Box::new(SpecExpression::int32_literal(0)), Box::new(count))
}

// Each lowering context binds its quantifier, fold and `match` variables as
// its own producer, counting from zero, so they are separate from every other
// identity and from another context's, whatever their numbers.
fn allocate_quantifier_variable(
    next: &mut u64,
    producer: crate::kernel::Producer,
) -> Result<Variable, String> {
    let variable = Variable::produced(producer, *next);
    *next = next
        .checked_add(1)
        .ok_or("quantifier variable identity exhausted")?;
    Ok(variable)
}

/// The `AlgebraicBinder` variable a Surface binder index names. Written
/// binders use their list position, below
/// [`crate::kernel::proof::CaseBinderAllocator::FIRST_BINDER`]; case binders a
/// proof `match` issued lie at or above it and round-trip through here too, so
/// the two ranges never meet.
pub(in crate::surface) fn algebraic_binder_variable(
    binder_index: usize,
) -> Result<Variable, String> {
    let index = u64::try_from(binder_index).map_err(|_| "too many algebraic binders")?;
    Ok(Variable::produced(
        crate::kernel::Producer::AlgebraicBinder,
        index,
    ))
}

fn integer_comparison_operator(
    operator: ComparisonOperator,
) -> Result<crate::kernel::IntegerComparisonOperator, String> {
    Ok(match operator {
        ComparisonOperator::Equal => crate::kernel::IntegerComparisonOperator::Equal,
        ComparisonOperator::NotEqual => crate::kernel::IntegerComparisonOperator::NotEqual,
        ComparisonOperator::LessThan => crate::kernel::IntegerComparisonOperator::LessThan,
        ComparisonOperator::LessEqual => crate::kernel::IntegerComparisonOperator::LessEqual,
        ComparisonOperator::GreaterThan => crate::kernel::IntegerComparisonOperator::GreaterThan,
        ComparisonOperator::GreaterEqual => crate::kernel::IntegerComparisonOperator::GreaterEqual,
        ComparisonOperator::In => return Err("Integer expressions do not support `in`".to_string()),
    })
}

/// The scalar cell types supported by `exact`.
fn exact_readable_type(value_type: ProgramType) -> bool {
    value_type.is_bool_or_numeric_up_to_64_bits()
        // A value of a type parameter, as a generic record's `T` field:
            // the kernel keys its reads by a point as it does a scalar's.
            || matches!(value_type, ProgramType::Parameter(_)
    ) || value_type.is_thin_pointer()
}

/// One loop's declared measure as the loop head carries it: the lowered
/// ranking components, or the resource binder a structural measure names.
#[derive(Clone, Debug, Eq, PartialEq)]
enum LoopMeasureClauses {
    Ranking(Vec<crate::kernel::RankingComponent>),
    Structural(String),
}

/// The state a `decreases` component names, when it names one at all.
///
/// A measure is read at two states, so a component that fixes its own state
/// is not a measure. This says which form fixed it, so the refusal can name
/// the spelling the user wrote.
enum FixedMeasureState {
    /// `old(...)`: the function's entry state.
    Old,
    /// `at(<selector>, ...)`: a recorded state, including a loop's entry.
    At(ProgramPointSelector),
}

impl FixedMeasureState {
    fn spelling(&self) -> String {
        match self {
            Self::Old => "old(...)".to_string(),
            Self::At(selector) => format!(
                "at({}, ...)",
                crate::surface::diagnostics::describe_program_point_selector(selector)
            ),
        }
    }
}

/// The fixed state one declared `decreases` component names, if any.
///
/// Work is linear in the component, which is the declared expression; nothing
/// ambient is walked.
fn fixed_measure_state(expression: &SyntaxTerm) -> Option<FixedMeasureState> {
    let either = |left: &SyntaxTerm, right: &SyntaxTerm| {
        fixed_measure_state(left).or_else(|| fixed_measure_state(right))
    };
    match expression {
        SyntaxTerm::MachineContext(_, value) | SyntaxTerm::IntegerContext(value) => {
            fixed_measure_state(value)
        }

        SyntaxTerm::Proposition(_) => None,
        SyntaxTerm::Resource(_) => None,
        SyntaxTerm::RegionResult(_)
        | SyntaxTerm::RegionAllocation(_)
        | SyntaxTerm::RegionParameter { .. } => None,
        SyntaxTerm::Lambda { body, .. } => fixed_measure_state(body),
        SyntaxTerm::Apply {
            function,
            arguments,
        } => {
            fixed_measure_state(function).or_else(|| arguments.iter().find_map(fixed_measure_state))
        }

        SyntaxTerm::Old(_) => Some(FixedMeasureState::Old),
        SyntaxTerm::At { selector, .. } => Some(FixedMeasureState::At(selector.clone())),
        SyntaxTerm::Package { .. }
        | SyntaxTerm::TypeValue(_)
        | SyntaxTerm::TypeOf(_)
        | SyntaxTerm::IntegerLiteral(_)
        | SyntaxTerm::QualifiedC { .. }
        | SyntaxTerm::ResourceField(_)
        | SyntaxTerm::AlgebraicVariable { .. }
        | SyntaxTerm::Binding(_)
        | SyntaxTerm::ProgramBinding(_)
        | SyntaxTerm::ProgramExpression(_)
        | SyntaxTerm::CUnary { .. }
        | SyntaxTerm::MemoryLoad { .. }
        | SyntaxTerm::ResourceWildcard => None,
        SyntaxTerm::AlgebraicConstructor { arguments, .. } => {
            arguments.iter().find_map(fixed_measure_state)
        }
        SyntaxTerm::Call { arguments, .. } => arguments.iter().find_map(fixed_measure_state),
        SyntaxTerm::MethodCall {
            receiver,
            arguments,
            ..
        } => {
            fixed_measure_state(receiver).or_else(|| arguments.iter().find_map(fixed_measure_state))
        }
        SyntaxTerm::SequenceLiteral(elements) => elements.iter().find_map(fixed_measure_state),
        SyntaxTerm::ResourceCount(resource) => match resource.as_ref() {
            ResourceClause::Declared { arguments, .. } => {
                arguments.iter().find_map(fixed_measure_state)
            }
            _ => None,
        },
        SyntaxTerm::AlgebraicMatch { scrutinee, arms } => fixed_measure_state(scrutinee)
            .or_else(|| arms.iter().find_map(|arm| fixed_measure_state(&arm.body))),
        SyntaxTerm::Field { base, .. }
        | SyntaxTerm::Negate(base)
        | SyntaxTerm::Exact(base)
        | SyntaxTerm::BitwiseNot(base) => fixed_measure_state(base),
        SyntaxTerm::ArrayIndex { base, .. } => fixed_measure_state(base),
        SyntaxTerm::SequenceConcat(left, right)
        | SyntaxTerm::Add(left, right)
        | SyntaxTerm::Subtract(left, right)
        | SyntaxTerm::Multiply(left, right)
        | SyntaxTerm::Divide(left, right)
        | SyntaxTerm::Remainder(left, right)
        | SyntaxTerm::ShiftLeft(left, right)
        | SyntaxTerm::RustShiftLeft(left, right)
        | SyntaxTerm::ShiftRight(left, right)
        | SyntaxTerm::RustShiftRight(left, right)
        | SyntaxTerm::BitwiseAnd(left, right)
        | SyntaxTerm::BitwiseOr(left, right)
        | SyntaxTerm::BitwiseXor(left, right)
        | SyntaxTerm::Index(left, right) => either(left, right),
        SyntaxTerm::If {
            then_branch,
            else_branch,
            ..
        } => either(then_branch, else_branch),
        SyntaxTerm::RangeFold {
            start,
            end,
            initial,
            body,
            ..
        } => fixed_measure_state(start)
            .or_else(|| fixed_measure_state(end))
            .or_else(|| fixed_measure_state(initial))
            .or_else(|| fixed_measure_state(body)),
        SyntaxTerm::Let { value, body, .. } => either(value, body),
    }
}

mod comparison_elaboration;
mod observations;
mod read_state;
pub(in crate::surface) use comparison_elaboration::ContractLetKind;
mod declarations;
mod declared_scope;
mod elaborator;
mod predicate_scope;
mod typing_environment;
use declarations::Declarations;
use elaborator::Elaborator;
pub(in crate::surface) use elaborator::{ElaboratedProofClause, elaborate_proof_clause};
use typing_environment::{PointInputs, TypingEnvironment};
#[cfg(test)]
mod elaboration_tests;
#[cfg(test)]
mod tests;

impl SpecBinding {
    fn click_type(&self) -> Option<ClickType> {
        match self {
            Self::Variable(ty) => ty.map(ClickType::Program),
            Self::Expression(value) => spec_expression_click_type(value),
        }
    }

    fn pointee_type(&self) -> Option<ProgramType> {
        match self {
            Self::Variable(ty) => ty
                .and_then(InterfaceType::pointee_type)
                .map(InterfaceType::to_kernel_type),
            Self::Expression(value) => bound_value_pointee_type(value),
        }
    }
}

/// The typing environment elaboration reads: the type each name bound
/// outside the term has in this context. Lowering records a name's type only
/// by the map its lowered value is in (`integer_values`, `algebraic_values`,
/// `values`), so these read it from there; elaboration asks only these, never
/// the maps themselves (`design/typed-surface.md`).
impl SpecElaborationContext {
    fn binding_click_type<Q: crate::surface::binders::BinderKey + ?Sized>(
        &self,
        name: &Q,
    ) -> Option<ClickType> {
        if self.integer_values.contains_key(name) {
            return Some(ClickType::Integer);
        }
        if let Some(value) = self.algebraic_values.get(name) {
            return Some(generics::click_type_from_algebraic_value_type(
                &value.algebraic_type.value_type(),
            ));
        }
        self.program_binding_click_type(name)
    }

    /// Whether a name is bound to an algebraic value.
    fn binding_is_algebraic<Q: crate::surface::binders::BinderKey + ?Sized>(
        &self,
        name: &Q,
    ) -> bool {
        self.algebraic_values.contains_key(name)
    }

    /// The element type of a name bound to an array reference.
    fn bound_array_element_type<Q: crate::surface::binders::BinderKey + ?Sized>(
        &self,
        name: &Q,
    ) -> Option<ProgramType> {
        self.array_refs
            .get(name)
            .map(|array_ref| array_ref.element_type)
    }

    /// The program type of a name bound to an enum or library value.
    fn bound_enum_value_type<Q: crate::surface::binders::BinderKey + ?Sized>(
        &self,
        name: &Q,
    ) -> Option<ProgramType> {
        match self.values.get(name)? {
            SpecBinding::Expression(SpecExpression::Value(value))
                if matches!(value.program_type(), ProgramType::Parameter(_)) =>
            {
                Some(value.program_type())
            }
            _ => None,
        }
    }

    /// The type of a name bound to an algebraic value.
    fn algebraic_binding_click_type<Q: crate::surface::binders::BinderKey + ?Sized>(
        &self,
        name: &Q,
    ) -> Option<ClickType> {
        self.algebraic_values.get(name).map(|value| {
            generics::click_type_from_algebraic_value_type(&value.algebraic_type.value_type())
        })
    }

    /// The pointee type of a name bound to a pointer value.
    fn bound_pointer_pointee_type<Q: crate::surface::binders::BinderKey + ?Sized>(
        &self,
        name: &Q,
    ) -> Option<ProgramType> {
        self.values.get(name)?.pointee_type()
    }

    /// The type of a name bound to a program value, as a program binding
    /// reads it: only `values`.
    fn program_binding_click_type<Q: crate::surface::binders::BinderKey + ?Sized>(
        &self,
        name: &Q,
    ) -> Option<ClickType> {
        self.values.get(name)?.click_type()
    }
}

fn resolve_resource_field_schema(
    definition: &ResourceDefinition,
    environment: &ClickFunctionEnvironment,
) -> Result<crate::kernel::ResourceFieldSchema, ClickError> {
    let fields = definition
        .fields()
        .iter()
        .map(|field| {
            let ty = match field.click_type() {
                ClickType::Proposition | ClickType::Function { .. } => {
                    return Err(ClickError::new(
                        "specification function fields are not supported",
                    ));
                }
                ClickType::Resource => {
                    return Err(ClickError::new(
                        "Resource values are supported as theorem parameters only",
                    ));
                }
                ClickType::Program(ty) => {
                    crate::kernel::ResourceFieldType::Program(ty.to_kernel_type())
                }
                ClickType::Algebraic(application) => crate::kernel::ResourceFieldType::Algebraic(
                    algebraic_kernel_type(environment, application).map_err(ClickError::new)?,
                ),
                ClickType::Parameter(name) => {
                    return Err(ClickError::new(format!(
                        "unresolved resource field type `{name}`"
                    )));
                }
                ClickType::Integer => crate::kernel::ResourceFieldType::Integer,
            };
            Ok((field.name().to_string(), ty))
        })
        .collect::<Result<Vec<_>, ClickError>>()?;
    crate::kernel::ResourceFieldSchema::new(fields).ok_or_else(|| {
        ClickError::new(format!(
            "invalid field schema for resource `{}`",
            definition.name()
        ))
    })
}

/// Field types are part of a resource's interface. Resolve them in the
/// defining scope, before any importer can add names to that scope.
pub(in crate::surface) fn resolve_resource_field_schemas(
    file: &mut ClickFile,
    algebraic_types: &[AlgebraicTypeDefinition],
) -> Result<(), ClickError> {
    let mut environment = None;
    for definition in &mut file.resource_definitions {
        if definition.supports_named_instances() && definition.field_schema.is_none() {
            let environment = environment.get_or_insert_with(|| {
                ClickFunctionEnvironment::with_algebraic_types(&[], algebraic_types)
            });
            definition.field_schema = Some(resolve_resource_field_schema(definition, environment)?);
        }
    }
    Ok(())
}

pub(in crate::surface) fn check_resource_field_schemas(
    file: &mut ClickFile,
) -> Result<(), ClickError> {
    let library = super::super::validation::file_library(file)?;
    if library
        .resource_definitions()
        .iter()
        .chain(&file.resource_definitions)
        .all(|definition| !definition.supports_named_instances())
    {
        return Ok(());
    }
    let algebraic_types = super::super::validation::combined_algebraic_type_definitions(file)?;
    annotate_resource_field_schemas(
        file,
        library.resource_definitions(),
        &algebraic_types,
        library.next_resource_field_variable(),
    )?;
    Ok(())
}

// Keep these variables separate from C/spec variables and composite witnesses.
pub(in crate::surface) const FIRST_RESOURCE_FIELD_VARIABLE: u64 = 9_000_000_000;

/// Annotate contracts from an already assembled set of declarations. Library
/// selections use this directly, before they are available to client files.
pub(in crate::surface) fn annotate_resource_field_schemas(
    file: &mut ClickFile,
    library_resources: &[ResourceDefinition],
    algebraic_types: &[AlgebraicTypeDefinition],
    mut next_field_variable: u64,
) -> Result<u64, ClickError> {
    if library_resources
        .iter()
        .chain(&file.resource_definitions)
        .all(|definition| !definition.supports_named_instances())
    {
        return Ok(next_field_variable);
    }
    // Library modules and raw parser callers arrive before expansion.
    // Expanded user modules already carry their own checked field types.
    resolve_resource_field_schemas(file, algebraic_types)?;
    let mut schemas = BTreeMap::new();
    for definition in library_resources
        .iter()
        .chain(&file.resource_definitions)
        .filter(|definition| definition.supports_named_instances())
    {
        let schema = definition.field_schema.clone().ok_or_else(|| {
            ClickError::new(format!(
                "library resource `{}` has no checked schema",
                definition.name()
            ))
        })?;
        schemas.insert(definition.name().to_string(), schema);
    }
    for definition in &mut file.resource_definitions {
        for parameter in &mut definition.resource_parameters {
            let ResourceClause::Named { binding, resource } = parameter else {
                unreachable!()
            };
            let ResourceClause::Declared { name, .. } = resource.as_ref() else {
                unreachable!()
            };
            binding.schema = Some(
                schemas
                    .get(name)
                    .ok_or_else(|| ClickError::new("resource parameter has no checked schema"))?
                    .clone(),
            );
        }
    }
    for contract in file
        .contract_definitions
        .iter_mut()
        .chain(file.override_contracts.values_mut())
    {
        for parameter in contract.proof_parameters.iter_mut().flatten() {
            let ResourceClause::Named { binding, resource } = parameter else {
                unreachable!()
            };
            let ResourceClause::Declared { name, .. } = resource.as_ref() else {
                unreachable!()
            };
            binding.schema = Some(
                schemas
                    .get(name)
                    .ok_or_else(|| {
                        ClickError::new("resource proof parameter has no checked schema")
                    })?
                    .clone(),
            );
        }
    }
    for function in file
        .function_blocks
        .iter_mut()
        .chain(file.cpp_virtual_interfaces.values_mut())
        .chain(file.binding_contracts.written.values_mut())
        .chain(
            file.contract_definitions
                .iter_mut()
                .chain(file.override_contracts.values_mut())
                .map(|contract| &mut contract.function_block),
        )
        .chain(
            file.tactic_definitions
                .iter_mut()
                .map(TacticDefinition::function_block_mut),
        )
    {
        let mut bindings = BTreeMap::new();
        let parameter_names = function
            .signature
            .parameters()
            .iter()
            .map(|parameter| parameter.name())
            .collect::<BTreeSet<_>>();
        for requirement in &mut function.requires {
            let Requirement::Resource(ResourceClause::Named { binding, resource }) = requirement
            else {
                continue;
            };
            if parameter_names.contains(binding.name.as_str()) {
                return Err(ClickError::new(format!(
                    "resource instance `{}` conflicts with a C parameter",
                    binding.name
                )));
            }
            let ResourceClause::Declared { name, .. } = resource.as_ref() else {
                return Err(ClickError::new(
                    "named ownership requires a declared resource",
                ));
            };
            if matches!(
                name.as_str(),
                "mutex_live"
                    | "mutex_guard"
                    | "mutex_use"
                    | "authority"
                    | "publisher"
                    | "subscriber"
            ) {
                bindings.insert(binding.identity, binding.clone());
                continue;
            }
            let schema = schemas
                .get(name)
                .ok_or_else(|| ClickError::new("named resource has no checked fields"))?;
            let fields = schema.symbolic_fields(|| {
                let variable = Variable(next_field_variable);
                next_field_variable += 1;
                Ok::<_, ClickError>(variable)
            })?;
            binding.schema = Some(schema.clone());
            binding.fields = Some(fields.into());
            bindings.insert(binding.identity, binding.clone());
        }
        for ensure in &mut function.ensures {
            if let Ensure::Resource(ResourceClause::Named { binding, resource }) =
                &mut ensure.ensure
            {
                if let Some(entry) = bindings.get(&binding.identity) {
                    *binding = entry.clone();
                } else {
                    let ResourceClause::Declared { name, .. } = resource.as_ref() else {
                        unreachable!()
                    };
                    if matches!(
                        name.as_str(),
                        "mutex_live"
                            | "mutex_guard"
                            | "mutex_use"
                            | "authority"
                            | "publisher"
                            | "subscriber"
                    ) {
                        // Primitive authority binders have no model-field
                        // schema, whether they are inputs or new outputs.
                        continue;
                    }
                    binding.schema = Some(
                        schemas
                            .get(name)
                            .ok_or_else(|| ClickError::new("returned resource has no schema"))?
                            .clone(),
                    );
                }
            }
        }
    }
    Ok(next_field_variable)
}

/// Registers one verified function's entry model fields, so a refusal can
/// spell them `old(c.rank)` instead of printing a kernel variable.
///
/// `check_resource_field_schemas` mints these variables once per sidecar, while
/// the registry they belong in is per verification — a field variable's meaning
/// is the verification's, because every other range restarts. So the selected
/// function registers its own binders here, beside the load-origin epoch that
/// starts for the same reason. One insert per field of each declared binder,
/// over the clause list the verification is about to walk anyway.
pub(in crate::surface) fn register_entry_model_fields(function: &FunctionBlock) {
    entry_model_field_origins(function);
}

/// The origins of one verified function's entry model fields, for the
/// claim's caller state to record (`ExecutionState::record_model_field_origins`),
/// so every state on its paths spells them `old(c.rank)`. Registers each
/// binder's instance spelling as it goes. One entry per field of each
/// declared binder.
pub(in crate::surface) fn entry_model_field_origins(
    function: &FunctionBlock,
) -> Vec<(
    crate::kernel::Variable,
    crate::kernel::model_fields::ModelFieldOrigin,
)> {
    let mut origins = Vec::new();
    let bindings = function
        .requires
        .iter()
        .filter_map(|requirement| match requirement {
            Requirement::Resource(ResourceClause::Named { binding, resource }) => {
                Some((binding, resource))
            }
            _ => None,
        })
        .chain(
            function
                .ensures
                .iter()
                .filter_map(|ensure| match &ensure.ensure {
                    Ensure::Resource(ResourceClause::Named { binding, resource }) => {
                        Some((binding, resource))
                    }
                    _ => None,
                }),
        );
    for (binding, resource) in bindings {
        // A named mutex authority has no instance and no fields.
        let Some(instance) = binding.identity.instance() else {
            continue;
        };
        let (Some(schema), Some(fields)) = (&binding.schema, &binding.fields) else {
            continue;
        };
        let spelling = if binding.unnamed {
            let ResourceClause::Declared {
                name, arguments, ..
            } = resource.as_ref()
            else {
                continue;
            };
            crate::surface::diagnostics::describe_contract_expression(&SyntaxTerm::Call {
                name: name.clone(),
                arguments: arguments.clone().into(),
            })
        } else {
            binding.name.clone()
        };
        let owner = std::sync::Arc::from(spelling.as_str());
        for (field_index, ((field, _), value)) in
            schema.fields().iter().zip(fields.iter()).enumerate()
        {
            let Some(variable) = crate::kernel::algebraic_value_variable(value) else {
                continue;
            };
            origins.push((
                variable,
                crate::kernel::model_fields::ModelFieldOrigin {
                    identity: instance,
                    field: std::sync::Arc::from(field.as_str()),
                    field_index,
                    minted_by: crate::kernel::model_fields::ModelMint::ContractEntry {
                        owner: std::sync::Arc::clone(&owner),
                    },
                    // The contract's entry, which `old(..)` names.
                    minted_at: None,
                    mint_id: None,
                    holder: None,
                },
            ));
        }
    }
    origins
}

fn contract_expression_is_sequence(expression: &SyntaxTerm) -> bool {
    match expression {
        SyntaxTerm::SequenceLiteral(_) | SyntaxTerm::SequenceConcat(_, _) => true,
        SyntaxTerm::Old(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } => contract_expression_is_sequence(inner),
        _ => false,
    }
}

fn match_binding_variables(
    scope: &SpecElaborationContext,
    bindings: &[SurfaceBinder],
    field_types: &[AlgebraicValueType],
) -> Vec<Option<Variable>> {
    bindings
        .iter()
        .zip(field_types)
        .map(
            |(binding, field_type)| match (field_type, scope.integer_values.get(binding)) {
                (AlgebraicValueType::Integer, Some(SpecIntegerExpression::Term(term))) => {
                    term.as_variable()
                }
                _ => None,
            },
        )
        .collect()
}

fn contract_expression_is_algebraic(
    expression: &SyntaxTerm,
    functions: &ClickFunctionEnvironment,
    typing: &TypingEnvironment<'_>,
    lexical_bindings: &mut Vec<(SurfaceBinder, bool)>,
) -> bool {
    if let Some(id) = expression.generated_binder() {
        return lexical_bindings
            .iter()
            .rev()
            .find_map(|(name, value)| (name == &SurfaceBinder::Generated(id)).then_some(*value))
            .unwrap_or_else(|| typing.binding_is_algebraic(&id));
    }

    match expression {
        SyntaxTerm::ResourceField(access) => {
            matches!(access.click_type, Some(ClickType::Algebraic(_)))
        }
        SyntaxTerm::MachineContext(InterfaceType::Parameter(_), _)
        | SyntaxTerm::Package { .. }
        | SyntaxTerm::TypeValue(_)
        | SyntaxTerm::TypeOf(_)
        | SyntaxTerm::AlgebraicConstructor { .. }
        | SyntaxTerm::AlgebraicVariable { .. } => true,
        SyntaxTerm::Binding(name)
        | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::BindingName::Named(name),
        )) => lexical_bindings
            .iter()
            .rev()
            .find_map(|(binding, algebraic)| (binding == name).then_some(*algebraic))
            .unwrap_or_else(|| typing.binding_is_algebraic(name)),
        SyntaxTerm::Old(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } => contract_expression_is_algebraic(inner, functions, typing, lexical_bindings),
        SyntaxTerm::If {
            then_branch,
            else_branch,
            ..
        } => {
            contract_expression_is_algebraic(then_branch, functions, typing, lexical_bindings)
                || contract_expression_is_algebraic(
                    else_branch,
                    functions,
                    typing,
                    lexical_bindings,
                )
        }
        SyntaxTerm::AlgebraicMatch { arms, .. } => arms.first().is_some_and(|arm| {
            contract_expression_is_algebraic(&arm.body, functions, typing, lexical_bindings)
        }),
        SyntaxTerm::Let {
            name, value, body, ..
        } => {
            let value_is_algebraic =
                contract_expression_is_algebraic(value, functions, typing, lexical_bindings);
            lexical_bindings.push((name.clone(), value_is_algebraic));
            let result =
                contract_expression_is_algebraic(body, functions, typing, lexical_bindings);
            lexical_bindings.pop();
            result
        }
        SyntaxTerm::Call { name, .. } if name == "to_nat" => true,
        SyntaxTerm::Call { name, .. } => functions
            .get(name)
            .is_some_and(|definition| matches!(definition.return_type(), ClickType::Algebraic(_))),
        _ => false,
    }
}
use crate::kernel::PredicateUnfolding;
use crate::kernel::{
    AlgebraicType, AlgebraicValueType, SpecAlgebraicExpression, SpecAlgebraicExpressionNode,
    SpecAlgebraicValue,
};

type FunctionContractSummary = (
    Vec<SpecProposition>,
    Vec<Option<usize>>,
    Vec<SpecProposition>,
    Vec<SpecProposition>,
    Vec<MemorySegment>,
    Vec<FunctionContractClaim>,
    bool,
    Vec<PredicateUnfolding>,
    Vec<crate::kernel::RankingComponent>,
);

/// Lower declarations for the integration test of kernel read summaries
/// (`docs/internals/fold-read-ranges.md`).
///
/// This registers program data only. The body is lowered by the same
/// annotation lowering an `unfold` of the function uses, with the parameters
/// left as the names the body refers to; the kernel validates it against its
/// own whitelist and declines anything outside it. A generic declaration, a
/// parameter that is not a C value, or a body this lowering refuses is simply
/// not recorded, and framing then has nothing to say about that function.
#[cfg(test)]
pub(in crate::surface) fn register_kernel_fold_read_definitions(
    spec_definitions: SpecDefinitions<'_>,
) {
    for definition in spec_definitions.functions.global_definitions() {
        if !definition.type_parameters().is_empty()
            || definition.return_type() != &ClickType::Integer
        {
            continue;
        }
        let Some(parameters) = definition
            .parameters()
            .iter()
            .map(|parameter| match parameter.click_type() {
                ClickType::Program(interface_type) => Some((
                    parameter.name().to_string(),
                    interface_type.to_kernel_type(),
                )),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()
        else {
            continue;
        };
        let entry_state = ExecutionState::new().with_population_creation_tracking();
        let mut lowerer = AnnotationLowerer::new(AnnotationInputs {
            local_types: Default::default(),
            spec_definitions,
            entry_state: &entry_state,
            result_type: ProgramType::Void,
            entry_values: Default::default(),
            aggregate_parameters: Default::default(),
            program_parameter_types: Default::default(),
            // The body names the parameters at the types the definition
            // declares.
            click_parameter_types: definition
                .parameters()
                .iter()
                .map(|parameter| (parameter.name().to_string(), parameter.click_type().clone()))
                .collect::<BTreeMap<_, _>>()
                .into(),
            quantifier_producer: crate::kernel::Producer::ResourceQuantifier,
        });
        let Some(body) = definition.body() else {
            continue;
        };
        let Ok(body) = lowerer.lower_written_integer_term(body, &SpecElaborationContext::default())
        else {
            continue;
        };
        crate::kernel::register_fold_read_definition(crate::kernel::FoldReadDefinition::new(
            definition.name(),
            parameters,
            body,
        ));
    }
}

/// A native range fold's lowered endpoints, each a nonnegative `int32`
/// literal read as a `uint64` when either endpoint is a `uint64`, and
/// whether both then are: the fold ranges over `uint64` values. An argument
/// bound to a `uint64` parameter arrives as a cast to that type.
pub(super) fn range_fold_native_endpoints(
    start: SpecExpression,
    end: SpecExpression,
) -> (SpecExpression, SpecExpression, bool) {
    fn endpoint_format(expression: &SpecExpression) -> Option<crate::kernel::MachineIntegerType> {
        match expression {
            SpecExpression::Add(left, right)
            | SpecExpression::Subtract(left, right)
            | SpecExpression::Multiply(left, right) => {
                crate::kernel::machine_integer::conversion::usual_arithmetic_format(
                    endpoint_format(left)?,
                    endpoint_format(right)?,
                )
            }
            _ => crate::kernel::MachineIntegerType::from_program_type(
                spec_expression_click_type(expression)?
                    .interface_type()?
                    .to_kernel_type(),
            ),
        }
    }
    let is_uint64 = |expression: &SpecExpression| {
        endpoint_format(expression) == Some(crate::kernel::MachineIntegerType::UInt64)
    };
    let as_uint64 = |expression: SpecExpression| match &expression {
        SpecExpression::Value(value)
            if let Some(bits) = value
                .int32_word()
                .and_then(|word| word.written_input_view().written_word32())
                && bits <= i32::MAX as u32 =>
        {
            SpecExpression::uint64_literal(u64::from(bits))
        }
        _ => expression,
    };
    if is_uint64(&start) || is_uint64(&end) {
        let (start, end) = (as_uint64(start), as_uint64(end));
        let unsigned64 = is_uint64(&start) && is_uint64(&end);
        (start, end, unsigned64)
    } else {
        (start, end, false)
    }
}

/// A `uint64` range fold's lowered endpoints, each a nonnegative `int32`
/// literal read as a `uint64`.
pub(super) fn range_fold_uint64_endpoints(
    start: SpecExpression,
    end: SpecExpression,
) -> (SpecExpression, SpecExpression, bool) {
    let as_uint64 = |expression: SpecExpression| match &expression {
        SpecExpression::Value(value)
            if let Some(bits) = value
                .int32_word()
                .and_then(|word| word.written_input_view().written_word32())
                && bits <= i32::MAX as u32 =>
        {
            SpecExpression::uint64_literal(u64::from(bits))
        }
        _ => expression,
    };
    (as_uint64(start), as_uint64(end), true)
}

/// Whether `count(R(arguments))` names a population lowering counts:
/// `R(anchor)`, `R(anchor, _, ...)`, or an exact member.
pub(super) fn resource_count_pattern_is_valid(arguments: &[SyntaxTerm]) -> bool {
    let wildcard = |argument: &SyntaxTerm| matches!(argument, SyntaxTerm::ResourceWildcard);
    let Some((anchor, rest)) = arguments.split_first() else {
        return false;
    };
    !wildcard(anchor) && (rest.iter().all(wildcard) || !rest.iter().any(wildcard))
}

/// The declared types of a resource definition's C-valued parameters: what
/// its condition and facts read each parameter name as, before anything
/// binds it.
fn resource_parameter_types(definition: &ResourceDefinition) -> BTreeMap<String, ProgramType> {
    definition
        .parameters()
        .iter()
        .filter_map(|parameter| match parameter.click_type() {
            ClickType::Program(interface_type) => Some((
                parameter.name().to_string(),
                interface_type.to_kernel_type(),
            )),
            _ => None,
        })
        .collect()
}

/// The C names a composite resource's body clauses are written over, at
/// their declared types: the resource's C parameters, its scalar fields as
/// a child argument spells them (`resource_body_children`), and the body's
/// witnesses (`let base: int32* where ...`), each in scope for the facts.
fn resource_body_name_types(
    definition: &ResourceDefinition,
    body: &CompositeResourceBody,
) -> BTreeMap<String, ProgramType> {
    let mut types = resource_parameter_types(definition);
    for field in definition.fields() {
        if let ClickType::Program(interface_type) = field.click_type() {
            types.insert(field.name().to_string(), interface_type.to_kernel_type());
        }
    }
    for witness in body.witnesses() {
        types.insert(
            witness.name().to_string(),
            witness.interface_type().to_kernel_type(),
        );
    }
    types
}

fn resource_lowerer<'a>(
    spec_definitions: SpecDefinitions<'a>,
    entry_state: &'a ExecutionState,
    program_parameter_types: BTreeMap<String, ProgramType>,
) -> AnnotationLowerer<'a> {
    AnnotationLowerer::new(AnnotationInputs {
        local_types: Default::default(),
        spec_definitions,
        entry_state,
        result_type: ProgramType::Void,
        entry_values: Default::default(),
        aggregate_parameters: Default::default(),
        program_parameter_types: program_parameter_types.into(),
        click_parameter_types: Default::default(),
        quantifier_producer: crate::kernel::Producer::ResourceQuantifier,
    })
}

pub(in crate::surface) fn lower_composite_resource_condition(
    definition: &ResourceDefinition,
    spec_definitions: SpecDefinitions<'_>,
) -> Result<Option<SpecProposition>, ClickError> {
    let Some(condition) = definition
        .composite_body()
        .expect("only composite definitions have conditions")
        .condition()
    else {
        return Ok(None);
    };
    let entry_state = ExecutionState::new().with_population_creation_tracking();
    let mut lowerer = resource_lowerer(
        spec_definitions,
        &entry_state,
        resource_parameter_types(definition),
    );
    lowerer.unfolding_predicates = Some(UnfoldingPredicates::default());
    lowerer
        .click_proposition_to_spec_proposition(condition, &SpecElaborationContext::default())
        .map(Some)
        .map_err(ClickError::new)
}

pub(in crate::surface) struct LoweredResourceBody {
    pub facts: Vec<SpecProposition>,
    pub fact_source_indices: Vec<usize>,
    pub children: Vec<crate::kernel::ResourceChildSpec>,
}

pub(in crate::surface) fn lower_composite_resource_body(
    definition: &ResourceDefinition,
    spec_definitions: SpecDefinitions<'_>,
) -> Result<LoweredResourceBody, ClickError> {
    lower_composite_resource_body_with_bindings(definition, spec_definitions, &[], &BTreeMap::new())
}

/// A resource fact the specification lowering refuses is a type error in the
/// written fact, as a refused child argument is.
fn resource_fact_type_error(message: String) -> ClickError {
    ClickError::new(message).with_kind(crate::surface::ClickErrorKind::Type)
}

pub(in crate::surface) fn lower_composite_resource_body_with_bindings(
    definition: &ResourceDefinition,
    spec_definitions: SpecDefinitions<'_>,
    bindings: &[(String, ClickType)],
    integer_binding_variables: &BTreeMap<String, crate::kernel::Variable>,
) -> Result<LoweredResourceBody, ClickError> {
    let body = definition
        .composite_body()
        .expect("only composite definitions have logical facts");
    let entry_state = ExecutionState::new().with_population_creation_tracking();
    let mut lowerer = resource_lowerer(
        spec_definitions,
        &entry_state,
        resource_body_name_types(definition, body),
    );
    let mut facts = Vec::new();
    let mut fact_source_indices = Vec::new();
    let mut environment = SpecElaborationContext::default();
    for (name, variable) in integer_binding_variables {
        environment.integer_values.insert(
            name.clone(),
            crate::kernel::SpecIntegerExpression::Term(
                crate::kernel::IntegerTerm::var(*variable).into(),
            ),
        );
    }
    for (name, ty) in bindings {
        if let ClickType::Algebraic(application) = ty {
            lowerer.algebraic_variables.insert(
                name.clone(),
                SpecAlgebraicExpression {
                    algebraic_type: algebraic_kernel_type(spec_definitions.functions, application)
                        .map_err(ClickError::new)?,
                    node: SpecAlgebraicExpressionNode::Binding(name.clone().into()),
                },
            );
        }
    }
    for (source_index, fact) in body.facts().iter().enumerate() {
        lowerer.unfolding_predicates = Some(UnfoldingPredicates::default());
        let unfolded = lowerer.click_proposition_to_spec_proposition(fact, &environment);
        let unfolded_any = lowerer
            .unfolding_predicates
            .take()
            .is_some_and(|unfolding| unfolding.unfolded);
        let unfolded = unfolded.map_err(resource_fact_type_error)?;
        // Preserve the named fact as the resource's stable logical identity,
        // and retain its fully unfolded kernel definition as the primitive
        // reasoning authority. Checked proof execution and final contract
        // certification can then agree on the former without asking the
        // kernel to trust an ambient opaque predicate.
        if unfolded_any {
            facts.push(
                lowerer
                    .click_proposition_to_spec_proposition(fact, &environment)
                    .map_err(resource_fact_type_error)?,
            );
            fact_source_indices.push(source_index);
        }
        facts.push(unfolded);
        fact_source_indices.push(source_index);
    }
    let children = body
        .children
        .iter()
        .map(|child| {
            Ok(crate::kernel::ResourceChildSpec {
                name: child.name.clone(),
                resource: child.resource.clone(),
                binding: child.identity,
                field_bindings: child.field_bindings.clone(),
                arguments: child
                    .arguments
                    .iter()
                    .map(|argument| {
                        // Keep ordinary C argument evaluation on its existing checked path.
                        match resource_argument_to_program_expression(argument) {
                            Ok(expression) => Ok(SpecExpression::ProgramExpression(expression)),
                            Err(_) => lowerer
                                .lower_written_native_term(argument, &environment)
                                .map_err(|message| {
                                    ClickError::new(message)
                                        .with_kind(crate::surface::ClickErrorKind::Type)
                                }),
                        }
                    })
                    .collect::<Result<_, _>>()?,
            })
        })
        .collect::<Result<_, ClickError>>()?;
    Ok(LoweredResourceBody {
        facts,
        fact_source_indices,
        children,
    })
}

pub(in crate::surface) fn annotated_function(
    function_block: &FunctionBlock,
    parsed_function: &crate::languages::interface::ImportedFunction,
    entry_state: &ExecutionState,
    arguments: &[ProgramExpression],
    spec_definitions: SpecDefinitions<'_>,
    resource_environment: &ResourceEnvironment,
) -> Result<ProgramFunction, ClickError> {
    annotated_function_with_assumptions(
        function_block,
        parsed_function,
        entry_state,
        arguments,
        spec_definitions,
        resource_environment,
        None,
    )
}

/// What a re-annotation needs to re-establish a resource-derived loop frame.
///
/// The frame comes from the contract's one checked entry transition, so it
/// must be evaluated at the function's checked entry state and under its
/// entry facts. A proof that unfolds a consumed instance before it executes
/// leaves the frontier's own start state without that instance, and the
/// frontier is then not a legal place to re-evaluate the transition.
#[derive(Clone, Copy)]
pub(in crate::surface) struct ResourceFrameEntry<'a> {
    pub(in crate::surface) assumptions: &'a crate::kernel::PureFactContext,
    /// The checked function-entry state, when the proof recorded one. It is
    /// already argument-bound, so the annotation uses it as it stands.
    pub(in crate::surface) checked_entry_state: Option<&'a ExecutionState>,
}

pub(in crate::surface) fn annotated_function_with_assumptions(
    function_block: &FunctionBlock,
    parsed_function: &crate::languages::interface::ImportedFunction,
    entry_state: &ExecutionState,
    arguments: &[ProgramExpression],
    spec_definitions: SpecDefinitions<'_>,
    resource_environment: &ResourceEnvironment,
    frame_entry: Option<ResourceFrameEntry<'_>>,
) -> Result<ProgramFunction, ClickError> {
    annotate_function(
        function_block,
        parsed_function,
        entry_state,
        arguments,
        spec_definitions,
        resource_environment,
        frame_entry,
        false,
        None,
    )
    .map(|(function, _)| function)
}

/// A function annotated for a `loop` tactic at one of its loops, with what
/// annotating it again for the next loop needs to lower that loop alone
/// ([`annotated_loop_function_extending`]).
#[derive(Clone)]
pub(in crate::surface) struct LoopAnnotation {
    function: ProgramFunction,
    /// The loop this annotation was made for.
    loop_index: usize,
    /// The quantifier counter once that loop was lowered, and whether the
    /// walk's scoped bindings were empty then.
    quantifiers_after: u64,
    bindings_empty_after: bool,
    shape: std::sync::Arc<LoopAnnotationShape>,
    /// The annotated loop as `kernel_loop_by_index` finds it in `function`,
    /// when lowering it alone already holds it.
    current_loop: Option<ProgramStatement>,
    /// Where each loop of `function`'s body sits, once a later annotation
    /// asked ([`KernelLoopPaths`]).
    kernel_loop_paths: std::sync::OnceLock<std::sync::Arc<KernelLoopPaths>>,
}

/// One step of the path from a kernel body's root to a loop: the statement
/// of a sequence at an index, or an arm of an `if`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum KernelLoopStep {
    Statement(usize),
    Then,
    Else,
}

/// For each loop index `kernel_loop_by_index` numbers in a body, the path to
/// that loop when [`kernel_loop_replaced`] can put a lowered loop in its place
/// (it is reached through sequences and `if` arms alone), from one walk of
/// the body. Putting a loop in place then follows the path: its length is
/// the nesting depth, and each sequence on it replaces one statement in
/// logarithmic time, so the statements before the loop are not walked or
/// rebuilt.
///
/// The paths stay those of a body in which a loop at one of them was
/// replaced by a statement with the same number of loops: every other
/// statement keeps its place and every loop its number.
struct KernelLoopPaths {
    paths: Vec<Option<Vec<KernelLoopStep>>>,
}

impl KernelLoopPaths {
    fn of(body: &ProgramStatement) -> Self {
        fn walk(
            statement: &ProgramStatement,
            path: &mut Vec<KernelLoopStep>,
            paths: &mut Vec<Option<Vec<KernelLoopStep>>>,
        ) {
            match statement {
                ProgramStatement::Loop { .. } => {
                    paths.push(Some(path.clone()));
                    // Only the outer loop can be lowered alone.
                    paths.extend(std::iter::repeat_n(None, nested_loop_count(statement)));
                }
                ProgramStatement::Seq(statements) => {
                    for (index, statement) in statements.iter().enumerate() {
                        path.push(KernelLoopStep::Statement(index));
                        walk(statement, path, paths);
                        path.pop();
                    }
                }
                ProgramStatement::If {
                    then_branch,
                    else_branch,
                    ..
                } => {
                    path.push(KernelLoopStep::Then);
                    walk(then_branch, path, paths);
                    path.pop();
                    path.push(KernelLoopStep::Else);
                    walk(else_branch, path, paths);
                    path.pop();
                }
                // A loop under any other statement is not one a walk lowers
                // alone.
                statement => {
                    paths.extend(std::iter::repeat_n(None, count_kernel_loops(statement)));
                }
            }
        }
        let mut paths = Vec::new();
        walk(body, &mut Vec::new(), &mut paths);
        Self { paths }
    }

    /// Return the rebuilt body and the original loop found along the path.
    fn replaced<'a>(
        &self,
        body: &'a ProgramStatement,
        target: usize,
        replacement: &ProgramStatement,
    ) -> Option<(ProgramStatement, &'a ProgramStatement)> {
        fn at<'a>(
            statement: &'a ProgramStatement,
            path: &[KernelLoopStep],
            replacement: &ProgramStatement,
        ) -> Option<(ProgramStatement, &'a ProgramStatement)> {
            #[cfg(test)]
            KERNEL_LOOP_REPLACEMENT_STEPS.with(|count| count.set(count.get() + 1));
            let Some((step, path)) = path.split_first() else {
                return matches!(statement, ProgramStatement::Loop { .. })
                    .then(|| (replacement.clone(), statement));
            };
            match (step, statement) {
                (KernelLoopStep::Statement(index), ProgramStatement::Seq(statements)) => {
                    let (child, original) = at(statements.get(*index)?, path, replacement)?;
                    let items = statements.with_statement(*index, std::sync::Arc::new(child));
                    Some((ProgramStatement::Seq(items), original))
                }
                (
                    KernelLoopStep::Then | KernelLoopStep::Else,
                    ProgramStatement::If {
                        condition,
                        then_branch,
                        else_branch,
                    },
                ) => {
                    let (then_branch, else_branch, original) = if *step == KernelLoopStep::Then {
                        let (child, original) = at(then_branch, path, replacement)?;
                        (Box::new(child), else_branch.clone(), original)
                    } else {
                        let (child, original) = at(else_branch, path, replacement)?;
                        (then_branch.clone(), Box::new(child), original)
                    };
                    Some((
                        ProgramStatement::If {
                            condition: condition.clone(),
                            then_branch,
                            else_branch,
                        },
                        original,
                    ))
                }
                _ => None,
            }
        }
        at(body, self.paths.get(target)?.as_ref()?, replacement)
    }
}

#[cfg(test)]
thread_local! {
    static KERNEL_LOOP_REPLACEMENT_STEPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The statements putting lowered loops in place (`KernelLoopPaths::replaced`)
/// visited on this thread so far.
#[cfg(test)]
pub(in crate::surface) fn kernel_loop_replacement_steps() -> usize {
    KERNEL_LOOP_REPLACEMENT_STEPS.with(std::cell::Cell::get)
}

/// The parts of a whole-function annotation that do not depend on its loop
/// clauses: what the walk saw at each loop, and the contract's lowered
/// write footprint a loop without a resource clause inherits.
struct LoopAnnotationShape {
    // The parameter image and source types belong to the function's checked
    // entry. A later annotation reads them through the same maps.
    entry_values: Arc<ProgramValueBindings>,
    aggregate_parameters: Arc<BTreeSet<String>>,
    program_parameter_types: Arc<BTreeMap<String, ProgramType>>,
    /// The declared types of a theorem's native parameters, by name.
    click_parameter_types: Arc<BTreeMap<String, ClickType>>,
    records: Vec<LoopLoweringRecord>,
    contract_mutable: Vec<MemorySegment>,
    resource_derived_mutable_frame: bool,
    /// Whether one loop can be lowered alone at all: the walk lowered the
    /// function's own body, numbering every loop the kernel body holds, and
    /// no loop declares resources (which are lowered for every loop before
    /// the body) or wraps the whole body as a natural control loop.
    loops_lower_alone: bool,
    /// What [`c_loop_by_index`] finds at each loop index of the function's
    /// body, from one walk, so lowering one loop alone does not walk the
    /// statements before it.
    c_loops: std::sync::OnceLock<Vec<Option<syntax::CStatement>>>,
}

impl LoopAnnotationShape {
    /// [`c_loop_by_index`] of `body` at `target`. `body` is the body of the
    /// function this shape was recorded from: every call passes it.
    fn c_loop(&self, body: &syntax::CStatement, target: usize) -> Option<&syntax::CStatement> {
        self.c_loops
            .get_or_init(|| c_loops_by_index(body))
            .get(target)?
            .as_ref()
    }
}

impl LoopAnnotation {
    pub(in crate::surface) fn function(&self) -> &ProgramFunction {
        &self.function
    }

    /// What `kernel_loop_by_index` finds at this annotation's loop in
    /// `function`, if it is already known.
    pub(in crate::surface) fn current_loop(&self) -> Option<&ProgramStatement> {
        self.current_loop.as_ref()
    }
}

/// The function annotated for the `loop` tactic at `loop_index`: what
/// [`annotated_function_with_assumptions`] lowers, with the walk's records.
#[allow(clippy::too_many_arguments)]
pub(in crate::surface) fn annotated_loop_function(
    function_block: &FunctionBlock,
    parsed_function: &crate::languages::interface::ImportedFunction,
    entry_state: &ExecutionState,
    arguments: &[ProgramExpression],
    spec_definitions: SpecDefinitions<'_>,
    resource_environment: &ResourceEnvironment,
    frame_entry: Option<ResourceFrameEntry<'_>>,
    loop_index: usize,
    source_layout: &SourceExecutionLayout,
) -> Result<LoopAnnotation, ClickError> {
    count_annotation_walks(1);
    let (function, shape) = annotate_function(
        function_block,
        parsed_function,
        entry_state,
        arguments,
        spec_definitions,
        resource_environment,
        frame_entry,
        true,
        Some(source_layout),
    )?;
    let shape = shape.expect("a recording annotation returns its shape");
    let record = shape.records.get(loop_index).copied();
    Ok(LoopAnnotation {
        function,
        loop_index,
        quantifiers_after: record.map_or(0, |record| record.quantifiers_after),
        bindings_empty_after: record.is_some_and(|record| record.bindings_empty_after),
        shape: std::sync::Arc::new(shape),
        current_loop: None,
        kernel_loop_paths: std::sync::OnceLock::new(),
    })
}

/// The function annotated for the `loop` tactic at `loop_index`, made from
/// `previous`, the annotation for the loop just before it, by lowering only
/// this loop and putting it in place of that annotation's copy of it.
///
/// The caller guarantees that `function_block` differs from the block
/// `previous` was annotated from only in this loop's clause, and that every
/// other input is the one `previous` was made from. Then a whole-function
/// walk would lower every other loop as `previous` holds it: the loops
/// before this one see the same clauses and walk state, and the loops after
/// it have no clause in either, so they consume no walk state. This loop's
/// walk state is the one `previous` recorded once its own loop was lowered,
/// since only statements without loops lie between them; its statement
/// counter is positional. The result is therefore the whole-function
/// annotation. `None` when that argument does not apply: another loop in
/// between, a loop with nested loops or declared resources, a `for` loop,
/// a natural control loop, or clauses carrying proof scopes.
#[allow(clippy::too_many_arguments)]
pub(in crate::surface) fn annotated_loop_function_extending(
    previous: &LoopAnnotation,
    function_block: &FunctionBlock,
    parsed_function: &crate::languages::interface::ImportedFunction,
    entry_state: &ExecutionState,
    arguments: &[ProgramExpression],
    spec_definitions: SpecDefinitions<'_>,
    frame_entry: Option<ResourceFrameEntry<'_>>,
    loop_index: usize,
    source_layout: &SourceExecutionLayout,
) -> Result<Option<LoopAnnotation>, ClickError> {
    let shape = &previous.shape;
    let (Some(earlier), Some(record)) = (
        shape.records.get(previous.loop_index),
        shape.records.get(loop_index),
    ) else {
        return Ok(None);
    };
    if !shape.loops_lower_alone
        || loop_index != previous.loop_index + 1
        || !earlier.lowered_alone
        || !record.lowered_alone
        || !previous.bindings_empty_after
        || function_block
            .structural_clauses()
            .any_scoped_or_resourced()
    {
        return Ok(None);
    }
    let parsed_function =
        &*crate::surface::verification::witnessed_function(parsed_function, function_block);
    let Some(loop_statement) = shape.c_loop(parsed_function.body(), loop_index) else {
        return Ok(None);
    };
    let implicit_contract_mutable_segments = if shape.resource_derived_mutable_frame {
        &[]
    } else {
        shape.contract_mutable.as_slice()
    };
    let mut lowerer = AnnotationLowerer {
        structural_clauses: function_block.structural_clauses(),
        implicit_contract_mutable_segments,
        inherits_resource_derived_frame: shape.resource_derived_mutable_frame,
        global_declarations: Some(parsed_function.global_declarations()),
        loop_index,
        statement_index: record.statement_index,
        next_quantifier_variable: previous.quantifiers_after,
        ..AnnotationLowerer::new(AnnotationInputs {
            local_types: parsed_function.shared_local_types(),
            spec_definitions,
            entry_state: frame_entry
                .and_then(|frame_entry| frame_entry.checked_entry_state)
                .unwrap_or(entry_state),
            result_type: parsed_function.return_type().kernel_result_type(),
            entry_values: shape.entry_values.clone(),
            aggregate_parameters: shape.aggregate_parameters.clone(),
            program_parameter_types: shape.program_parameter_types.clone(),
            click_parameter_types: shape.click_parameter_types.clone(),
            quantifier_producer: crate::kernel::Producer::FunctionQuantifier,
        })
    };
    lowerer.elaborated_loop_invariants = elaborate_loop_invariants(
        lowerer.structural_clauses,
        parsed_function,
        spec_definitions,
        Some(source_layout),
        Some(loop_index),
    )?;
    let lowered = lowerer.lower_statement(loop_statement, parsed_function.control_targets())?;
    let quantifiers_after = lowerer.next_quantifier_variable;
    let bindings_empty_after =
        lowerer.quantified_values.is_empty() && lowerer.algebraic_variables.is_empty();
    let lowered = if previous.function.resource_derived_mutable_frame()
        && !function_block.is_external()
        && let Some(frame_entry) = frame_entry
    {
        // The frames are read off the function's entry clauses alone, so the
        // loop is given the ranges every other loop of `previous` holds.
        let checked_entry = match frame_entry.checked_entry_state {
            Some(state) => state.clone(),
            None => crate::kernel::program_function_entry_state_or_refusal(
                entry_state,
                &previous.function,
                arguments,
            )
            .map_err(|refusal| {
                resource_derived_loop_entry_error(refusal, parsed_function.name())
            })?,
        };
        let mut budget = crate::kernel::ExecutionBudget::for_new_execution();
        match crate::kernel::establish_resource_derived_loop_frames(
            previous.function.clone().with_body(lowered),
            &checked_entry,
            &frame_entry.assumptions.clone().assume_entry_clause_spans(),
            &mut budget,
        ) {
            Ok(Ok(function)) => function.body().clone(),
            Ok(Err(refusal)) => {
                return Err(resource_derived_loop_frame_error(
                    refusal,
                    parsed_function.name(),
                ));
            }
            Err(limit) => {
                return Err(ClickError::new(format!(
                    "resource-derived loop-frame establishment for `{}` stopped at {}",
                    limit.describe(),
                    parsed_function.name()
                )));
            }
        }
    } else {
        lowered
    };
    let paths = previous
        .kernel_loop_paths
        .get_or_init(|| std::sync::Arc::new(KernelLoopPaths::of(previous.function.body())));
    let Some((body, original)) = paths.replaced(previous.function.body(), loop_index, &lowered)
    else {
        return Ok(None);
    };
    #[cfg(debug_assertions)]
    if loop_annotation_check_enabled() {
        crate::instrumentation::uncharged_debug_check(|| {
            assert!(
                kernel_loop_replaced(previous.function.body(), loop_index, &mut 0, &lowered)
                    .as_ref()
                    == Some(&body),
                "loop({loop_index}) was put in place where the walk would not put it"
            );
        });
    }
    // The paths still hold for `body` when the lowered loop holds as many
    // loops as the one it replaced.
    let kernel_loop_paths = std::sync::OnceLock::new();
    if count_kernel_loops(original) == count_kernel_loops(&lowered) {
        let _ = kernel_loop_paths.set(paths.clone());
    }
    // `body` numbers every loop before `lowered` as `previous.function`
    // does, so a walk of `body` reaches `lowered` with `loop_index` loops
    // counted and finds this loop inside it.
    let mut next_loop_index = loop_index;
    let current_loop = kernel_loop_by_index(&lowered, loop_index, &mut next_loop_index).cloned();
    Ok(Some(LoopAnnotation {
        function: previous.function.clone().with_body(body),
        loop_index,
        quantifiers_after,
        bindings_empty_after,
        shape: previous.shape.clone(),
        current_loop,
        kernel_loop_paths,
    }))
}

/// The C loop node a whole-function walk gives loop index `target`, found
/// in that walk's order: `while`, `do` and `for` loops number themselves
/// before their bodies, and only sequences, loops and `if` arms are
/// descended, as `AnnotationLowerer::lower_statement` descends them.
/// [`c_loops_by_index`] answers every index from one walk; this is its
/// reference.
#[cfg(test)]
fn c_loop_by_index(statement: &syntax::CStatement, target: usize) -> Option<&syntax::CStatement> {
    fn find<'s>(
        statement: &'s syntax::CStatement,
        target: usize,
        next: &mut usize,
    ) -> Option<&'s syntax::CStatement> {
        match statement {
            syntax::CStatement::Seq(first, second) => {
                find(first, target, next).or_else(|| find(second, target, next))
            }
            syntax::CStatement::While { test, body, .. }
            | syntax::CStatement::DoWhile { test, body, .. }
            | syntax::CStatement::For { test, body, .. } => {
                let index = *next;
                *next += 1;
                if index == target {
                    Some(statement)
                } else {
                    find(body, target, next)
                        .or_else(|| test.as_ref().and_then(|test| find(test, target, next)))
                }
            }
            syntax::CStatement::If {
                then_branch,
                else_branch,
                ..
            } => find(then_branch, target, next).or_else(|| find(else_branch, target, next)),
            _ => None,
        }
    }
    let mut next = 0;
    let found = find(statement, target, &mut next)?;
    matches!(
        found,
        syntax::CStatement::While { .. } | syntax::CStatement::DoWhile { .. }
    )
    .then_some(found)
}

/// The kernel loop numbered `target` in `statement`, numbering each
/// `while` before its body, from `*next_loop_index`.
pub(in crate::surface) fn kernel_loop_by_index<'a>(
    statement: &'a ProgramStatement,
    target: usize,
    next_loop_index: &mut usize,
) -> Option<&'a ProgramStatement> {
    #[cfg(test)]
    LOOP_LOOKUP_NODES.with(|count| count.set(count.get() + 1));
    if matches!(statement, ProgramStatement::Loop { .. }) {
        let index = *next_loop_index;
        *next_loop_index += 1;
        if index == target {
            return Some(statement);
        }
    }
    crate::kernel::try_for_each_statement_child(
        statement,
        crate::kernel::StatementOrder::Source,
        |child| match kernel_loop_by_index(child, target, next_loop_index) {
            Some(found) => Err(found),
            None => Ok(()),
        },
    )
    .err()
}

#[cfg(test)]
thread_local! {
    static LOOP_LOOKUP_NODES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The statements loop lookups (`kernel_loop_by_index`, and the C loop
/// index) visited on this thread so far.
#[cfg(test)]
pub(in crate::surface) fn loop_lookup_nodes() -> usize {
    LOOP_LOOKUP_NODES.with(std::cell::Cell::get)
}

/// Every loop index's [`c_loop_by_index`] answer for `statement`, from
/// one walk in the same order.
fn c_loops_by_index(statement: &syntax::CStatement) -> Vec<Option<syntax::CStatement>> {
    fn walk(statement: &syntax::CStatement, found: &mut Vec<Option<syntax::CStatement>>) {
        #[cfg(test)]
        LOOP_LOOKUP_NODES.with(|count| count.set(count.get() + 1));
        match statement {
            syntax::CStatement::Seq(first, second) => {
                walk(first, found);
                walk(second, found);
            }
            syntax::CStatement::While { test, body, .. }
            | syntax::CStatement::DoWhile { test, body, .. } => {
                found.push(Some(statement.clone()));
                walk(body, found);
                if let Some(test) = test {
                    walk(test, found);
                }
            }
            syntax::CStatement::For { test, body, .. } => {
                found.push(None);
                walk(body, found);
                if let Some(test) = test {
                    walk(test, found);
                }
            }
            syntax::CStatement::If {
                then_branch,
                else_branch,
                ..
            } => {
                walk(then_branch, found);
                walk(else_branch, found);
            }
            _ => {}
        }
    }
    let mut found = Vec::new();
    walk(statement, &mut found);
    found
}

/// `statement` with the loop `kernel_loop_by_index` finds at `target`
/// replaced by `replacement`: the statements on the way to it are rebuilt,
/// every other part is shared. It walks every statement before the loop;
/// [`KernelLoopPaths::replaced`] answers the same without, and this is its
/// reference.
#[cfg(any(test, debug_assertions))]
fn kernel_loop_replaced(
    statement: &ProgramStatement,
    target: usize,
    next: &mut usize,
    replacement: &ProgramStatement,
) -> Option<ProgramStatement> {
    match statement {
        ProgramStatement::Loop { .. } => {
            let index = *next;
            *next += 1;
            if index == target {
                return Some(replacement.clone());
            }
            // A loop inside another is not one a walk lowers alone.
            *next += nested_loop_count(statement);
            None
        }
        ProgramStatement::Seq(statements) => {
            for (index, statement) in statements.iter().enumerate() {
                if let Some(replaced) = kernel_loop_replaced(statement, target, next, replacement) {
                    return Some(ProgramStatement::Seq(
                        statements.with_statement(index, std::sync::Arc::new(replaced)),
                    ));
                }
            }
            None
        }
        ProgramStatement::If {
            condition,
            then_branch,
            else_branch,
        } => {
            if let Some(then_branch) = kernel_loop_replaced(then_branch, target, next, replacement)
            {
                return Some(ProgramStatement::If {
                    condition: condition.clone(),
                    then_branch: Box::new(then_branch),
                    else_branch: else_branch.clone(),
                });
            }
            let else_branch = kernel_loop_replaced(else_branch, target, next, replacement)?;
            Some(ProgramStatement::If {
                condition: condition.clone(),
                then_branch: then_branch.clone(),
                else_branch: Box::new(else_branch),
            })
        }
        // A loop under any other statement is not one a walk lowers alone.
        statement => {
            *next += count_kernel_loops(statement);
            None
        }
    }
}

/// The loops `kernel_loop_by_index` numbers in `statement`.
fn count_kernel_loops(statement: &ProgramStatement) -> usize {
    usize::from(matches!(statement, ProgramStatement::Loop { .. })) + nested_loop_count(statement)
}

fn nested_loop_count(statement: &ProgramStatement) -> usize {
    let mut count = 0;
    crate::kernel::for_each_numbered_child(statement, |child| count += count_kernel_loops(child));
    count
}

#[allow(clippy::too_many_arguments)]
fn annotate_function(
    function_block: &FunctionBlock,
    parsed_function: &crate::languages::interface::ImportedFunction,
    entry_state: &ExecutionState,
    arguments: &[ProgramExpression],
    spec_definitions: SpecDefinitions<'_>,
    resource_environment: &ResourceEnvironment,
    frame_entry: Option<ResourceFrameEntry<'_>>,
    record_loops: bool,
    source_layout: Option<&SourceExecutionLayout>,
) -> Result<(ProgramFunction, Option<LoopAnnotationShape>), ClickError> {
    // A frontier loop clause carries the proof scope it was written under;
    // lowering reads every clause through that scope.
    let resolved_block = resolved_function_block(function_block)?;
    let function_block: &FunctionBlock = &resolved_block;
    let parsed_function =
        &*crate::surface::verification::witnessed_function(parsed_function, function_block);
    let local_kernel_function;
    let parsed_kernel_function = if let Some(layout) = source_layout {
        layout.kernel_source_function(parsed_function)
    } else {
        local_kernel_function = parsed_function.to_kernel_function();
        &local_kernel_function
    };
    let (resource_requires, resource_ensures) = function_resource_summary(
        function_block,
        parsed_function,
        spec_definitions,
        resource_environment,
    )?;
    let resource_constructors = function_resource_constructors(function_block)?;
    let (
        contract_requires,
        contract_requirement_sources,
        contract_ensures,
        exceptional_ensures,
        contract_mutable,
        contract_claims,
        opaque_contract_supported,
        predicate_unfoldings,
        recursion_measure,
    ) = function_contract_summary_with_source(
        function_block,
        parsed_function,
        spec_definitions,
        parsed_kernel_function,
        source_layout,
    )?;
    // Startup already provides the memory frame for main. Its stream
    // resource carries a logical history without transferring C memory.
    let resource_derived_mutable_frame = parsed_function.program_entry_state().is_none()
        && !function_block.is_tactic_procedure()
        && (construction_result_layout(parsed_function).is_some()
            || function_block
                .requires()
                .iter()
                .any(|requirement| matches!(requirement, Requirement::Resource(_))));
    // A resource-derived function's write footprint is never lowered from
    // source: the kernel projects it from the checked resource transition,
    // and a loop inherits it as validated ranges installed at function
    // entry. Only a function with explicit startup segments hands a loop a
    // segment list here.
    let implicit_contract_mutable_segments = if resource_derived_mutable_frame {
        &[]
    } else {
        contract_mutable.as_slice()
    };
    let mut lowerer = AnnotationLowerer {
        structural_clauses: function_block.structural_clauses(),
        implicit_contract_mutable_segments,
        inherits_resource_derived_frame: resource_derived_mutable_frame,
        global_declarations: Some(parsed_function.global_declarations()),
        loop_records: record_loops.then(Vec::new),
        ..AnnotationLowerer::new(AnnotationInputs {
            local_types: parsed_function.shared_local_types(),
            spec_definitions,
            // `old(...)` names the function entry. A frontier loop is annotated
            // from the proof's execution start, which a proof that unfolds a
            // resource before its first step has already moved past: the unfold
            // names the body's cells in a new state. Lowering `old` there
            // would give the loop's entry-state reads a state the proof's
            // own `old(...)` and `at(function.entry, ...)` never name, so the
            // checked function entry is used when the proof recorded one.
            entry_state: frame_entry
                .and_then(|frame_entry| frame_entry.checked_entry_state)
                .unwrap_or(entry_state),
            result_type: parsed_function.return_type().kernel_result_type(),
            entry_values: parameter_values(ParameterBinding::new(
                parsed_function.parameters(),
                arguments,
            ))?
            .into(),
            aggregate_parameters: parsed_function
                .parameters()
                .iter()
                .filter(|p| p.is_struct_value())
                .map(|p| p.name().to_string())
                .collect::<BTreeSet<_>>()
                .into(),
            program_parameter_types: program_parameter_types(parsed_function.parameters()).into(),
            click_parameter_types: Default::default(),
            quantifier_producer: crate::kernel::Producer::FunctionQuantifier,
        })
    };
    lowerer.elaborated_loop_invariants = elaborate_loop_invariants(
        lowerer.structural_clauses,
        parsed_function,
        spec_definitions,
        source_layout,
        None,
    )?;
    let loop_resources = loop_resource_declarations(
        function_block,
        parsed_function,
        resource_environment,
        &mut lowerer,
        source_layout,
    )?;
    lowerer.loop_resources = loop_resources;
    let prelowered = parsed_function.prelowered_kernel_function().is_some();
    let body = if prelowered {
        let typed_loop_bindings = typed_loop_source_bindings(parsed_kernel_function.body());
        lowerer.lower_kernel_statement(parsed_kernel_function.body(), &typed_loop_bindings)?
    } else {
        lowerer.lower_statement(parsed_function.body(), parsed_function.control_targets())?
    };
    let natural_source = parsed_function.natural_control_loop();
    let natural_control_loop = natural_source.is_some();
    let body = if let Some((backedge_target, natural_exit_target, _)) = natural_source
        && function_block.structural_clauses().for_loop(0).is_some()
    {
        let invariant_checks = lowerer.loop_invariant_checks(0)?;
        let effect_checks = lowerer.loop_frame_checks(0)?;
        let resource_specs = lowerer.loop_resource_specs(0);
        let (ranking_measures, structural_measure) = lowerer.loop_measure_clauses(0, None)?;
        let mut loop_body = crate::kernel::program_while_with_invariant_and_effect_checks(
            crate::kernel::program_expression::int32_literal(1),
            Vec::new(),
            invariant_checks,
            effect_checks,
            body,
        )
        .with_loop_resource_specs(resource_specs)
        .with_loop_ranking_measures(ranking_measures)
        .with_loop_structural_measure(structural_measure)
        .with_backedge_target(backedge_target);
        if let Some(target) = natural_exit_target {
            loop_body = loop_body.with_natural_exit_target(target);
        }
        loop_body
    } else {
        body
    };
    let no_loop_resources = lowerer.loop_resources.is_empty();
    let shape = lowerer
        .loop_records
        .take()
        .map(|records| LoopAnnotationShape {
            loops_lower_alone: !natural_control_loop && !prelowered && no_loop_resources,
            records,
            contract_mutable: contract_mutable.clone(),
            resource_derived_mutable_frame,
            entry_values: lowerer.entry_values,
            aggregate_parameters: lowerer.aggregate_parameters,
            program_parameter_types: lowerer.program_parameter_types,
            click_parameter_types: lowerer.click_parameter_types,
            c_loops: std::sync::OnceLock::new(),
        });
    let source_body = parsed_kernel_function.body().clone();
    let mut function = program_function(
        parsed_function.return_type().kernel_result_type(),
        parsed_function.name().to_string(),
        parsed_function
            .parameters()
            .iter()
            .map(crate::languages::interface::ImportedParameter::to_kernel_parameter)
            .collect(),
        body,
    )
    .with_return_pointee_constant(parsed_function.return_pointee_is_constant())
    .with_return_pointee_class(parsed_function.return_pointee_class())
    .with_source_body(source_body)
    .with_natural_loop_source(natural_source.map(|(target, exit, _)| (target, exit)))
    .with_control_targets_from(parsed_kernel_function);
    if parsed_kernel_function.is_program_entry() {
        function = function.with_program_entry();
    }
    if let Some(struct_name) = parsed_function.return_struct_name() {
        let layout = parsed_function
            .structs()
            .get(struct_name)
            .expect("struct return has a parsed layout")
            .to_kernel_aggregate_layout();
        function = match parsed_kernel_function
            .contract_interface()
            .aggregate_return_mode()
        {
            crate::kernel::AggregateReturnMode::Copy => {
                function.with_return_aggregate_layout(layout)
            }
            crate::kernel::AggregateReturnMode::Construction => {
                function.with_construction_return(layout)
            }
        };
    }
    if let Some((index, layout)) = parsed_kernel_function
        .contract_interface()
        .construction_parameter()
    {
        function = function.with_construction_parameter(index, layout.clone());
    }
    let mut function = function
        .with_global_variables(parsed_kernel_function.global_variables().to_vec())
        .with_global_arrays(parsed_kernel_function.global_arrays().to_vec())
        .with_global_aggregates(parsed_kernel_function.global_aggregates().to_vec())
        .with_global_aggregate_arrays(parsed_kernel_function.global_aggregate_arrays().to_vec())
        .with_static_variables(parsed_kernel_function.static_variables().to_vec())
        .with_static_arrays(parsed_kernel_function.static_arrays().to_vec())
        .with_static_aggregates(parsed_kernel_function.static_aggregates().to_vec())
        .with_static_aggregate_arrays(parsed_kernel_function.static_aggregate_arrays().to_vec())
        .with_callee_static_storage(parsed_kernel_function.callee_static_storage().to_vec())
        .with_string_literals(parsed_kernel_function.string_literals().to_vec())
        .with_resource_summary(resource_requires, resource_ensures)
        .with_dependent_transfers(&function_block.dependent_transfers)
        .map_err(ClickError::new)?
        .with_fresh_result_allocation(function_block.allocates_result())
        .with_resource_constructors(resource_constructors)
        .with_prepared_composite_resource_definitions(
            crate::surface::verification::prepared_composite_resource_definitions(
                resource_environment,
                spec_definitions,
            )?,
        )
        .with_ordinary_abstract_families(ordinary_abstract_families(resource_environment))
        .with_predicate_unfoldings(predicate_unfoldings)
        .with_contract(
            contract_requires,
            contract_ensures,
            contract_mutable,
            contract_claims,
            opaque_contract_supported,
        )
        .with_allocated_object_class(function_block.signature().allocated_object_class())
        .with_contract_requirement_sources(contract_requirement_sources);
    // The peers travel with the measure: they are what the anchor
    // ranks calls to, and a function without an expression measure ranks
    // none.
    let recursion_binder = match function_block.decreases() {
        Some(FunctionDecrease::Binder(binder)) => Some(binder.clone()),
        _ => None,
    };
    let recursion_resource =
        crate::surface::verification::function_recursion_resource_requirement(function_block)?;
    if !recursion_measure.is_empty() || recursion_binder.is_some() || recursion_resource.is_some() {
        function = function.with_recursion_peers(function_block.recursion_peers().to_vec());
    }
    function = function
        .with_divergence(function_block.signature().diverges())
        .with_recursion_binder(recursion_binder)
        .with_recursion_resource(recursion_resource);
    function = function.with_recursion_measure(recursion_measure);
    if let Some(exceptional_type) = function_block.signature().exceptional_type() {
        function = function
            .with_exceptional_outcome(exceptional_type.to_kernel_type())
            .with_exceptional_ensures(exceptional_ensures);
    }
    let function = function
        .with_trailing_value_parameters(function_block.witness_count())
        .ok_or_else(|| {
            ClickError::new(format!(
                "`{}` has more contract value parameters than parameters",
                function_block.signature().name()
            ))
        })?;
    let function = if resource_derived_mutable_frame {
        let function = function.with_resource_derived_mutable_frame();
        if !function_block.is_external()
            && let Some(frame_entry) = frame_entry
        {
            let checked_entry = match frame_entry.checked_entry_state {
                Some(state) => state.clone(),
                None => crate::kernel::program_function_entry_state_or_refusal(
                    entry_state,
                    &function,
                    arguments,
                )
                .map_err(|refusal| {
                    resource_derived_loop_entry_error(refusal, parsed_function.name())
                })?,
            };
            let mut budget = crate::kernel::ExecutionBudget::for_new_execution();
            // The frames are read off the function's own entry clauses.
            match crate::kernel::establish_resource_derived_loop_frames(
                function,
                &checked_entry,
                &frame_entry.assumptions.clone().assume_entry_clause_spans(),
                &mut budget,
            ) {
                Ok(Ok(function)) => function,
                Ok(Err(refusal)) => {
                    return Err(resource_derived_loop_frame_error(
                        refusal,
                        parsed_function.name(),
                    ));
                }
                Err(limit) => {
                    return Err(ClickError::new(format!(
                        "resource-derived loop-frame establishment for `{}` stopped at {}",
                        limit.describe(),
                        parsed_function.name()
                    )));
                }
            }
        } else {
            function
        }
    } else {
        function
    };
    if let Some(parameter) =
        crate::kernel::modified_by_value_aggregate_parameter_with_current_ensure_in_source(
            &function,
        )
    {
        return Err(ClickError::new(format!(
            "by-value aggregate parameter `{parameter}` is modified, but a postcondition reads its current state"
        )));
    }
    let shape = shape.map(|mut shape| {
        shape.loops_lower_alone =
            shape.loops_lower_alone && count_kernel_loops(function.body()) == shape.records.len();
        shape
    });
    Ok((function, shape))
}

/// Lowers one `branch ensuring` fact as a state-parametric kernel
/// proposition. Unlike fixed-state proof lowering, this keeps C bindings as
/// expressions so the kernel can check the same interface against both
/// concrete arm states and the abstract successor state.
#[allow(clippy::too_many_arguments)]
pub(in crate::surface) fn lower_branch_interface_fact(
    proposition: &SyntaxProposition,
    parsed_function: &crate::languages::interface::ImportedFunction,
    entry_state: &ExecutionState,
    current_state: &ExecutionState,
    branch_join_target: &ProgramPointRef,
    retained_states: &RecordedStates,
    parameter_binding: ParameterBinding<'_>,
    spec_definitions: SpecDefinitions<'_>,
    integer_values: &PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
    algebraic_values: &PersistentBinderMap<SpecAlgebraicExpression>,
    elaborated: &ElaboratedProofClause,
) -> Result<SpecProposition, ClickError> {
    let _timing = crate::instrumentation::OperationTiming::new(
        parsed_function.name(),
        "",
        "branch interface fact lowering",
    );
    let mut names = BTreeSet::new();
    crate::surface::lowering::collect_click_proposition_referenced_names(proposition, &mut names);
    let parameters = match parameter_binding.index {
        Some(index) => names
            .iter()
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
            .filter_map(|name| index.position(name))
            .map(|position| &parameter_binding.parameters[position])
            .collect::<Vec<_>>(),
        None => parameter_binding.parameters.iter().collect(),
    };
    let mut lowerer = AnnotationLowerer {
        local_type_state: Some(current_state),
        global_declarations: Some(parsed_function.global_declarations()),
        branch_join_target: Some(branch_join_target),
        retained_states: Some(retained_states),
        ..AnnotationLowerer::new(AnnotationInputs {
            local_types: parsed_function.shared_local_types(),
            spec_definitions,
            entry_state,
            result_type: parsed_function.return_type().kernel_result_type(),
            entry_values: parameter_values_named(parameter_binding, &names)?.into(),
            aggregate_parameters: parameters
                .iter()
                .filter(|p| p.is_struct_value())
                .map(|p| p.name().to_string())
                .collect::<BTreeSet<_>>()
                .into(),
            program_parameter_types: program_parameter_types(parameters.iter().copied()).into(),
            click_parameter_types: Default::default(),
            quantifier_producer: crate::kernel::Producer::ProofQuantifier,
        })
    };
    // The fact was elaborated with the C names in scope where the arms
    // rejoin, so its C locals are typed from those.
    lowerer
        .lower_elaborated_proof_clause(
            elaborated,
            &SpecElaborationContext {
                integer_values: integer_values.clone(),
                algebraic_values: algebraic_values.clone(),
                ..Default::default()
            },
        )
        .map_err(ClickError::new)
}

/// The elaborator and context of a fixed-state proof: `old(...)` names the
/// function entry, a predicate call stays a predicate, recorded states
/// are fixed states, and the proof's current locals and `result` are fixed
/// values. `pointer_types` names the array parameters and proof-local
/// array bindings in scope; `opaque_click_functions` names the calls the
/// proof unfolds itself.
#[allow(clippy::too_many_arguments)]
fn fixed_state_elaboration<'a>(
    pointer_types: BTreeMap<String, ProgramType>,
    bound_array_memories: BTreeMap<String, SpecPoint>,
    entry_state: &'a ExecutionState,
    entry_values: ProgramValueBindings,
    current_values: ProgramValueBindings,
    result: Option<FixedStateResult<'_>>,
    retained_states: &'a RecordedStates,
    spec_definitions: SpecDefinitions<'a>,
    _opaque_click_functions: BTreeSet<String>,
) -> (AnnotationLowerer<'a>, SpecElaborationContext) {
    let result = result.map(|value| RetainedProgramValue::from(value.to_stored().into_value()));
    let lowerer = AnnotationLowerer {
        retained_states: Some(retained_states),
        reads_retired_instances: true,
        ..AnnotationLowerer::new(AnnotationInputs {
            local_types: Default::default(),
            spec_definitions,
            entry_state,
            result_type: result
                .as_ref()
                .map(|value| value.program_type())
                .unwrap_or(ProgramType::Int32),
            entry_values: entry_values.into(),
            aggregate_parameters: Default::default(),
            program_parameter_types: pointer_types.into(),
            click_parameter_types: Default::default(),
            quantifier_producer: crate::kernel::Producer::ProofQuantifier,
        })
    };
    // The proof's current locals are fixed values in every context: a name a
    // state or the entry does not bind keeps its current value, as the
    // proof reads it.
    let mut context = SpecElaborationContext {
        values: current_values
            .into_retained()
            .map(|(name, value)| (name, SpecExpression::value(value).into()))
            .collect(),
        // A bound array name reads in the memory its binding names. Without
        // this an argument that names another state (`old(a)`, `at(point, a)`)
        // would index the application's current memory instead.
        array_points: bound_array_memories.into_iter().collect(),
        ..SpecElaborationContext::default()
    };
    context.contract_result = result;
    context.contract_result_in_scope = context.contract_result.is_some();
    (lowerer, context)
}

/// Elaborates a fixed-state proposition with already-elaborated symbolic
/// algebraic and Integer bindings. The bindings are logical values captured at the
/// application site, so entering `old(...)` or another state keeps the
/// same value instead of re-evaluating its source expression there.
#[allow(clippy::too_many_arguments)]
pub(in crate::surface) fn elaborate_fixed_state_proposition_with_algebraic_and_integer_values(
    proposition: &SyntaxProposition,
    pointer_types: BTreeMap<String, ProgramType>,
    bound_array_memories: BTreeMap<String, SpecPoint>,
    entry_state: &ExecutionState,
    current_type_state: &ExecutionState,
    entry_values: ProgramValueBindings,
    current_values: ProgramValueBindings,
    algebraic_values: PersistentBinderMap<SpecAlgebraicExpression>,
    integer_values: &PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
    result: Option<FixedStateResult<'_>>,
    retained_states: &RecordedStates,
    spec_definitions: SpecDefinitions<'_>,
    opaque_click_functions: BTreeSet<String>,
    declarations: FixedStateDeclarations,
    elaborated: Option<&ElaboratedProofClause>,
) -> Result<SpecProposition, String> {
    let (mut lowerer, context) = fixed_state_elaboration(
        pointer_types,
        bound_array_memories,
        entry_state,
        entry_values,
        current_values,
        result,
        retained_states,
        spec_definitions,
        opaque_click_functions,
    );
    // What the clause's names are declared as: the structs C parameters
    // point to, and the types of a theorem's native parameters.
    lowerer.click_parameter_types = declarations.click_parameter_types.into();
    // A declared object has a type before it has a value. In particular,
    // forming and casting its address must not read uninitialized storage.
    lowerer.local_type_state = Some(current_type_state);
    let mut context = context;
    context.at_exceptional_exit = declarations.at_exceptional_exit;
    context.arrays_at_different_states = declarations.arrays_at_different_states;
    if let Some(point) = declarations.read_point {
        context.current_point = point;
    }
    context.resource_values = declarations.resource_values;
    context.algebraic_values = algebraic_values;
    context.integer_values = integer_values.clone();
    // A proof local bound to a captured value shadows older bindings of any sort.
    for (name, value) in declarations.local_values.iter() {
        context.shadow(name);
        context.values.insert(name.clone(), value.clone().into());
    }
    context.proof_local_values = declarations.local_values;
    // Reserve captured values referenced by this proposition, including native
    // machine values supplied as predicate arguments. This one source walk
    // keeps nested binders from rescanning the context.
    let mut captures = BTreeSet::<QuantifierCapture>::new();
    collect_click_proposition_referenced_bindings(proposition, &mut captures);
    let mut referenced = BTreeSet::new();
    for capture in captures {
        match capture {
            QuantifierCapture::Name(name) | QuantifierCapture::Program(name) => {
                referenced.insert(name);
            }
            QuantifierCapture::Variable(variable) => {
                // Only this lowering's own producer can collide with a
                // variable it is about to bind.
                if variable.producer() == Some(lowerer.quantifier_producer) {
                    lowerer.next_quantifier_variable = lowerer.next_quantifier_variable.max(
                        variable
                            .0
                            .checked_add(1)
                            .ok_or("quantifier variable identity exhausted")?,
                    );
                }
            }
        }
    }
    lowerer.capture_referenced_names = Some(Arc::new(referenced.clone()));
    for name in referenced {
        if let Some(SpecBinding::Expression(value)) = context.values.get(&name) {
            let captured =
                crate::kernel::SpecIntegerExpression::FromMachine(Box::new(value.clone()));
            if let Some(variable) =
                max_spec_integer_expression_variable(&captured, lowerer.quantifier_producer)
            {
                lowerer.next_quantifier_variable = lowerer.next_quantifier_variable.max(
                    variable
                        .0
                        .checked_add(1)
                        .ok_or("quantifier variable identity exhausted")?,
                );
            }
        }
        if let Some(crate::kernel::SpecIntegerExpression::Term(term)) =
            context.integer_values.get(&name)
            && let Some(variable) = max_spec_integer_expression_variable(
                &crate::kernel::SpecIntegerExpression::Term(term.clone()),
                lowerer.quantifier_producer,
            )
        {
            lowerer.next_quantifier_variable = lowerer.next_quantifier_variable.max(
                variable
                    .0
                    .checked_add(1)
                    .ok_or("quantifier variable identity exhausted")?,
            );
        }
    }
    match elaborated {
        Some(clause) => lowerer.lower_elaborated_proof_clause(clause, &context),
        None => lowerer.click_proposition_to_spec_proposition(proposition, &context),
    }
}

/// How a contract `let`'s value binds at a theorem's fixed state, from the
/// theorem's declarations and the values bound before it: the kind its
/// elaboration as a `let` gives it.
pub(in crate::surface) fn fixed_state_contract_let_kind(
    click_type: Option<&ClickType>,
    value: &SyntaxTerm,
    state: &ExecutionState,
    values: ProgramValueBindings,
    integer_values: &PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
    click_parameter_types: &BTreeMap<String, ClickType>,
    spec_definitions: SpecDefinitions<'_>,
) -> Option<ContractLetKind> {
    let retained_states = RecordedStates::new();
    let (mut lowerer, mut context) = fixed_state_elaboration(
        BTreeMap::new(),
        BTreeMap::new(),
        state,
        values.clone(),
        values,
        None,
        &retained_states,
        spec_definitions,
        BTreeSet::new(),
    );
    lowerer.click_parameter_types = click_parameter_types.clone().into();
    lowerer.local_type_state = Some(state);
    context.integer_values = integer_values.clone();
    lowerer
        .elaborator()
        .contract_let_kind(click_type, value, &TypingEnvironment::of(&context))
}

/// Elaborates an algebraic expression at a fixed proof state without
/// evaluating or expanding it. This is the symbolic value captured for an
/// algebraic theorem argument.
#[allow(clippy::too_many_arguments)]
pub(in crate::surface) fn elaborate_fixed_state_algebraic_expression(
    expression: &SyntaxTerm,
    pointer_types: BTreeMap<String, ProgramType>,
    entry_state: &ExecutionState,
    current_state: Option<&ExecutionState>,
    entry_values: ProgramValueBindings,
    current_values: ProgramValueBindings,
    algebraic_values: PersistentBinderMap<SpecAlgebraicExpression>,
    integer_values: &PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
    result: Option<FixedStateResult<'_>>,
    retained_states: &RecordedStates,
    spec_definitions: SpecDefinitions<'_>,
    opaque_click_functions: BTreeSet<String>,
) -> Result<SpecAlgebraicExpression, String> {
    let (mut lowerer, mut context) = fixed_state_elaboration(
        pointer_types,
        BTreeMap::new(),
        entry_state,
        entry_values,
        current_values,
        result,
        retained_states,
        spec_definitions,
        opaque_click_functions,
    );
    // Arguments resolve names in the scope a goal at this point does.
    lowerer.local_type_state = current_state;
    context.algebraic_values = algebraic_values;
    context.integer_values = integer_values.clone();
    lowerer.capture_referenced_names =
        Some(Arc::new(contract_expression_referenced_names(expression)));
    lowerer.lower_written_algebraic_term(expression, &context)
}

/// Elaborates an Integer expression at a fixed proof state without
/// evaluating or expanding it. This is the symbolic value captured for an
/// Integer theorem argument.
#[allow(clippy::too_many_arguments)]
pub(in crate::surface) fn elaborate_fixed_state_integer_expression(
    expression: &SyntaxTerm,
    pointer_types: BTreeMap<String, ProgramType>,
    entry_state: &ExecutionState,
    current_state: Option<&ExecutionState>,
    entry_values: ProgramValueBindings,
    current_values: ProgramValueBindings,
    result: Option<FixedStateResult<'_>>,
    retained_states: &RecordedStates,
    spec_definitions: SpecDefinitions<'_>,
    opaque_click_functions: BTreeSet<String>,
) -> Result<crate::kernel::SpecIntegerExpression, String> {
    elaborate_fixed_state_integer_expression_with_integer_values(
        expression,
        pointer_types,
        entry_state,
        current_state,
        entry_values,
        current_values,
        &PersistentBinderMap::default(),
        Default::default(),
        result,
        retained_states,
        spec_definitions,
        opaque_click_functions,
    )
}

/// Elaborates a fixed-state Integer expression with already captured
/// mathematical bindings in scope.  The ordinary helper above is used for
/// expressions whose Integer names are all introduced by the expression
/// itself; theorem application also needs to preserve caller Integer
/// parameters and checked-proof locals while capturing a fold argument.
#[allow(clippy::too_many_arguments)]
pub(in crate::surface) fn elaborate_fixed_state_integer_expression_with_integer_values(
    expression: &SyntaxTerm,
    pointer_types: BTreeMap<String, ProgramType>,
    entry_state: &ExecutionState,
    current_state: Option<&ExecutionState>,
    entry_values: ProgramValueBindings,
    current_values: ProgramValueBindings,
    integer_values: &PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
    algebraic_values: PersistentBinderMap<SpecAlgebraicExpression>,
    result: Option<FixedStateResult<'_>>,
    retained_states: &RecordedStates,
    spec_definitions: SpecDefinitions<'_>,
    opaque_click_functions: BTreeSet<String>,
) -> Result<crate::kernel::SpecIntegerExpression, String> {
    let (mut lowerer, context) = fixed_state_elaboration(
        pointer_types,
        BTreeMap::new(),
        entry_state,
        entry_values,
        current_values,
        result,
        retained_states,
        spec_definitions,
        opaque_click_functions,
    );
    // Arguments resolve names in the scope a goal at this point does.
    lowerer.local_type_state = current_state;
    let mut context = context;
    let mut referenced_names = BinderSet::new();
    crate::surface::lowering::collect_contract_expression_referenced_binders(
        expression,
        &mut referenced_names,
    );
    let mut referenced_integer_values = PersistentBinderMap::default();
    for name in referenced_names {
        if let Some(value) = integer_values.get(&name) {
            referenced_integer_values =
                referenced_integer_values.with_inserted(name, value.clone());
        }
    }
    context.integer_values = referenced_integer_values.clone();
    context.algebraic_values = algebraic_values;
    lowerer.capture_referenced_names =
        Some(Arc::new(contract_expression_referenced_names(expression)));

    // Fold binders allocate from the fixed-state elaborator's local range.
    // Reserve identities already present in captured Integer arguments so a
    // fold's accumulator or item cannot capture a caller value.
    for (_, value) in referenced_integer_values.iter() {
        if let Some(variable) =
            max_spec_integer_expression_variable(value, lowerer.quantifier_producer)
        {
            lowerer.next_quantifier_variable = lowerer.next_quantifier_variable.max(
                variable
                    .0
                    .checked_add(1)
                    .ok_or("quantifier variable identity exhausted")?,
            );
        }
    }
    lowerer.lower_written_integer_term(expression, &context)
}

// The same lexical walk selects named bindings and captures already embedded
// by `intro`/proof-local substitution. Neither route inspects ambient facts or
// memory: only the values in the selected proposition reserve binder identities.
#[derive(Eq, PartialEq, Ord, PartialOrd)]
enum QuantifierCapture {
    Name(String),
    /// `program::x`, which no binder named `x` hides.
    Program(String),
    Variable(Variable),
}

impl From<String> for QuantifierCapture {
    fn from(name: String) -> Self {
        Self::Name(name)
    }
}

impl ReferencedBinding for QuantifierCapture {
    fn qualified(name: &str) -> Option<Self> {
        Some(Self::Program(name.to_owned()))
    }
    fn program(binding: &crate::kernel::BindingName) -> Option<Self> {
        crate::instrumentation::record_deterministic_work(1);
        binding
            .unresolved_name()
            .map(|name| Self::Name(name.to_owned()))
    }

    fn captured_value(value: &crate::kernel::StoredProgramValue, names: &mut BTreeSet<Self>) {
        crate::instrumentation::record_deterministic_work(1);
        let captured = crate::kernel::SpecIntegerExpression::FromMachine(Box::new(
            SpecExpression::value(value.clone()),
        ));
        // The capturing lowering's producer is not known here; each
        // producer's highest variable is recorded, and the lowering keeps
        // only its own.
        let mut variables = BTreeSet::new();
        crate::kernel::collect_spec_integer_bound_variables(&captured, &mut variables);
        let mut highest = BTreeMap::<crate::kernel::Producer, Variable>::new();
        for variable in variables {
            if let Some(producer) = variable.producer() {
                let entry = highest.entry(producer).or_insert(variable);
                if variable.0 > entry.0 {
                    *entry = variable;
                }
            }
        }
        names.extend(highest.into_values().map(Self::Variable));
    }
}

/// The kernel visitor includes both free and bound identities, including
/// those nested in machine/C payloads.
/// The highest variable `producer` minted that `expression` binds, which a
/// lowering of the same producer must number above.
fn max_spec_integer_expression_variable(
    expression: &crate::kernel::SpecIntegerExpression,
    producer: crate::kernel::Producer,
) -> Option<crate::kernel::Variable> {
    let mut variables = BTreeSet::new();
    crate::kernel::collect_spec_integer_bound_variables(expression, &mut variables);
    variables
        .into_iter()
        .filter(|variable| variable.producer() == Some(producer))
        .max_by_key(|variable| variable.0)
}

/// A kernel C fragment, such as a contract segment's resolved bound, in the
/// kernel's spec form at a fixed state. The fragment is already resolved
/// and typed, so it lowers directly rather than as a written term.
pub(in crate::surface) fn lower_fixed_state_program_fragment(
    expression: &ProgramExpression,
    pointer_types: BTreeMap<String, ProgramType>,
    entry_state: &ExecutionState,
    entry_values: ProgramValueBindings,
    current_values: ProgramValueBindings,
    result: Option<FixedStateResult<'_>>,
) -> Result<SpecExpression, String> {
    let retained_states = RecordedStates::new();
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let (mut lowerer, context) = fixed_state_elaboration(
        pointer_types,
        BTreeMap::new(),
        entry_state,
        entry_values,
        current_values,
        result,
        &retained_states,
        SpecDefinitions::without_structs(&predicates, &functions),
        BTreeSet::new(),
    );
    // A state the fragment enters reads only the names it reads.
    let mut names = BTreeSet::new();
    collect_program_expression_referenced_names(expression, &mut names);
    lowerer.capture_referenced_names = Some(Arc::new(names));
    lowerer.lower_program_expression_to_spec(expression, &context)
}

/// Elaborates an expression stated in a fixed-state proof into the kernel's
/// spec form, as `elaborate_fixed_state_proposition` does a proposition; the
/// kernel then evaluates the result at the proof's state.
#[allow(clippy::too_many_arguments)]
pub(in crate::surface) fn elaborate_fixed_state_expression(
    expression: &SyntaxTerm,
    pointer_types: BTreeMap<String, ProgramType>,
    entry_state: &ExecutionState,
    current_state: Option<&ExecutionState>,
    entry_values: ProgramValueBindings,
    current_values: ProgramValueBindings,
    result: Option<FixedStateResult<'_>>,
    retained_states: &RecordedStates,
    spec_definitions: SpecDefinitions<'_>,
    opaque_click_functions: BTreeSet<String>,
) -> Result<SpecExpression, String> {
    elaborate_fixed_state_expression_with_algebraic_values(
        expression,
        pointer_types,
        entry_state,
        current_state,
        entry_values,
        current_values,
        Default::default(),
        result,
        retained_states,
        spec_definitions,
        opaque_click_functions,
    )
}

#[allow(clippy::too_many_arguments)]
pub(in crate::surface) fn elaborate_fixed_state_expression_with_algebraic_values(
    expression: &SyntaxTerm,
    pointer_types: BTreeMap<String, ProgramType>,
    entry_state: &ExecutionState,
    current_state: Option<&ExecutionState>,
    entry_values: ProgramValueBindings,
    current_values: ProgramValueBindings,
    algebraic_values: PersistentBinderMap<SpecAlgebraicExpression>,
    result: Option<FixedStateResult<'_>>,
    retained_states: &RecordedStates,
    spec_definitions: SpecDefinitions<'_>,
    opaque_click_functions: BTreeSet<String>,
) -> Result<SpecExpression, String> {
    elaborate_fixed_state_expression_with_algebraic_and_integer_values(
        expression,
        pointer_types,
        entry_state,
        current_state,
        entry_values,
        current_values,
        algebraic_values,
        &PersistentBinderMap::default(),
        result,
        retained_states,
        spec_definitions,
        opaque_click_functions,
    )
}

#[allow(clippy::too_many_arguments)]
pub(in crate::surface) fn elaborate_fixed_state_expression_with_algebraic_and_integer_values(
    expression: &SyntaxTerm,
    pointer_types: BTreeMap<String, ProgramType>,
    entry_state: &ExecutionState,
    current_state: Option<&ExecutionState>,
    entry_values: ProgramValueBindings,
    current_values: ProgramValueBindings,
    algebraic_values: PersistentBinderMap<SpecAlgebraicExpression>,
    integer_values: &PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
    result: Option<FixedStateResult<'_>>,
    retained_states: &RecordedStates,
    spec_definitions: SpecDefinitions<'_>,
    opaque_click_functions: BTreeSet<String>,
) -> Result<SpecExpression, String> {
    let (mut lowerer, mut context) = fixed_state_elaboration(
        pointer_types,
        BTreeMap::new(),
        entry_state,
        entry_values,
        current_values,
        result,
        retained_states,
        spec_definitions,
        opaque_click_functions,
    );
    // Arguments resolve names in the scope a goal at this point does.
    lowerer.local_type_state = current_state;
    context.algebraic_values = algebraic_values;
    // Capture only bindings mentioned by this argument. Reserve their Integer
    // identities before a nested fold or function allocates fresh binders.
    let names = contract_expression_referenced_names(expression);

    for name in &names {
        if let Some(value) = integer_values.get(name) {
            context.integer_values = context
                .integer_values
                .with_inserted(name.clone(), value.clone());
            if let Some(variable) =
                max_spec_integer_expression_variable(value, lowerer.quantifier_producer)
            {
                lowerer.next_quantifier_variable = lowerer.next_quantifier_variable.max(
                    variable
                        .0
                        .checked_add(1)
                        .ok_or("quantifier variable identity exhausted")?,
                );
            }
        }
    }
    // A state the expression enters reads only these names, as for a
    // proposition, rather than every local the state's state binds.
    lowerer.capture_referenced_names = Some(Arc::new(names));
    lowerer.lower_written_native_term(expression, &context)
}

/// Elaborates one `requires` proposition into the kernel's spec form, exactly
/// as `function_contract_summary` elaborates the contract's clauses; the
/// kernel then lowers it at the function's entry state. A predicate call
/// stays a predicate.
///
/// `entry_state` is the state the kernel lowers the result at. Its bindings
/// give a file-scope array its declared element type, as the contract
/// summary's entry state does: elaborated over an empty state, `bytes[6]` of
/// a `uint8 bytes[8]` defaulted to an `int32` load at byte 24, a different
/// cell from the one the C program and every other clause read.
pub(in crate::surface) fn elaborate_requirement_proposition(
    parameter_binding: ParameterBinding<'_>,
    entry_state: &ExecutionState,
    proposition: &SyntaxProposition,
    spec_definitions: SpecDefinitions<'_>,
    global_declarations: crate::languages::interface::GlobalDeclarations,
) -> Result<SpecProposition, ClickError> {
    elaborate_contract_proposition(
        parameter_binding,
        entry_state,
        proposition,
        spec_definitions,
        global_declarations,
        None,
    )
}

/// [`elaborate_requirement_proposition`], for a clause read at the
/// function's exit when `result_type` is given: bare `result` names the
/// contract result, of that type, as in a postcondition.
pub(in crate::surface) fn elaborate_contract_proposition(
    parameter_binding: ParameterBinding<'_>,
    entry_state: &ExecutionState,
    proposition: &SyntaxProposition,
    spec_definitions: SpecDefinitions<'_>,
    global_declarations: crate::languages::interface::GlobalDeclarations,
    result_type: Option<ProgramType>,
) -> Result<SpecProposition, ClickError> {
    // A requirement reads only the parameters it names: with the binding's
    // index, the parameter tables hold those alone.
    let parameters: Vec<&crate::languages::interface::ImportedParameter> =
        match parameter_binding.index {
            Some(index) => {
                let mut names = BTreeSet::new();
                crate::surface::lowering::collect_click_proposition_referenced_names(
                    proposition,
                    &mut names,
                );
                names
                    .iter()
                    .filter_map(|name| index.position(name))
                    .map(|position| &parameter_binding.parameters[position])
                    .collect()
            }
            None => parameter_binding.parameters.iter().collect(),
        };
    let mut lowerer = contract_term_lowerer(
        &parameters,
        entry_state,
        spec_definitions,
        global_declarations,
        result_type,
    );
    // The requirement is elaborated once, binder bodies included, before
    // it is lowered, from the function's declarations alone, as its
    // contract is: its parameters and its global declarations, with no
    // state.
    let mut context = SpecElaborationContext::for_function_contract();
    context.contract_result_in_scope = result_type.is_some();
    let declared = Elaborator {
        declarations: Declarations {
            entry_state: None,
            ..lowerer.declarations()
        },
        ..lowerer.elaborator()
    };
    let (surface, elaboration_failure) = declared.elaborate_contract_clause(proposition, &context);
    #[cfg(debug_assertions)]
    elaborator::check_stored_elaboration(&lowerer, &surface, proposition, &context);
    // Classified as the contract summary classifies the same clause.
    lowerer.lower_elaborated_contract_proposition(&surface, elaboration_failure, &context)
}

fn program_parameter_types<'a>(
    parameters: impl IntoIterator<Item = &'a crate::languages::interface::ImportedParameter>,
) -> BTreeMap<String, ProgramType> {
    parameters
        .into_iter()
        .map(|p| (p.name().to_owned(), p.interface_type().to_kernel_type()))
        .collect()
}

fn contract_term_lowerer<'a>(
    parameters: &[&crate::languages::interface::ImportedParameter],
    entry_state: &'a ExecutionState,
    spec_definitions: SpecDefinitions<'a>,
    global_declarations: crate::languages::interface::GlobalDeclarations,
    result_type: Option<ProgramType>,
) -> AnnotationLowerer<'a> {
    AnnotationLowerer {
        global_declarations: Some(global_declarations),
        ..AnnotationLowerer::new(AnnotationInputs {
            local_types: Default::default(),
            spec_definitions,
            entry_state,
            result_type: result_type.unwrap_or(ProgramType::Int32),
            entry_values: Default::default(),
            aggregate_parameters: Default::default(),
            program_parameter_types: program_parameter_types(parameters.iter().copied()).into(),
            click_parameter_types: Default::default(),
            quantifier_producer: crate::kernel::Producer::RequirementQuantifier,
        })
    }
}

/// Index parameters only once per scope, and only if an argument uses a spec call.
pub(in crate::surface) fn resource_argument_lowerer<'a>(
    function: &'a crate::languages::interface::ImportedFunction,
    entry_state: impl Fn() -> &'a ExecutionState + 'a,
    spec_definitions: SpecDefinitions<'a>,
) -> impl Fn(&SyntaxTerm, Option<ProgramType>, Option<&str>) -> Result<SpecExpression, ClickError> + 'a
{
    let entry = std::cell::OnceCell::new();
    let exit = std::cell::OnceCell::new();
    move |expression, result_type, binder| {
        let scope = if result_type.is_some() { &exit } else { &entry };
        let lowerer = scope.get_or_init(|| {
            let parameters = function.parameters().iter().collect::<Vec<_>>();
            std::cell::RefCell::new(contract_term_lowerer(
                &parameters,
                entry_state(),
                spec_definitions,
                function.global_declarations(),
                result_type,
            ))
        });
        let mut context = SpecElaborationContext::for_function_contract();
        context.contract_result_in_scope = result_type.is_some();
        let mut lowerer = lowerer.borrow_mut();
        // Validation excludes shadowing. Keep this index local to the
        // element without re-indexing the entire signature for every view.
        if let Some(name) = binder {
            Arc::make_mut(&mut lowerer.program_parameter_types)
                .insert(name.to_owned(), ProgramType::Int32);
        }
        let term = lowerer.lower_written_native_term(expression, &context);
        if let Some(name) = binder {
            Arc::make_mut(&mut lowerer.program_parameter_types).remove(name);
        }
        term.map_err(|message| {
            ClickError::new(message).with_kind(crate::surface::ClickErrorKind::Type)
        })
    }
}

/// The block with each frontier loop clause resolved through the proof scope
/// it was written under, so a clause written inside a proof `match` arm lowers
/// with that arm's bindings exactly as a `have` there would.
fn resolved_function_block(
    function_block: &FunctionBlock,
) -> Result<std::borrow::Cow<'_, FunctionBlock>, ClickError> {
    function_block
        .with_resolved_structural_clauses()
        .map_err(|message| {
            ClickError::new(format!("could not resolve loop clause bindings: {message}"))
        })
}

/// Elaborate the base of every plain range in each function contract from
/// that function's declarations, as its clauses are, and store the cell
/// type the base points to on the range. Lowering reads the range's cells
/// at that type wherever the range goes: entry seeding, the caller's
/// obligation, and the range instantiated at a call.
pub(in crate::surface) fn elaborate_contract_range_types(
    file: &mut ClickFile,
    functions: &BTreeMap<String, (String, crate::languages::interface::ImportedFunction)>,
) {
    let predicates = PredicateEnvironment::new(&[]);
    let click_functions = ClickFunctionEnvironment::new(&[]);
    let record_sizes = file.record_sizes.clone();
    let definitions = SpecDefinitions::of_file(&predicates, &click_functions, &record_sizes);
    // A bodiless function's contract names the program's linked globals,
    // gathered once for every such block.
    let linked_globals = std::cell::OnceCell::new();
    let blocks = file
        .function_blocks
        .iter_mut()
        .map(|block| (block, false))
        .chain(
            file.tactic_definitions
                .iter_mut()
                .map(|definition| (definition.function_block_mut(), false)),
        )
        .chain(
            file.contract_definitions
                .iter_mut()
                .map(|definition| (definition.function_block_mut(), true)),
        );
    for (block, named_contract) in blocks {
        // A bodiless block (`extern`, a library interface, a named
        // contract) is read through its declared signature, as its callers
        // read it: Click's declaration is the interface, not a C header's.
        let external;
        let function = match functions.get(&block.signature.name) {
            Some((_, function)) if !named_contract && !block.is_external() => function,
            _ => {
                external = crate::surface::verification::external_c_function(block)
                    .with_linked_globals(linked_globals.get_or_init(|| {
                        crate::languages::interface::LinkedGlobals::of(
                            functions.values().map(|(_, function)| function),
                        )
                    }));
                &external
            }
        };
        elaborate_clause_range_types(
            function,
            definitions,
            &mut block.requires,
            block.constructs.iter_mut().chain(
                block
                    .ensures
                    .iter_mut()
                    .chain(&mut block.exceptional_ensures)
                    .filter_map(|ensure| match &mut ensure.ensure {
                        Ensure::Resource(clause) => Some(clause),
                        Ensure::Proposition(_) => None,
                    }),
            ),
        );
        elaborate_region_range_types(block, function, definitions);
    }
}

/// Elaborate the plain ranges of each loop or proof region's resource
/// clauses where the region is entered, with the C names in scope there, as
/// its invariants are elaborated (`elaborate_loop_invariants`).
fn elaborate_region_range_types(
    block: &mut FunctionBlock,
    function: &crate::languages::interface::ImportedFunction,
    definitions: SpecDefinitions<'_>,
) {
    if block
        .structural_clauses
        .iter()
        .all(|clause| clause.resources().is_empty())
    {
        return;
    }
    let layout = match function.prelowered_kernel_function() {
        Some(_) => None,
        None => SourceExecutionLayout::for_function(function).ok(),
    };
    let mut clauses = block.structural_clauses.to_vec();
    for clause in &mut clauses {
        elaborate_structural_clause_range_types(clause, layout.as_ref(), function, definitions);
    }
    block.structural_clauses = clauses.into();
}

/// Elaborate the plain ranges of `clause`'s declared resources in the scope
/// of the region it is bound to, so each range carries the element type of
/// its base. A loop clause names the locals in scope at that loop's head.
pub(in crate::surface) fn elaborate_structural_clause_range_types(
    clause: &mut StructuralClause,
    layout: Option<&SourceExecutionLayout>,
    function: &crate::languages::interface::ImportedFunction,
    definitions: SpecDefinitions<'_>,
) {
    if clause.resources().is_empty() {
        return;
    }
    let bindings = layout.and_then(|layout| {
        let entry = layout.execution_region_entry(*clause.region()).ok()?;
        layout.site(entry)?.source_bindings()
    });
    let mut declarations = Declarations::of_function(function);
    declarations.source_bindings = bindings.cloned();
    declarations.statement_declarations = None;
    let context = match clause.region() {
        CodeRegion::Loop(loop_index) => SpecElaborationContext::for_loop_invariant(*loop_index),
        _ => SpecElaborationContext::default(),
    };
    let scope = declared_scope::DeclaredScope::of_context(&declarations, &context, None);
    let elaborator = Elaborator {
        declarations: declarations.clone(),
        definitions,
        retained_states: None,
        capture_referenced_names: None,
        type_inference_failure: Default::default(),
    };
    let typing = TypingEnvironment::in_scope(&scope);
    for resource in &mut clause.resources {
        for_each_clause_segment(resource, &mut |segment| {
            elaborate_range_type(&elaborator, segment, &typing)
        });
    }
}

/// Elaborate the plain ranges of a proof script's resource clause at its
/// position in `function`, as `elaborate_proof_clause` elaborates a proof
/// proposition there: the C names in scope are `scope`, and locals take
/// their types from `current_state` where the proof has one.
pub(in crate::surface) fn elaborate_proof_resource_range_types(
    resource: &mut ResourceClause,
    function: &crate::languages::interface::ImportedFunction,
    scope: Option<&syntax::CSourceBindings>,
    result_in_scope: bool,
    retained_states: Option<&RecordedStates>,
    current_state: Option<&ExecutionState>,
    definitions: SpecDefinitions<'_>,
) {
    let mut declarations = Declarations::of_function(function);
    declarations.source_bindings = scope.cloned();
    declarations.statement_declarations = None;
    let declared = declared_scope::DeclaredScope {
        declarations: &declarations,
        integer_values: &PersistentBinderMap::default(),
        algebraic_values: &PersistentBinderMap::default(),
        values: &PersistentBinderMap::default(),
        proof_local_values: &PersistentBinderMap::default(),
        contract_result_in_scope: result_in_scope,
        contract_exception_type: None,
        retained_states,
        point: None,
        current_state,
    };
    let elaborator = Elaborator {
        declarations: declarations.clone(),
        definitions,
        retained_states,
        capture_referenced_names: None,
        type_inference_failure: Default::default(),
    };
    let typing = TypingEnvironment::in_scope(&declared);
    for_each_clause_segment(resource, &mut |segment| {
        elaborate_range_type(&elaborator, segment, &typing)
    });
}

/// Elaborate the plain ranges of each theorem's clauses and each resource
/// body, from the parameters they declare, as `elaborate_contract_range_types`
/// does for a function contract. These name no C declaration, so this runs
/// when the file is parsed.
pub(in crate::surface) fn elaborate_definition_range_types(file: &mut ClickFile) {
    elaborate_module_range_types(file, &[]);
}

pub(in crate::surface) fn elaborate_module_range_types(
    file: &mut ClickFile,
    imported: &[AlgebraicTypeDefinition],
) {
    let predicates = PredicateEnvironment::new(&[]);
    let click_functions = ClickFunctionEnvironment::new(&[]);
    let record_sizes = file.record_sizes.clone();
    let definitions = SpecDefinitions::of_file(&predicates, &click_functions, &record_sizes);
    // A theorem's clauses name its parameters, at their declared types.
    for theorem in &mut file.theorem_definitions {
        let function = declared_parameters_function(
            &theorem.name,
            theorem.parameters.iter().filter_map(declared_parameter),
        );
        elaborate_clause_range_types(
            &function,
            definitions,
            &mut theorem.requires,
            theorem
                .ensures
                .iter_mut()
                .filter_map(|ensure| match &mut ensure.ensure {
                    Ensure::Resource(clause) => Some(clause),
                    Ensure::Proposition(_) => None,
                }),
        );
    }
    // A resource body names the resource's parameters, fields, witnesses, and
    // any match-arm bindings, at their declared types.
    let datatypes = [imported, file.algebraic_type_definitions.as_slice()];
    for resource in &mut file.resource_definitions {
        let Some(body) = &mut resource.composite_body else {
            continue;
        };
        let base_parameters: Vec<_> = resource
            .parameters
            .iter()
            .filter_map(declared_parameter)
            .collect();
        elaborate_resource_body_range_types(
            &resource.name,
            body,
            &base_parameters,
            &[],
            datatypes,
            definitions,
        );
    }
}

/// Elaborate the plain ranges of a contract's requirements, read at entry,
/// and of the clauses `produced`, read where `result` is in scope, from
/// `function`'s declarations.
fn elaborate_clause_range_types<'c>(
    function: &crate::languages::interface::ImportedFunction,
    definitions: SpecDefinitions<'_>,
    requires: &mut [Requirement],
    produced: impl Iterator<Item = &'c mut ResourceClause>,
) {
    let elaborator = Elaborator::of_function(function, definitions);
    let mut context = SpecElaborationContext::for_function_contract();
    let declared = |context: &SpecElaborationContext, segment: &mut ContractSegment| {
        let scope =
            declared_scope::DeclaredScope::of_context(&elaborator.declarations, context, None);
        elaborate_range_type(&elaborator, segment, &TypingEnvironment::in_scope(&scope));
    };
    for requirement in requires {
        match requirement {
            Requirement::LoadableSegment { segment } => declared(&context, segment),
            Requirement::Resource(clause) => {
                for_each_clause_segment(clause, &mut |segment| declared(&context, segment))
            }
            Requirement::Proposition(_) => {}
        }
    }
    context.contract_result_in_scope = true;
    for clause in produced {
        for_each_clause_segment(clause, &mut |segment| declared(&context, segment));
    }
}

/// A declaration with parameters of these types and names, for the clauses
/// of a definition that is no C function: a theorem or a resource body.
fn declared_parameters_function(
    name: &str,
    parameters: impl Iterator<Item = crate::languages::interface::ImportedParameter>,
) -> crate::languages::interface::ImportedFunction {
    crate::languages::interface::ImportedFunction::external(
        InterfaceType::Void,
        name.to_string(),
        parameters.collect(),
    )
}

/// A parameter of a program type, as a declaration's parameter. A Click
/// value (an `Integer`, an algebraic value, a resource) names no memory.
fn declared_parameter(
    parameter: &FunctionParameter,
) -> Option<crate::languages::interface::ImportedParameter> {
    let interface_type = parameter.click_type().interface_type()?;
    Some(
        crate::languages::interface::ImportedParameter::from_binding(
            interface_type,
            parameter.binding_name(),
        ),
    )
}

/// Elaborate every plain range in a resource body, extending the declared
/// scope with each body's witnesses, fields, and match-arm bindings.
fn elaborate_resource_body_range_types(
    resource_name: &str,
    body: &mut CompositeResourceBody,
    outer_parameters: &[crate::languages::interface::ImportedParameter],
    outer_fields: &[ResourceFieldDefinition],
    datatypes: [&[AlgebraicTypeDefinition]; 2],
    definitions: SpecDefinitions<'_>,
) {
    let mut parameters = outer_parameters.to_vec();
    for witness in &body.witnesses {
        parameters.push(
            crate::languages::interface::ImportedParameter::from_binding(
                witness.interface_type,
                witness.name.as_str(),
            ),
        );
    }
    for field in &body.fields {
        if let Some(interface_type) = field.click_type.interface_type() {
            parameters.push(
                crate::languages::interface::ImportedParameter::from_binding(
                    interface_type,
                    field.name.as_str(),
                ),
            );
        }
    }
    let function = declared_parameters_function(resource_name, parameters.iter().cloned());
    elaborate_clause_range_types(&function, definitions, &mut [], body.contains.iter_mut());
    let Some(matched) = &mut body.matched else {
        return;
    };
    let mut all_fields = outer_fields.to_vec();
    all_fields.extend(body.fields.iter().cloned());
    let matched_application = all_fields
        .iter()
        .find(|field| field.name == matched.field)
        .and_then(|field| match &field.click_type {
            ClickType::Algebraic(application) => Some(application),
            _ => None,
        });
    let matched_datatype = matched_application.and_then(|application| {
        datatypes
            .into_iter()
            .flatten()
            .find(|datatype| datatype.name() == application.name)
    });
    for arm in &mut matched.arms {
        let mut arm_parameters = parameters.clone();
        if let (Some(application), Some(datatype)) = (matched_application, matched_datatype)
            && let Some(variant) = datatype
                .variants()
                .iter()
                .find(|variant| variant.name() == arm.variant)
        {
            for (binding_name, field_type) in arm.bindings.iter().zip(variant.fields()) {
                if let Ok(click_type) = crate::surface::validation::instantiate_field_type(
                    datatype,
                    application,
                    field_type,
                ) && let Some(interface_type) = click_type.interface_type()
                {
                    arm_parameters.push(
                        crate::languages::interface::ImportedParameter::from_binding(
                            interface_type,
                            binding_name.as_str(),
                        ),
                    );
                }
            }
        }
        elaborate_resource_body_range_types(
            resource_name,
            &mut arm.body,
            &arm_parameters,
            &all_fields,
            datatypes,
            definitions,
        );
    }
}

/// Store on a plain range the type of the cells its elaborated base points
/// to, when that is a scalar or pointer cell.
fn elaborate_range_type(
    elaborator: &Elaborator<'_>,
    segment: &mut ContractSegment,
    typing: &TypingEnvironment<'_>,
) {
    let ContractSegmentSurface::Range { base, .. } = &segment.surface else {
        return;
    };
    if segment.spans_symbolic_object() {
        return;
    }
    let Some(element_type) = elaborator.contract_pointer_element_type(base, typing) else {
        return;
    };
    // A plain range over a matrix counts its contiguous cells. The
    // surface name can retain a row even when the executable range has
    // already projected the address for a flattened access.
    let element_type = element_type.without_array_bounds();
    let cell = element_type.is_thin_pointer()
        || matches!(
            element_type,
            ProgramType::Bool
                | ProgramType::Parameter(_)
                | ProgramType::Int8
                | ProgramType::Int16
                | ProgramType::Int32
                | ProgramType::Int64
                | ProgramType::Int128
                | ProgramType::UInt8
                | ProgramType::UInt16
                | ProgramType::UInt32
                | ProgramType::UInt64
                | ProgramType::UInt128
                | ProgramType::Float32
                | ProgramType::Float64
        );
    if cell {
        segment.set_elaborated_element_type(element_type);
    }
}

/// Every range a resource clause owns or views.
fn for_each_clause_segment(
    clause: &mut ResourceClause,
    visit: &mut impl FnMut(&mut ContractSegment),
) {
    match clause {
        ResourceClause::Conditional { resource, .. }
        | ResourceClause::Named { resource, .. }
        | ResourceClause::Quantified { resource, .. } => for_each_clause_segment(resource, visit),
        ResourceClause::ViewMemory(segment) | ResourceClause::OwnMemory(segment) => visit(segment),
        ResourceClause::MemoryAggregate { segments, .. } => segments.iter_mut().for_each(visit),
        ResourceClause::Iterated(clause) => visit(&mut clause.element),
        ResourceClause::Declared { .. } => {}
    }
}

pub(in crate::surface) fn function_contract_summary(
    function_block: &FunctionBlock,
    parsed_function: &crate::languages::interface::ImportedFunction,
    spec_definitions: SpecDefinitions<'_>,
    _resource_environment: &ResourceEnvironment,
) -> Result<FunctionContractSummary, ClickError> {
    function_contract_summary_with_source(
        function_block,
        parsed_function,
        spec_definitions,
        &parsed_function.to_kernel_function(),
        None,
    )
}

fn function_contract_summary_with_source(
    function_block: &FunctionBlock,
    parsed_function: &crate::languages::interface::ImportedFunction,
    spec_definitions: SpecDefinitions<'_>,
    parsed_kernel_function: &ProgramFunction,
    source_layout: Option<&SourceExecutionLayout>,
) -> Result<FunctionContractSummary, ClickError> {
    let resolved_block = resolved_function_block(function_block)?;
    let function_block: &FunctionBlock = &resolved_block;
    let entry_state = crate::kernel::initialize_program_function_globals(
        &ExecutionState::new().with_population_creation_tracking(),
        parsed_kernel_function,
    );
    let mut lowerer = AnnotationLowerer {
        structural_clauses: function_block.structural_clauses(),
        global_declarations: Some(parsed_function.global_declarations()),
        ..AnnotationLowerer::new(AnnotationInputs {
            local_types: parsed_function.shared_local_types(),
            spec_definitions,
            entry_state: &entry_state,
            result_type: parsed_function.return_type().kernel_result_type(),
            entry_values: Default::default(),
            aggregate_parameters: Default::default(),
            program_parameter_types: parsed_function
                .parameters()
                .iter()
                .map(|parameter| {
                    (
                        parameter.name().to_string(),
                        parameter.interface_type().to_kernel_type(),
                    )
                })
                .collect::<BTreeMap<_, _>>()
                .into(),
            click_parameter_types: Default::default(),
            quantifier_producer: crate::kernel::Producer::RequirementQuantifier,
        })
    };
    // Each clause is elaborated once, from the function's declarations,
    // before it is lowered.
    let declared = elaborator::Elaborator::of_function_with_layout(
        parsed_function,
        spec_definitions,
        source_layout,
    );
    let mut context = SpecElaborationContext::for_function_contract();
    // Parameters shadow file-scope spellings in both current and old clauses.
    // Keep them as C bindings, not loads from same-named global storage.
    context.values.extend(
        parsed_function
            .parameters()
            .iter()
            .filter(|parameter| !parameter.is_reference())
            .map(|parameter| {
                // Reference expressions already retain their typed carrier. They
                // are program bindings, never lexical aliases of pointer values.
                let name = parameter.name().to_owned();
                (
                    name,
                    SpecExpression::ProgramExpression(ProgramExpression::Variable(
                        parameter.binding_name().clone(),
                    ))
                    .into(),
                )
            }),
    );
    // The predicates a clause reaches, with their bodies: the clause
    // lowers with each unfolded, so what the contract can carry is decided
    // over the clause and these bodies.
    let reachable_predicates = |proposition: &SyntaxProposition| {
        reachable_predicate_bodies(proposition, spec_definitions.predicates)
    };
    let mut opaque_contract_supported = true;
    clear_opaque_contract_refusal(function_block.signature().name());
    let mut predicate_unfoldings = Vec::new();
    let mut requires = Vec::new();
    let mut contract_requirement_sources = Vec::new();
    for proposition in requirement_definedness_surfaces(function_block.requires()) {
        let (surface, elaboration_failure) =
            declared.elaborate_contract_clause(&proposition, &context);
        #[cfg(debug_assertions)]
        elaborator::check_stored_elaboration(&lowerer, &surface, &proposition, &context);
        match lowerer.lower_elaborated_contract_proposition(&surface, elaboration_failure, &context)
        {
            Ok(proposition) => {
                requires.push(proposition);
                contract_requirement_sources.push(None);
            }
            Err(error) => {
                opaque_contract_supported = false;
                note_opaque_contract_refusal(function_block.signature().name(), error);
            }
        }
    }
    for (source_index, requirement) in function_block.requires().iter().enumerate() {
        let proposition = match requirement {
            Requirement::Proposition(proposition) => proposition.clone(),
            Requirement::LoadableSegment { segment } => SyntaxProposition::Loadable {
                segment: segment.clone(),
            },
            Requirement::Resource(_) => continue,
        };
        let predicates = reachable_predicates(&proposition);
        // An entry requirement the contract cannot carry would be neither
        // assumed by the body nor checked at a call, so it is refused rather
        // than dropped.
        if let Some(refusal) = unassumable_requirement(&proposition).or_else(|| {
            predicates.iter().find_map(|(name, body)| {
                unassumable_requirement(body)
                    .map(|refusal| format!("calls predicate `{name}`, which {refusal}"))
            })
        }) {
            return Err(ClickError::new(format!(
                "`requires` clause {} of `{}` {refusal}",
                source_index + 1,
                function_block.signature().name(),
            ))
            .with_kind(crate::surface::ClickErrorKind::Type));
        }
        if !proposition_supported_in_opaque_contract(&proposition)
            || !predicates
                .iter()
                .all(|(_, body)| proposition_supported_in_opaque_contract(body))
        {
            opaque_contract_supported = false;
            note_clause_unusable_at_a_call(function_block.signature().name());
            continue;
        }
        let (surface, elaboration_failure) =
            declared.elaborate_contract_clause(&proposition, &context);
        #[cfg(debug_assertions)]
        elaborator::check_stored_elaboration(&lowerer, &surface, &proposition, &context);
        match lowerer.lower_contract_predicate_forms(&surface, elaboration_failure, &context) {
            Ok((proposition, opaque_predicate)) => {
                if let Some(predicate) = opaque_predicate {
                    predicate_unfoldings.push(
                        PredicateUnfolding::from_lowered_contract(
                            predicate,
                            proposition.clone(),
                            crate::kernel::PredicateClause::Requirement(requires.len()),
                        )
                        .with_requirement_source(source_index),
                    );
                }
                requires.push(proposition);
                contract_requirement_sources.push(Some(source_index));
            }
            Err(error) => {
                opaque_contract_supported = false;
                note_opaque_contract_refusal(function_block.signature().name(), error);
            }
        }
    }
    // Entry reads use the live argument image. Exit clauses project logical
    // values independently of the parameter's expired C storage.
    lowerer.aggregate_parameters = parsed_function
        .parameters()
        .iter()
        .filter(|parameter| parameter.is_struct_value())
        .map(|parameter| parameter.name().to_string())
        .collect::<BTreeSet<_>>()
        .into();
    let mut ensures = Vec::new();
    // A postcondition is read in the exit state, where `result` is the
    // contract result.
    let mut ensures_context = context.clone();
    ensures_context.contract_result_in_scope = true;
    for proposition in function_block
        .ensures()
        .iter()
        .filter_map(|clause| match clause.ensure() {
            Ensure::Proposition(proposition) => Some(proposition),
            Ensure::Resource(_) => None,
        })
    {
        if !proposition_supported_in_opaque_contract(proposition)
            || !reachable_predicates(proposition)
                .iter()
                .all(|(_, body)| proposition_supported_in_opaque_contract(body))
        {
            opaque_contract_supported = false;
            note_clause_unusable_at_a_call(function_block.signature().name());
            continue;
        }
        let (surface, elaboration_failure) =
            declared.elaborate_contract_clause(proposition, &ensures_context);
        #[cfg(debug_assertions)]
        elaborator::check_stored_elaboration(&lowerer, &surface, proposition, &ensures_context);
        match lowerer.lower_contract_predicate_forms(
            &surface,
            elaboration_failure,
            &ensures_context,
        ) {
            Ok((proposition, opaque_predicate)) => {
                if let Some(predicate) = opaque_predicate {
                    predicate_unfoldings.push(PredicateUnfolding::from_lowered_contract(
                        predicate,
                        proposition.clone(),
                        crate::kernel::PredicateClause::Ensure(ensures.len()),
                    ));
                }
                ensures.push(proposition)
            }
            Err(error) => {
                opaque_contract_supported = false;
                note_opaque_contract_refusal(function_block.signature().name(), error);
            }
        }
    }

    let mut exceptional_ensures = Vec::new();
    let mut exceptional_context = context.clone();
    exceptional_context.contract_result = None;
    exceptional_context.values.insert(
        "exception".to_string(),
        SpecExpression::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::CONTRACT_EXCEPTION,
        ))
        .into(),
    );
    exceptional_context.contract_exception_type = function_block
        .signature()
        .exceptional_type()
        .map(|exceptional_type| exceptional_type.to_kernel_type());
    for clause in function_block.exceptional_ensures() {
        let Ensure::Proposition(proposition) = clause.ensure() else {
            opaque_contract_supported = false;
            note_clause_unusable_at_a_call(function_block.signature().name());
            continue;
        };
        if !proposition_supported_in_opaque_contract(proposition) {
            opaque_contract_supported = false;
            note_clause_unusable_at_a_call(function_block.signature().name());
            continue;
        }
        let (surface, elaboration_failure) =
            declared.elaborate_contract_clause(proposition, &exceptional_context);
        #[cfg(debug_assertions)]
        elaborator::check_stored_elaboration(&lowerer, &surface, proposition, &exceptional_context);
        match lowerer.lower_elaborated_contract_proposition(
            &surface,
            elaboration_failure,
            &exceptional_context,
        ) {
            Ok(proposition) => exceptional_ensures.push(proposition),
            Err(error) => {
                opaque_contract_supported = false;
                note_opaque_contract_refusal(function_block.signature().name(), error);
            }
        }
    }

    let mut mutable = Vec::new();
    {
        if let Some(startup) = parsed_function.program_entry_state() {
            mutable.extend(startup.resources().facts().iter().filter_map(|fact| {
                // Program-entry resources are concrete C globals, built with
                // signed int32 bounds by the program-entry initializer.
                let range = fact.memory_own_range()?;
                let (start, end) = range.retained_bounds();
                Some(
                    MemorySegment::new(
                        ProgramExpression::value(ProgramValue::pointer(range.base().clone())),
                        ProgramExpression::value(start.clone()),
                        ProgramExpression::value(end.clone()),
                    )
                    .with_element_width(range.element_width()),
                )
            }));
        }
    }
    let mut claims = if function_block.ensures().is_empty()
        && function_block.exceptional_ensures().is_empty()
    {
        vec![FunctionContractClaim::body_safety()]
    } else {
        let mut proposition_index = 0;
        let mut resource_index = 0;
        let mut claims = Vec::new();
        for (source_index, ensure) in function_block.ensures().iter().enumerate() {
            claims.push(match ensure.ensure() {
                Ensure::Proposition(_) => {
                    let claim =
                        FunctionContractClaim::ensure_proposition(source_index, proposition_index);
                    proposition_index += 1;
                    claim
                }
                Ensure::Resource(_) => {
                    let claim =
                        FunctionContractClaim::ensure_resource(source_index, resource_index);
                    resource_index += 1;
                    claim
                }
            });
        }
        for (source_index, _ensure) in function_block.exceptional_ensures().iter().enumerate() {
            claims.push(FunctionContractClaim::exceptional_ensure_proposition(
                source_index,
                source_index,
            ));
        }
        claims
    };
    // The hidden destination owner is returned just like an explicit owned
    // resource. Certify that transition from the body, even though its clause
    // is supplied by the frontend rather than written in the sidecar.
    if super::resource_lowering::construction_result_layout(parsed_function).is_some() {
        let resource_index = function_block
            .ensures()
            .iter()
            .filter(|clause| matches!(clause.ensure(), Ensure::Resource(_)))
            .count();
        claims.push(FunctionContractClaim::ensure_resource(
            function_block.ensures().len(),
            resource_index,
        ));
    }
    let recursion_measure = lowerer.function_recursion_measure(function_block, &context)?;
    Ok((
        requires,
        contract_requirement_sources,
        ensures,
        exceptional_ensures,
        mutable,
        claims,
        opaque_contract_supported,
        predicate_unfoldings,
        recursion_measure,
    ))
}

/// Each predicate `proposition` calls, directly or through the bodies of
/// the predicates it calls, with its body: once each, in first-call order.
fn reachable_predicate_bodies<'p>(
    proposition: &SyntaxProposition,
    predicates: &'p PredicateEnvironment,
) -> Vec<(&'p str, &'p SyntaxProposition)> {
    let mut seen = BTreeSet::new();
    let mut reached = Vec::new();
    let mut pending = BTreeSet::new();
    crate::surface::validation::collect_called_predicates(proposition, &mut pending);
    let mut queue = pending
        .into_iter()
        .collect::<std::collections::VecDeque<_>>();
    while let Some(name) = queue.pop_front() {
        if !seen.insert(name.clone()) {
            continue;
        }
        let Some(definition) = predicates.get(&name) else {
            continue;
        };
        let mut called = BTreeSet::new();
        crate::surface::validation::collect_called_predicates(definition.body(), &mut called);
        queue.extend(called);
        reached.push((definition.name(), definition.body()));
    }
    reached
}

/// Why a `requires` clause cannot be a function's entry assumption: it
/// states type evidence, which only a checked proof establishes.
fn unassumable_requirement(proposition: &SyntaxProposition) -> Option<String> {
    let mut pending = vec![proposition];
    while let Some(proposition) = pending.pop() {
        match proposition {
            SyntaxProposition::IsA { .. } => {
                return Some(format!(
                    "states `{}`, which a contract cannot assume: type evidence comes from a typed resource, a typed call's domain, or an allocation",
                    crate::surface::diagnostics::describe_click_proposition(proposition)
                ));
            }
            SyntaxProposition::And(left, right)
            | SyntaxProposition::Or(left, right)
            | SyntaxProposition::Implies(left, right) => {
                pending.push(right);
                pending.push(left);
            }
            SyntaxProposition::Not(body)
            | SyntaxProposition::ForAll { body, .. }
            | SyntaxProposition::Exists { body, .. }
            | SyntaxProposition::RangeAll { body, .. }
            | SyntaxProposition::RangeAny { body, .. } => pending.push(body),
            _ => {}
        }
    }
    None
}

fn proposition_supported_in_opaque_contract(proposition: &SyntaxProposition) -> bool {
    match proposition {
        SyntaxProposition::Value(_) => true,
        SyntaxProposition::Separate { .. }
        | SyntaxProposition::ResourceViewable { .. }
        | SyntaxProposition::Contains { .. }
        | SyntaxProposition::Loadable { .. }
        | SyntaxProposition::Defined { .. } => true,
        // Type evidence comes from a checked proof, not an assumed interface.
        SyntaxProposition::At { .. } | SyntaxProposition::IsA { .. } => false,
        SyntaxProposition::And(left, right)
        | SyntaxProposition::Or(left, right)
        | SyntaxProposition::Implies(left, right) => {
            proposition_supported_in_opaque_contract(left)
                && proposition_supported_in_opaque_contract(right)
        }
        SyntaxProposition::Not(body)
        | SyntaxProposition::ForAll { body, .. }
        | SyntaxProposition::Exists { body, .. }
        | SyntaxProposition::RangeAll { body, .. }
        | SyntaxProposition::RangeAny { body, .. } => {
            proposition_supported_in_opaque_contract(body)
        }
        SyntaxProposition::Comparison { .. } | SyntaxProposition::PredicateCall { .. } => true,
        SyntaxProposition::FloatClassification { .. } => true,
    }
}

/// Bind a typed frontend's loop clauses to the declarations live at each loop
/// head. Typed statements have declaration IDs but no C statement-site scope.
/// Carry the lexical scope through the one preorder walk used to number loops.
pub(crate) fn typed_loop_source_bindings(
    body: &ProgramStatement,
) -> BTreeMap<usize, syntax::CSourceBindings> {
    type Previous =
        imbl::OrdMap<crate::kernel::BindingName, Option<(usize, crate::kernel::BindingName)>>;

    fn visit(
        statement: &ProgramStatement,
        visible: &mut syntax::CSourceBindings,
        previous: &mut Previous,
        next_loop: &mut usize,
        result: &mut BTreeMap<usize, syntax::CSourceBindings>,
    ) {
        crate::instrumentation::record_deterministic_work(1);
        match statement {
            ProgramStatement::Seq(statements) => {
                for statement in statements.iter() {
                    visit(statement, visible, previous, next_loop, result);
                }
            }
            ProgramStatement::Declare { name, .. }
            | ProgramStatement::DeclareAggregate { name, .. } => {
                let binding = name.binding();
                if let Some(spelling) = binding.local_id().and_then(|id| id.spelling()) {
                    let earlier = visible.insert(spelling.to_owned(), (0, binding.clone()));
                    previous.insert(binding.clone(), earlier);
                }
            }
            ProgramStatement::EndAutomaticLifetimes { names, .. } => {
                for name in names {
                    let Some(spelling) = name.local_id().and_then(|id| id.spelling()) else {
                        continue;
                    };
                    if visible
                        .get(spelling)
                        .is_some_and(|(_, current)| current == name)
                    {
                        match previous.remove(name).flatten() {
                            Some(earlier) => {
                                visible.insert(spelling.to_owned(), earlier);
                            }
                            None => {
                                visible.remove(spelling);
                            }
                        }
                    }
                }
            }
            ProgramStatement::Loop { .. } => {
                let index = *next_loop;
                *next_loop += 1;
                result.insert(index, visible.clone());
                // A loop's test, body and update share a nested scope.
                let mut nested = visible.clone();
                let mut nested_previous = previous.clone();
                crate::kernel::for_each_numbered_child(statement, |child| {
                    visit(child, &mut nested, &mut nested_previous, next_loop, result);
                });
            }
            // Branches and handlers each start with the incoming bindings.
            _ => crate::kernel::for_each_numbered_child(statement, |child| {
                visit(
                    child,
                    &mut visible.clone(),
                    &mut previous.clone(),
                    next_loop,
                    result,
                );
            }),
        }
    }

    let mut result = BTreeMap::new();
    visit(
        body,
        &mut Default::default(),
        &mut Default::default(),
        &mut 0,
        &mut result,
    );
    result
}

#[cfg(test)]
mod typed_loop_binding_tests {
    use super::*;

    #[test]
    fn loop_heads_select_the_innermost_live_shadow_of_a_parameter() {
        let owner = crate::kernel::LocalFunctionId::new(None, "shadow".into());
        let parameter: crate::kernel::BindingName =
            crate::kernel::LocalBindingId::new(owner.clone(), true, 0, Some("bytes".into())).into();
        let outer: crate::kernel::BindingName =
            crate::kernel::LocalBindingId::new(owner.clone(), false, 1, Some("bytes".into()))
                .into();
        let inner: crate::kernel::BindingName =
            crate::kernel::LocalBindingId::new(owner, false, 2, Some("bytes".into())).into();
        let slice = ProgramType::UInt8.slice().ptr();
        let loop_body = || {
            crate::kernel::program_while(
                crate::kernel::program_expression::int32_literal(1),
                Vec::new(),
                ProgramStatement::Skip,
            )
        };
        let body = crate::kernel::program_seq(
            crate::kernel::program_declare(parameter.clone(), slice),
            crate::kernel::program_seq(
                crate::kernel::program_declare(outer.clone(), slice),
                crate::kernel::program_seq(
                    crate::kernel::program_while(
                        crate::kernel::program_expression::int32_literal(1),
                        Vec::new(),
                        crate::kernel::program_seq(
                            crate::kernel::program_declare(inner.clone(), slice),
                            loop_body(),
                        ),
                    ),
                    crate::kernel::program_seq(
                        ProgramStatement::EndAutomaticLifetimes {
                            names: vec![outer.clone()],
                            steps: Vec::new(),
                        },
                        loop_body(),
                    ),
                ),
            ),
        );
        let bindings = typed_loop_source_bindings(&body);
        assert_eq!(
            bindings[&0].get("bytes").map(|(_, name)| name),
            Some(&outer)
        );
        assert_eq!(
            bindings[&1].get("bytes").map(|(_, name)| name),
            Some(&inner)
        );
        assert_eq!(
            bindings[&2].get("bytes").map(|(_, name)| name),
            Some(&parameter)
        );
    }
}

/// Each loop invariant of `clauses`, by loop and item, elaborated where it
/// is written: at its loop's head, from the function's declarations and the
/// source names in scope there, with the loop's `iterations` bound
/// (`design/typed-surface.md`). With `only_loop`, just that loop's: a
/// lowering of one loop statement without nested loops reads no other, and
/// elaborating every bound clause there made each later loop pay for all the
/// loops before it.
fn elaborate_loop_invariants(
    clauses: &StructuralClauses,
    parsed_function: &crate::languages::interface::ImportedFunction,
    spec_definitions: SpecDefinitions<'_>,
    source_layout: Option<&SourceExecutionLayout>,
    only_loop: Option<usize>,
) -> Result<BTreeMap<(usize, usize), ElaboratedProofClause>, ClickError> {
    let mut elaborated = BTreeMap::new();
    let has_clause = match only_loop {
        Some(loop_index) => clauses.for_loop(loop_index).is_some(),
        None => clauses.any_loop(),
    };
    if !has_clause {
        return Ok(elaborated);
    }
    let built_layout;
    let typed_bindings = parsed_function
        .prelowered_kernel_function()
        .map(|function| typed_loop_source_bindings(function.body()));
    let layout = match (parsed_function.prelowered_kernel_function(), source_layout) {
        (Some(_), _) => None,
        (None, Some(layout)) => Some(layout),
        (None, None) => {
            built_layout = SourceExecutionLayout::for_function(parsed_function)?;
            Some(&built_layout)
        }
    };
    let loops = match only_loop {
        Some(loop_index) => BTreeSet::from([loop_index]),
        None => clauses
            .into_iter()
            .filter_map(|clause| match clause.region() {
                CodeRegion::Loop(loop_index) => Some(*loop_index),
                _ => None,
            })
            .collect::<BTreeSet<_>>(),
    };
    for loop_index in loops {
        let bindings = typed_bindings
            .as_ref()
            .and_then(|bindings| bindings.get(&loop_index))
            .or_else(|| {
                let layout = layout?;
                let head = layout
                    .execution_region_entry(CodeRegion::Loop(loop_index))
                    .ok()?;
                layout.site(head)?.source_bindings()
            });
        let context = SpecElaborationContext::for_loop_invariant(loop_index);
        let Some(clause) = clauses.for_loop(loop_index) else {
            continue;
        };
        for (item_index, item) in clause.items().iter().enumerate() {
            elaborated.insert(
                (loop_index, item_index),
                elaborate_proof_clause(
                    item.proposition(),
                    parsed_function,
                    bindings,
                    &context.integer_values,
                    &clause.algebraic_scope,
                    &Default::default(),
                    false,
                    None,
                    None,
                    spec_definitions,
                ),
            );
        }
    }
    Ok(elaborated)
}

/// Lowers each loop's `owns` and `views` clauses once for the function.
///
/// A loop declaration is the same contract shape as a callee's: the owned
/// memory is the loop's checked write footprint, and the declarations together
/// are the resource context its body executes with.
fn loop_resource_declarations(
    function_block: &FunctionBlock,
    parsed_function: &crate::languages::interface::ImportedFunction,
    resource_environment: &ResourceEnvironment,
    lowerer: &mut AnnotationLowerer<'_>,
    shared_layout: Option<&SourceExecutionLayout>,
) -> Result<BTreeMap<usize, LoopResourceDeclaration>, ClickError> {
    let mut declarations: BTreeMap<usize, LoopResourceDeclaration> = BTreeMap::new();
    let typed_bindings = parsed_function
        .prelowered_kernel_function()
        .map(|function| typed_loop_source_bindings(function.body()));
    let mut source_layout = shared_layout.cloned();
    for clause in function_block.structural_clauses() {
        let CodeRegion::Loop(loop_index) = clause.region() else {
            continue;
        };
        if clause.resources().is_empty() {
            continue;
        }
        if source_layout.is_none() && parsed_function.prelowered_kernel_function().is_none() {
            source_layout = Some(SourceExecutionLayout::for_function(parsed_function)?);
        }
        let bindings = typed_bindings
            .as_ref()
            .and_then(|bindings| bindings.get(loop_index))
            .or_else(|| {
                let layout = source_layout.as_ref()?;
                let head = layout
                    .execution_region_entry(CodeRegion::Loop(*loop_index))
                    .ok()?;
                layout.site(head)?.source_bindings()
            });
        let declaration = declarations.entry(*loop_index).or_default();
        let loop_start = declaration.specs.len();
        for resource in clause.resources() {
            if let ResourceClause::Conditional {
                condition,
                resource,
            } = resource
            {
                // The guard names the C locals in scope at the loop head, as
                // the loop's invariants do.
                let context = SpecElaborationContext::for_loop_invariant(*loop_index);
                let elaborated = elaborate_proof_clause(
                    condition,
                    parsed_function,
                    bindings,
                    &context.integer_values,
                    &Default::default(),
                    &Default::default(),
                    false,
                    None,
                    None,
                    lowerer.spec_definitions,
                );
                let guard = lowerer
                    .lower_elaborated_proof_clause(&elaborated, &context)
                    .map_err(ClickError::new)?;
                let start = declaration.specs.len();
                append_entry_resource_specs(
                    resource,
                    parsed_function.parameters(),
                    resource_environment,
                    &mut declaration.specs,
                )?;
                for spec in &mut declaration.specs[start..] {
                    *spec = spec.clone().with_guard(guard.clone());
                }
                continue;
            }
            let resource = &loop_resource_with_field_schema(resource, resource_environment)?;
            append_entry_resource_specs(
                resource,
                parsed_function.parameters(),
                resource_environment,
                &mut declaration.specs,
            )?;
        }
        if let Some(loop_bindings) = bindings {
            for spec in &mut declaration.specs[loop_start..] {
                *spec = spec.clone().with_resolved_bindings(&|name| {
                    loop_bindings
                        .get(name)
                        .map(|(_, binding)| binding.clone())
                        .filter(|binding| !binding.local_id().is_some_and(|id| id.is_parameter()))
                });
            }
        }
    }
    for declaration in declarations.values_mut() {
        for spec in &mut declaration.specs {
            *spec = spec
                .clone()
                .with_captured_entry_parameters(lowerer.entry_values.as_ref());
        }
    }
    Ok(declarations)
}

/// A loop binder's checked field schema, taken from the resource definition
/// it names.
///
/// Contract binders are given their schema when the file is checked, because
/// a contract clause is reached from the function block. A loop binder lives
/// inside a proof script and is reached only here, at the one place its
/// declaration is lowered.
pub(in crate::surface) fn loop_resource_with_field_schema(
    resource: &ResourceClause,
    resource_environment: &ResourceEnvironment,
) -> Result<ResourceClause, ClickError> {
    let ResourceClause::Named { binding, resource } = resource else {
        return Ok(resource.clone());
    };
    if binding.schema.is_some() {
        return Ok(ResourceClause::Named {
            binding: binding.clone(),
            resource: resource.clone(),
        });
    }
    let ResourceClause::Declared { name, .. } = resource.as_ref() else {
        return Err(ClickError::new(
            "named ownership requires a declared resource",
        ));
    };
    let schema = resource_environment
        .get(name)
        .and_then(ResourceDefinition::field_schema)
        .ok_or_else(|| {
            ClickError::new(format!(
                "loop binder `{}` names resource `{name}`, which has no checked fields",
                binding.name
            ))
        })?;
    Ok(ResourceClause::Named {
        binding: ResourceInstanceBinding {
            schema: Some(schema.clone()),
            ..binding.clone()
        },
        resource: resource.clone(),
    })
}

/// A loop's declared resources, lowered once for the enclosing function.
#[derive(Clone, Debug, Default)]
struct LoopResourceDeclaration {
    /// The loop's declarations as kernel resource specs, evaluated at loop
    /// entry to build the body's resource context and, from that same
    /// evaluation, the loop's checked whole-loop footprint.
    specs: Vec<ResourceSpec>,
}

/// The predicates a lowering that unfolds them is inside, and whether it
/// has unfolded any.
#[derive(Default)]
struct UnfoldingPredicates {
    active: BTreeSet<String>,
    unfolded: bool,
}

/// The entry environment and binder identity for a fresh lowering pass.
/// Supply the shared maps directly to avoid allocating temporary empty maps.
struct AnnotationInputs<'a> {
    local_types: Arc<BTreeMap<crate::kernel::BindingName, InterfaceType>>,
    spec_definitions: SpecDefinitions<'a>,
    entry_state: &'a ExecutionState,
    result_type: ProgramType,
    entry_values: Arc<ProgramValueBindings>,
    program_parameter_types: Arc<BTreeMap<String, ProgramType>>,
    click_parameter_types: Arc<BTreeMap<String, ClickType>>,
    aggregate_parameters: Arc<BTreeSet<String>>,
    quantifier_producer: crate::kernel::Producer,
}

impl<'a> AnnotationLowerer<'a> {
    fn new(inputs: AnnotationInputs<'a>) -> Self {
        Self {
            local_types: inputs.local_types,
            capture_referenced_names: None,
            source_bindings: None,
            structural_clauses: StructuralClauses::empty(),
            elaborated_loop_invariants: BTreeMap::new(),
            implicit_contract_mutable_segments: &[],
            loop_resources: BTreeMap::new(),
            inherits_resource_derived_frame: false,
            spec_definitions: inputs.spec_definitions,
            entry_state: inputs.entry_state,
            result_type: inputs.result_type,
            entry_values: inputs.entry_values,
            local_type_state: None,
            global_declarations: None,
            type_inference_failure: None,
            program_parameter_types: inputs.program_parameter_types,
            click_parameter_types: inputs.click_parameter_types,
            aggregate_parameters: inputs.aggregate_parameters,
            quantified_values: BinderMap::new(),
            algebraic_variables: BinderMap::new(),
            loop_index: 0,
            statement_index: 0,
            next_quantifier_variable: 0,
            binder_scope_depth: 0,
            quantifier_high_water: 0,
            quantifier_producer: inputs.quantifier_producer,
            branch_join_target: None,
            retained_states: None,
            reads_retired_instances: false,
            unfolding_predicates: None,
            denied: false,
            loop_records: None,
        }
    }
}

pub(in crate::surface) struct AnnotationLowerer<'a> {
    /// Local declarations shared by all clauses and loop annotations.
    local_types: Arc<BTreeMap<crate::kernel::BindingName, InterfaceType>>,
    capture_referenced_names: Option<Arc<BTreeSet<String>>>,
    source_bindings: Option<syntax::CSourceBindings>,
    structural_clauses: &'a StructuralClauses,
    /// Each loop invariant of `structural_clauses`, by loop and item, as it
    /// was elaborated where it is written (`elaborate_loop_invariants`).
    elaborated_loop_invariants: BTreeMap<(usize, usize), ElaboratedProofClause>,
    implicit_contract_mutable_segments: &'a [MemorySegment],
    /// Resources declared by each loop, keyed by loop index. A loop with a
    /// declaration has the shape of a callee contract: its body executes
    /// owning exactly these resources, and its write footprint is the memory
    /// they own rather than everything the function owns.
    loop_resources: BTreeMap<usize, LoopResourceDeclaration>,
    /// Whether this function's write footprint comes from its resources. A
    /// loop in such a function inherits that footprint, so an empty one is an
    /// inherited empty footprint rather than the absence of one.
    inherits_resource_derived_frame: bool,
    spec_definitions: SpecDefinitions<'a>,
    entry_state: &'a ExecutionState,
    result_type: ProgramType,
    entry_values: Arc<ProgramValueBindings>,
    /// Live declaration types for state-parametric branch facts; values remain symbolic.
    /// Each referenced name uses the state's existing index, without a body/history scan.
    local_type_state: Option<&'a ExecutionState>,
    /// The global and static objects the function declares, when this
    /// lowering context has the function (`Declarations`).
    global_declarations: Option<crate::languages::interface::GlobalDeclarations>,
    type_inference_failure: Option<String>,
    /// Declared C types of the function's parameters, where a function is
    /// in scope: a clause's range over a `size_t` parameter is a `size_t`
    /// range.
    program_parameter_types: Arc<BTreeMap<String, ProgramType>>,
    /// The declared types of a theorem's native parameters, by name.
    click_parameter_types: Arc<BTreeMap<String, ClickType>>,
    aggregate_parameters: Arc<BTreeSet<String>>,
    quantified_values: BinderMap<ProgramValue>,
    algebraic_variables: BinderMap<SpecAlgebraicExpression>,
    loop_index: usize,
    statement_index: usize,
    next_quantifier_variable: u64,
    /// How many binder-numbering scopes enclose the current lowering, and
    /// the highest level any of them reached: see `binder_scope`.
    binder_scope_depth: u32,
    quantifier_high_water: u64,
    /// The producer this lowering binds its variables as.
    quantifier_producer: crate::kernel::Producer,
    branch_join_target: Option<&'a ProgramPointRef>,
    /// The states a proof recorded at program points and marks, when the
    /// proposition is stated inside a proof.
    retained_states: Option<&'a RecordedStates>,
    /// Whether a bare `X.f` that the current state no longer holds reads the
    /// value `X` last held before this path retired it. Only fixed-state
    /// proof clauses (`elaborate_fixed_state_*`) set it: a proof term names
    /// a value regardless of fold, unfold or consumption. Contracts, loop
    /// invariants and branch interface facts keep held-only reads, so a
    /// callee can't certify a field of an instance it gave away.
    reads_retired_instances: bool,
    /// When set, every user predicate lowers to its definition's body,
    /// elaborated in the scope of its parameters and lowered with them bound
    /// to the call's arguments, recursively; the set holds the predicates
    /// being unfolded, so a recursive one is refused. A composite resource
    /// lowers its condition and facts this way, as its primitive definition.
    unfolding_predicates: Option<UnfoldingPredicates>,
    /// Whether the clause being lowered denies the part being lowered: an odd
    /// number of `not`s and `implies` premises enclose it, or a condition does.
    denied: bool,
    /// What a whole-function walk saw at each loop it lowered, in loop
    /// order, when a later annotation may lower one loop alone
    /// (`LoopAnnotation`).
    loop_records: Option<Vec<LoopLoweringRecord>>,
}

/// Debug builds only: `CLICK_DEBUG_CHECK_LOOP_ANNOTATIONS=1` checks every
/// `loop` tactic's annotation against a whole-function walk, for corpus
/// validation.
#[cfg(debug_assertions)]
pub(in crate::surface) fn loop_annotation_check_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| {
        std::env::var_os("CLICK_DEBUG_CHECK_LOOP_ANNOTATIONS").is_some_and(|value| value == "1")
    })
}

#[cfg(test)]
thread_local! {
    static ANNOTATION_WALKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts, in test builds, whole-function annotation walks made for `loop`
/// tactics.
fn count_annotation_walks(_walks: usize) {
    #[cfg(test)]
    ANNOTATION_WALKS.with(|count| count.set(count.get() + _walks));
}

/// The whole-function annotation walks `loop` tactics made on this thread.
#[cfg(test)]
pub(in crate::surface) fn loop_annotation_walks() -> usize {
    ANNOTATION_WALKS.with(std::cell::Cell::get)
}

/// What the lowering walk saw at one loop.
#[derive(Clone, Copy, Debug)]
struct LoopLoweringRecord {
    /// The statement counter at the loop's own node.
    statement_index: usize,
    /// Whether the loop is a `while` or `do` loop whose body holds no loop,
    /// so lowering its node alone lowers exactly that loop.
    lowered_alone: bool,
    /// The quantifier counter once the loop was lowered.
    quantifiers_after: u64,
    /// Whether the walk's scoped bindings were empty once the loop was
    /// lowered, so the next loop starts from none.
    bindings_empty_after: bool,
}

pub(in crate::surface) fn lower_integer_arithmetic_proposition(
    proposition: &SyntaxProposition,
    integer_values: &PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
) -> Result<Proposition, String> {
    check_integer_lowering_work(1)?;
    match proposition {
        SyntaxProposition::Comparison {
            left,
            operator,
            right,
        } => {
            let root = lower_surface_integer_comparison(left, *operator, right, integer_values)?;
            let condition = crate::kernel::StoredConditionTerm::from_root(root)
                .ok_or("an Integer comparison must produce a Boolean term")?;
            Ok(Proposition::condition_is(condition, true))
        }
        SyntaxProposition::Not(body) => Ok(Proposition::Not(Box::new(
            lower_integer_arithmetic_proposition(body, integer_values)?,
        ))),
        _ => Err("an Integer certificate requires a mathematical comparison".into()),
    }
}

/// The decimal spelling of an integer literal, negated or not.
fn integer_literal_spelling(expression: &SyntaxTerm) -> Option<String> {
    match expression {
        SyntaxTerm::IntegerLiteral(text) => Some(text.clone()),
        SyntaxTerm::Negate(inner) => match inner.as_ref() {
            SyntaxTerm::IntegerLiteral(text) => Some(format!("-{text}")),
            _ => None,
        },
        _ => None,
    }
}

/// The value of an integer constant built only from unsuffixed literals and
/// `+`, `-`, `*`, as a decimal spelling: `3 - 1` is `2`. Such a constant has
/// no type of its own, so a typed position takes it as a literal of that
/// type. `None` for anything else, or past `i128`.
fn integer_constant_spelling(expression: &SyntaxTerm) -> Option<String> {
    fn value(expression: &SyntaxTerm) -> Option<i128> {
        match expression {
            SyntaxTerm::IntegerLiteral(text) => text.parse().ok(),
            SyntaxTerm::Negate(inner) => value(inner)?.checked_neg(),
            SyntaxTerm::Add(left, right) => value(left)?.checked_add(value(right)?),
            SyntaxTerm::Subtract(left, right) => value(left)?.checked_sub(value(right)?),
            SyntaxTerm::Multiply(left, right) => value(left)?.checked_mul(value(right)?),
            _ => None,
        }
    }
    value(expression).map(|value| value.to_string())
}

/// Explicit compatibility result for remaining theorem and deferred-expression
/// consumers. Certificate comparisons use the common-root entry point below.
pub(in crate::surface) fn lower_contract_integer_to_spec(
    expression: &SyntaxTerm,
    integer_values: &PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
) -> Result<crate::kernel::SpecIntegerExpression, String> {
    let term = lower_surface_integer_term(expression, integer_values)?;
    let value = crate::kernel::KernelTermExport::default().integer(&term)?;
    Ok(crate::kernel::SpecIntegerExpression::Term(value.into()))
}

/// Lower one mathematical comparison directly from its typed common operands.
pub(in crate::surface) fn lower_surface_integer_comparison(
    left: &SyntaxTerm,
    operator: ComparisonOperator,
    right: &SyntaxTerm,
    integer_values: &PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
) -> Result<crate::kernel::KernelTerm, String> {
    let left = lower_surface_integer_term(left, integer_values)?;
    let right = lower_surface_integer_term(right, integer_values)?;
    check_integer_lowering_work(
        integer_kernel_root_work(&left).saturating_add(integer_kernel_root_work(&right)),
    )?;
    crate::kernel::KernelTerm::integer_comparison(
        integer_comparison_operator(operator)?,
        [left, right],
    )
    .map_err(str::to_owned)
}

fn integer_kernel_root_work(term: &crate::kernel::KernelTerm) -> usize {
    match term.node() {
        crate::kernel::KernelTermNode::IntegerLiteral(value) => value.bits() as usize + 1,
        _ => 1,
    }
}

/// Arithmetic step operands remain typed common roots.
/// Bindings are looked up by name; neither facts nor unrelated bindings are
/// traversed. Native condition storage is an explicit final output adapter.
pub(in crate::surface) fn lower_surface_integer_term(
    expression: &SyntaxTerm,
    integer_values: &PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
) -> Result<crate::kernel::KernelTerm, String> {
    fn lower(
        expression: &SyntaxTerm,
        integer_values: &PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
        locals: &PersistentBinderMap<crate::kernel::KernelTerm>,
        importer: &mut crate::kernel::KernelTermImport,
    ) -> Result<crate::kernel::KernelTerm, String> {
        use crate::kernel::{KernelIntegerOperator as Op, KernelTerm, SpecIntegerExpression};
        check_integer_lowering_work(1)?;
        if let Some(reduced) = lambdas::reduce_head(expression)? {
            return lower(&reduced, integer_values, locals, importer);
        }
        if let Some(id) = expression.generated_binder() {
            if let Some(value) = locals.get(&id) {
                return Ok(value.clone());
            }
            if let Some(SpecIntegerExpression::Term(term)) = integer_values.get(&id) {
                return Ok(importer.integer(term));
            }
            return Err(format!("`{id}` is not an Integer binding"));
        }
        match expression {
            SyntaxTerm::IntegerContext(value) => lower(value, integer_values, locals, importer),
            SyntaxTerm::IntegerLiteral(value) => {
                // A machine-sized decimal needs only a linear digit scan.
                // Keep the arbitrary-precision parser for the full syntax
                // and for values that do not fit in one word.
                if value.len() <= 20
                    && let Ok(word) = value.parse::<u64>()
                {
                    check_integer_lowering_work(value.len())?;
                    return Ok(KernelTerm::integer_literal(num_bigint::BigInt::from(word)));
                }
                check_integer_lowering_work(
                    value.len().saturating_mul(value.len().saturating_add(4)),
                )?;
                let value = value
                    .parse::<num_bigint::BigInt>()
                    .map_err(|_| format!("invalid Integer literal `{value}`"))?;
                Ok(KernelTerm::integer_literal(value))
            }
            SyntaxTerm::Binding(name) => {
                if let Some(value) = locals.get(name) {
                    check_integer_lowering_work(integer_kernel_root_work(value))?;
                    return Ok(value.clone());
                }
                let value = integer_values
                    .get(name)
                    .ok_or_else(|| format!("`{name}` is not an Integer binding"))?;
                let SpecIntegerExpression::Term(term) = value else {
                    return Err(
                        "machine-backed Integer bindings require fixed-state capture".into(),
                    );
                };
                check_integer_lowering_work(integer_root_work(term))?;
                Ok(importer.integer(term))
            }
            SyntaxTerm::Negate(inner) => {
                if let Some(literal) = integer_literal_spelling(expression) {
                    return lower(
                        &SyntaxTerm::IntegerLiteral(literal),
                        integer_values,
                        locals,
                        importer,
                    );
                }
                let value = lower(inner, integer_values, locals, importer)?;
                check_integer_lowering_work(integer_kernel_root_work(&value))?;
                KernelTerm::integer_operation(Op::Negate, vec![value]).map_err(Into::into)
            }
            SyntaxTerm::Add(left, right)
            | SyntaxTerm::Subtract(left, right)
            | SyntaxTerm::Multiply(left, right) => {
                let left = lower(left, integer_values, locals, importer)?;
                let right = lower(right, integer_values, locals, importer)?;
                let operator = match expression {
                    SyntaxTerm::Add(..) => Op::Add,
                    SyntaxTerm::Subtract(..) => Op::Subtract,
                    _ => Op::Multiply,
                };
                let work = if operator == Op::Multiply {
                    integer_kernel_root_work(&left).saturating_mul(integer_kernel_root_work(&right))
                } else {
                    integer_kernel_root_work(&left).saturating_add(integer_kernel_root_work(&right))
                };
                check_integer_lowering_work(work)?;
                KernelTerm::integer_operation(operator, vec![left, right]).map_err(Into::into)
            }
            SyntaxTerm::Let {
                name,
                click_type: Some(ClickType::Integer),
                value,
                body,
            } => {
                let value = lower(value, integer_values, locals, importer)?;
                lower(
                    body,
                    integer_values,
                    &locals.with_inserted(name.clone(), value),
                    importer,
                )
            }
            _ => Err("expected a specification-side Integer expression".into()),
        }
    }
    lower(
        expression,
        integer_values,
        &Default::default(),
        &mut Default::default(),
    )
}

#[derive(Clone, Copy)]
enum IntegerOperation {
    Add,
    Subtract,
    Multiply,
}

fn integer_root_work(term: &crate::kernel::SharedIntegerTerm) -> usize {
    term.as_constant().map_or(1, |value| {
        usize::try_from(value.bits())
            .unwrap_or(usize::MAX)
            .saturating_add(1)
    })
}

fn check_integer_lowering_work(work: usize) -> Result<(), String> {
    if crate::instrumentation::numeric_operation_work_exceeded(work.max(1)) {
        Err(
            "Integer lowering exceeded the numeric operation or active verification work budget"
                .into(),
        )
    } else {
        Ok(())
    }
}

fn lower_integer_operation(
    left: crate::kernel::SpecIntegerExpression,
    right: crate::kernel::SpecIntegerExpression,
    operation: IntegerOperation,
) -> Result<crate::kernel::SpecIntegerExpression, String> {
    use crate::kernel::{KernelIntegerOperator as Op, SpecIntegerExpression};
    let SpecIntegerExpression::Term(left) = left else {
        return Err("machine-backed Integer expressions are not yet certificate atoms".into());
    };
    let SpecIntegerExpression::Term(right) = right else {
        return Err("machine-backed Integer expressions are not yet certificate atoms".into());
    };
    let work = match operation {
        IntegerOperation::Multiply => {
            integer_root_work(&left).saturating_mul(integer_root_work(&right))
        }
        _ => integer_root_work(&left).saturating_add(integer_root_work(&right)),
    };
    check_integer_lowering_work(work)?;
    let operator = match operation {
        IntegerOperation::Add => Op::Add,
        IntegerOperation::Subtract => Op::Subtract,
        IntegerOperation::Multiply => Op::Multiply,
    };
    construct_integer_operation(operator, vec![left.into_shared(), right.into_shared()])
}

/// Ordinary specification arithmetic shares the certificate term constructor.
/// Deferred evaluation remains in SpecIntegerExpression until its operands
/// become values; this bridge neither evaluates them nor discharges obligations.
fn construct_integer_operation(
    operator: crate::kernel::KernelIntegerOperator,
    operands: Vec<crate::kernel::SharedIntegerTerm>,
) -> Result<crate::kernel::SpecIntegerExpression, String> {
    use crate::kernel::{KernelTerm, KernelTermExport, KernelTermImport, SpecIntegerExpression};
    let mut importer = KernelTermImport::default();
    let arguments = operands
        .iter()
        .map(|operand| importer.integer(operand))
        .collect();
    let term = KernelTerm::integer_operation(operator, arguments)?;
    let value = KernelTermExport::default().integer(&term)?;
    Ok(SpecIntegerExpression::Term(value.into()))
}

/// The context a state reference reads its operand in.
enum PointScope<'e> {
    /// A context of its own, or this one.
    At(std::borrow::Cow<'e, SpecElaborationContext>),
    /// The entry of the loop whose invariant reads it, which the kernel
    /// resolves.
    LoopEntry,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ResolvedProgramPoint {
    Current,
    FunctionEntry,
    LoopEntry(usize),
}

fn spec_argument_to_pure_term(
    argument: &crate::kernel::SpecPureFunctionArgument,
) -> Option<crate::kernel::PureFunctionArgument> {
    match argument {
        crate::kernel::SpecPureFunctionArgument::Integer(expression) => Some(
            crate::kernel::PureFunctionArgument::Integer(spec_integer_to_term(expression)?),
        ),
        crate::kernel::SpecPureFunctionArgument::Value(crate::kernel::SpecExpression::Value(
            value,
        )) => Some(value.pure_call_argument()),
        _ => None,
    }
}

fn spec_integer_to_term(
    expression: &crate::kernel::SpecIntegerExpression,
) -> Option<crate::kernel::SharedIntegerTerm> {
    match expression {
        crate::kernel::SpecIntegerExpression::Term(term) => Some(term.shared().clone()),
        crate::kernel::SpecIntegerExpression::PureFunctionApplication { call } => Some(
            crate::kernel::IntegerTerm::PureFunctionApplication(
                // An Integer application is one of a function declared at
                // `Integer`, as the expression's variant records.
                crate::kernel::SharedPureApplication::intern_declared(
                    call.name().to_owned(),
                    call.arguments()
                        .iter()
                        .map(spec_argument_to_pure_term)
                        .collect::<Option<Vec<_>>>()?,
                    crate::kernel::DeclaredResultType::declared(crate::kernel::KernelType::Integer),
                ),
            )
            .into(),
        ),
        _ => None,
    }
}

impl AnnotationLowerer<'_> {
    /// Attach the same checked loop clauses to compiler-lowered statements.
    fn lower_kernel_statement(
        &mut self,
        statement: &ProgramStatement,
        typed_loop_bindings: &BTreeMap<usize, syntax::CSourceBindings>,
    ) -> Result<ProgramStatement, ClickError> {
        Ok(match statement {
            ProgramStatement::Seq(statements) => {
                ProgramStatement::Seq(statements.try_map(|statement| {
                    self.lower_kernel_statement(statement, typed_loop_bindings)
                        .map(std::sync::Arc::new)
                })?)
            }
            ProgramStatement::If {
                condition,
                then_branch,
                else_branch,
            } => {
                self.next_statement_index();
                program_if(
                    condition.clone(),
                    self.lower_kernel_statement(then_branch, typed_loop_bindings)?,
                    self.lower_kernel_statement(else_branch, typed_loop_bindings)?,
                )
            }
            ProgramStatement::Loop {
                test: loop_test,
                update,
                invariant,
                invariant_checks,
                effect_checks,
                resource_specs,
                ranking_measures,
                structural_measure,
                backedge_target,
                natural_exit_target,
                body,
            } => {
                let test = loop_test.source_region();
                self.next_statement_index();
                let index = self.next_loop_index();
                let mut lowered_test = None;
                if let Some(test) = test
                    .as_ref()
                    .filter(|test| test.position == crate::kernel::LoopTestPosition::BeforeBody)
                {
                    lowered_test = Some(crate::kernel::LoopTestRegion {
                        statement: std::sync::Arc::new(
                            self.lower_kernel_statement(&test.statement, typed_loop_bindings)?,
                        ),
                        position: test.position,
                    });
                }
                let body = self.lower_kernel_statement(body, typed_loop_bindings)?;
                let update = update
                    .as_ref()
                    .map(|step| {
                        self.lower_kernel_statement(step, typed_loop_bindings)
                            .map(std::sync::Arc::new)
                    })
                    .transpose()?;
                if let Some(test) = test
                    .as_ref()
                    .filter(|test| test.position == crate::kernel::LoopTestPosition::AfterBody)
                {
                    lowered_test = Some(crate::kernel::LoopTestRegion {
                        statement: std::sync::Arc::new(
                            self.lower_kernel_statement(&test.statement, typed_loop_bindings)?,
                        ),
                        position: test.position,
                    });
                }
                let loop_bindings = typed_loop_bindings.get(&index);
                let previous_bindings = self.source_bindings.clone();
                if let Some(bindings) = loop_bindings {
                    self.source_bindings = Some(bindings.clone());
                }
                let lowered_clauses = (|| {
                    let (measures, structural) = self.loop_measure_clauses(index, loop_bindings)?;
                    if (!ranking_measures.is_empty() || structural_measure.is_some())
                        && (!measures.is_empty() || structural.is_some())
                    {
                        return Err(ClickError::new("duplicate typed-frontend loop measures"));
                    }
                    let mut checks = invariant_checks.clone();
                    checks.extend(self.loop_invariant_checks(index)?);
                    let mut effects = effect_checks.clone();
                    effects.extend(self.loop_frame_checks(index)?);
                    let mut resources = resource_specs.clone();
                    resources.extend(self.loop_resource_specs(index));
                    Ok((measures, structural, checks, effects, resources))
                })();
                self.source_bindings = previous_bindings;
                let (measures, structural, checks, effects, resources) = lowered_clauses?;
                ProgramStatement::Loop {
                    test: lowered_test.unwrap_or_else(|| loop_test.clone()),
                    update,
                    invariant: invariant.clone(),
                    invariant_checks: checks,
                    effect_checks: effects,
                    resource_specs: resources,
                    ranking_measures: if measures.is_empty() {
                        ranking_measures.clone()
                    } else {
                        measures
                    },
                    structural_measure: structural.or_else(|| structural_measure.clone()),
                    backedge_target: *backedge_target,
                    natural_exit_target: *natural_exit_target,
                    body: Box::new(body),
                }
            }
            ProgramStatement::TryCatchInt32 {
                try_body,
                binding,
                handler,
            } => {
                self.next_statement_index();
                crate::kernel::program_try_catch_int32(
                    self.lower_kernel_statement(try_body, typed_loop_bindings)?,
                    binding.clone(),
                    self.lower_kernel_statement(handler, typed_loop_bindings)?,
                )
            }
            ProgramStatement::UnwindCleanup { body, cleanup } => {
                self.next_statement_index();
                let body = self.lower_kernel_statement(body, typed_loop_bindings)?;
                let cleanup = self.lower_kernel_statement(cleanup, typed_loop_bindings)?;
                // The point where the exception continues after the cleanup
                // is numbered as the layout numbers it.
                self.next_statement_index();
                crate::kernel::program_unwind_cleanup(body, cleanup)
            }
            _ => {
                self.next_statement_index();
                statement.clone()
            }
        })
    }

    fn lower_statement(
        &mut self,
        statement: &syntax::CStatement,
        control_targets: &BTreeMap<String, (crate::kernel::ControlTargetId, usize)>,
    ) -> Result<ProgramStatement, ClickError> {
        let previous = self.source_bindings.clone();
        if let Some(bindings) = statement
            .site()
            .and_then(syntax::CSite::get)
            .and_then(|site| site.source_bindings())
        {
            self.source_bindings = Some(bindings.clone());
        }
        let lowered = self.lower_statement_in_scope(statement, control_targets);
        self.source_bindings = previous;
        lowered
    }

    fn lower_statement_in_scope(
        &mut self,
        statement: &syntax::CStatement,
        control_targets: &BTreeMap<String, (crate::kernel::ControlTargetId, usize)>,
    ) -> Result<ProgramStatement, ClickError> {
        Ok(match statement {
            syntax::CStatement::Seq(first, second) => program_seq(
                self.lower_statement(first, control_targets)?,
                self.lower_statement(second, control_targets)?,
            ),
            syntax::CStatement::While {
                test,
                condition,
                body,
                ..
            }
            | syntax::CStatement::DoWhile {
                test,
                condition,
                body,
                ..
            } => {
                let statement_index = self.next_statement_index();
                let loop_index = self.next_loop_index();
                self.begin_loop_record(statement_index, loop_index);
                let post_test = matches!(statement, syntax::CStatement::DoWhile { .. });
                let mut lowered_test = if !post_test {
                    test.as_ref()
                        .map(|test| self.lower_statement(test, control_targets))
                        .transpose()?
                } else {
                    None
                };
                let lowered_body = self.lower_statement(body, control_targets)?;
                if post_test {
                    lowered_test = test
                        .as_ref()
                        .map(|test| self.lower_statement(test, control_targets))
                        .transpose()?;
                }
                let invariant_checks = self.loop_invariant_checks(loop_index)?;
                let effect_checks = self.loop_frame_checks(loop_index)?;
                let resource_specs = self.loop_resource_specs(loop_index);
                let (ranking_measures, structural_measure) = self.loop_measure_clauses(
                    loop_index,
                    statement
                        .site()
                        .and_then(syntax::CSite::get)
                        .and_then(|site| site.source_bindings()),
                )?;
                self.end_loop_record(loop_index, true);
                if matches!(statement, syntax::CStatement::DoWhile { .. }) {
                    program_do_while_with_invariant_and_effect_checks(
                        condition.to_kernel_expression(),
                        invariant_checks,
                        effect_checks,
                        lowered_body,
                    )
                    .with_optional_loop_test(
                        lowered_test,
                        crate::kernel::LoopTestPosition::AfterBody,
                    )
                    .with_loop_resource_specs(resource_specs)
                    .with_loop_ranking_measures(ranking_measures)
                    .with_loop_structural_measure(structural_measure)
                } else {
                    program_while_with_invariant_and_effect_checks(
                        condition.to_kernel_expression(),
                        Vec::new(),
                        invariant_checks,
                        effect_checks,
                        lowered_body,
                    )
                    .with_optional_loop_test(
                        lowered_test,
                        crate::kernel::LoopTestPosition::BeforeBody,
                    )
                    .with_loop_resource_specs(resource_specs)
                    .with_loop_ranking_measures(ranking_measures)
                    .with_loop_structural_measure(structural_measure)
                }
            }
            syntax::CStatement::For {
                test,
                initializer,
                condition,
                step,
                body,
                ..
            } => {
                let lowered_initializer = self.lower_statement(initializer, control_targets)?;
                let statement_index = self.next_statement_index();
                let loop_index = self.next_loop_index();
                self.begin_loop_record(statement_index, loop_index);
                let lowered_test = test
                    .as_ref()
                    .map(|test| self.lower_statement(test, control_targets))
                    .transpose()?;
                let lowered_body = self.lower_statement(body, control_targets)?;
                let lowered_step = self.lower_statement(step, control_targets)?;
                let invariant_checks = self.loop_invariant_checks(loop_index)?;
                let effect_checks = self.loop_frame_checks(loop_index)?;
                let resource_specs = self.loop_resource_specs(loop_index);
                let (ranking_measures, structural_measure) = self.loop_measure_clauses(
                    loop_index,
                    statement
                        .site()
                        .and_then(syntax::CSite::get)
                        .and_then(|site| site.source_bindings()),
                )?;
                self.end_loop_record(loop_index, false);
                program_seq(
                    lowered_initializer,
                    program_while_with_invariant_and_effect_checks(
                        condition.to_kernel_expression(),
                        Vec::new(),
                        invariant_checks,
                        effect_checks,
                        lowered_body,
                    )
                    .with_loop_update(lowered_step)
                    .with_optional_loop_test(
                        lowered_test,
                        crate::kernel::LoopTestPosition::BeforeBody,
                    )
                    .with_loop_resource_specs(resource_specs)
                    .with_loop_ranking_measures(ranking_measures)
                    .with_loop_structural_measure(structural_measure),
                )
            }
            syntax::CStatement::If {
                condition,
                then_branch,
                else_branch,
                ..
            } => {
                self.next_statement_index();
                program_if(
                    condition.to_kernel_expression(),
                    self.lower_statement(then_branch, control_targets)?,
                    self.lower_statement(else_branch, control_targets)?,
                )
            }
            statement => {
                self.next_statement_index();
                statement.to_kernel_statement_with_control_targets(control_targets)
            }
        })
    }

    fn next_statement_index(&mut self) -> usize {
        let index = self.statement_index;
        self.statement_index += 1;
        index
    }

    /// The loop's declared resources as kernel specs. An empty list means the
    /// loop declared none and inherits the function's own resource context.
    fn loop_resource_specs(&self, loop_index: usize) -> Vec<ResourceSpec> {
        self.loop_resources
            .get(&loop_index)
            .map(|declaration| declaration.specs.clone())
            .unwrap_or_default()
    }

    fn next_loop_index(&mut self) -> usize {
        let index = self.loop_index;
        self.loop_index += 1;
        index
    }

    fn begin_loop_record(&mut self, statement_index: usize, loop_index: usize) {
        if let Some(records) = &mut self.loop_records {
            debug_assert_eq!(records.len(), loop_index);
            records.push(LoopLoweringRecord {
                statement_index,
                lowered_alone: false,
                quantifiers_after: 0,
                bindings_empty_after: false,
            });
        }
    }

    /// Completes loop `loop_index`'s record once it is lowered; `whole` says
    /// whether its own node is all a lowering of it alone has to visit.
    fn end_loop_record(&mut self, loop_index: usize, whole: bool) {
        let nested = self.loop_index != loop_index + 1;
        let quantifiers_after = self.next_quantifier_variable;
        let bindings_empty_after =
            self.quantified_values.is_empty() && self.algebraic_variables.is_empty();
        if let Some(record) = self
            .loop_records
            .as_mut()
            .and_then(|records| records.get_mut(loop_index))
        {
            record.lowered_alone = whole && !nested;
            record.quantifiers_after = quantifiers_after;
            record.bindings_empty_after = bindings_empty_after;
        }
    }

    /// The loop's declared `decreases` components, in source order.
    ///
    /// The measure travels on the loop head so the back-edge invariant
    /// bundle, the verified loop rule, and the whole-function termination
    /// pass all read the one declared clause rather than agreeing by
    /// coincidence.
    fn loop_ranking_measures(
        &mut self,
        loop_index: usize,
        source_bindings: Option<&syntax::CSourceBindings>,
    ) -> Result<Option<LoopMeasureClauses>, ClickError> {
        let mut measures: Option<LoopMeasureClauses> = None;
        let clauses = self
            .structural_clauses
            .for_loop(loop_index)
            .into_iter()
            .cloned()
            .collect::<Vec<_>>();
        for clause in &clauses {
            if clause.decreases().is_none() {
                continue;
            }
            let declared =
                match crate::surface::verification::loop_structural_measure_binder(clause) {
                    Some(binder) => LoopMeasureClauses::Structural(binder),
                    None => LoopMeasureClauses::Ranking(self.loop_ranking_components(
                        loop_index,
                        clause,
                        source_bindings,
                    )?),
                };
            match &measures {
                Some(existing) if existing != &declared => {
                    return Err(ClickError::new(format!(
                        "loop {loop_index} has conflicting `decreases` measures"
                    )));
                }
                _ => measures = Some(declared),
            }
        }
        Ok(measures)
    }

    /// One loop's `decreases` components as the loop head carries them.
    ///
    /// A component that reads as a current-state C expression stays one, so
    /// every measure that verifies today lowers to exactly the object it
    /// lowered to before. Anything else is lowered as a loop invariant's
    /// expression is, in the loop-invariant elaboration context: locals stay
    /// C fragments and memory stays `SpecPoint::Current`, so the result
    /// names no state and the kernel is the one that picks the two states to
    /// evaluate it at.
    fn loop_ranking_components(
        &mut self,
        loop_index: usize,
        clause: &StructuralClause,
        source_bindings: Option<&syntax::CSourceBindings>,
    ) -> Result<Vec<crate::kernel::RankingComponent>, ClickError> {
        // The measure is read at the loop head: its names are declared by
        // the head's bindings, as the loop's invariants' are.
        let saved = source_bindings.map(|bindings| self.source_bindings.replace(bindings.clone()));
        let components = self.loop_ranking_components_at_head(loop_index, clause, source_bindings);
        if let Some(saved) = saved {
            self.source_bindings = saved;
        }
        components
    }

    fn loop_ranking_components_at_head(
        &mut self,
        loop_index: usize,
        clause: &StructuralClause,
        source_bindings: Option<&syntax::CSourceBindings>,
    ) -> Result<Vec<crate::kernel::RankingComponent>, ClickError> {
        let Some(measure) = clause.decreases() else {
            return Ok(Vec::new());
        };
        let mut components = Vec::with_capacity(measure.components().len());
        for (component_index, expression) in measure.components().iter().enumerate() {
            let original_expression = expression;
            let resolved = if let Some(bindings) = source_bindings {
                let substitutions = contract_expression_referenced_names(expression)
                    .into_iter()
                    .filter_map(|name| {
                        let (_, binding) = bindings.get(&name)?;
                        Some((
                            name,
                            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                                binding.clone(),
                            )),
                        ))
                    })
                    .collect::<BTreeMap<_, _>>();
                Some(
                    substitute_contract_expression(expression, &substitutions)
                        .map_err(ClickError::new)?,
                )
            } else {
                None
            };
            let expression = resolved.as_ref().unwrap_or(expression);
            // A component that names a proof-local binder was resolved to the
            // value the binder stands for. It is no longer a C expression
            // over this loop's state, so it is lowered as a pure component and
            // named by its written spelling, which is what the termination
            // plan reads from the same clause.
            let written = measure.rewritten_component_source(component_index);
            // A measure is one expression the kernel reads at the iteration's
            // entry state and again at the back-edge state, and ranks the two
            // values against each other. A component that names a state of
            // its own reads the same state twice, so its two values are equal
            // and it can never decrease: `decreases old(m)` used to lower and
            // then leave the back edge permanently open, and a loop-entry
            // `at(...)` reported only that a measure "could not be
            // evaluated". Refuse it here, where the declaration is still
            // readable and the reason can be stated.
            if let Some(fixed) = fixed_measure_state(expression) {
                return Err(ClickError::new(format!(
                    "loop {loop_index} `decreases` component `{}` names the fixed state `{}`; a \
                     termination measure must be a function of the current state alone, because \
                     the kernel evaluates the one declared component at the iteration's entry and \
                     again at the back edge and requires the second value to be smaller. Write the \
                     measure over current values, and use an invariant to relate them to an \
                     earlier state.",
                    crate::surface::verification::termination_measure_source(expression),
                    fixed.spelling()
                ))
                .with_proof_refusal(crate::surface::ProofRefusal::Contract));
            }
            if written.is_none()
                && let Ok(program_expression) = resource_argument_to_program_expression(expression)
            {
                components.push(crate::kernel::RankingComponent::ProgramExpression(
                    program_expression,
                ));
                continue;
            }
            let source = crate::surface::verification::termination_measure_source(
                written.unwrap_or(original_expression),
            );
            let context = SpecElaborationContext::for_loop_invariant(loop_index);
            // A `Nat` measure ranks by its Integer image: `to_integer` is the
            // kernel's checked observation of a structural natural, so the
            // two members are the Integer ones over that image and its
            // nonnegativity is the conversion's own law. Any other algebraic
            // value has no order the ranking members can compare.
            if let Some(ClickType::Algebraic(value_type)) =
                self.contract_expression_click_type(expression, &TypingEnvironment::of(&context))
            {
                if value_type.name() != "Nat" || !value_type.arguments().is_empty() {
                    return Err(ClickError::new(format!(
                        "loop {loop_index} `decreases` component `{source}` has type `{}`, which \
                         has no order a termination measure can rank; a component must be an \
                         int32, unsigned, `Integer`, or `Nat` expression. To rank a loop by the \
                         structure it walks, name its resource binder (`decreases c;`) or a \
                         function of the binder's model into `Integer` or `Nat`",
                        value_type.name()
                    ))
                    .with_proof_refusal(crate::surface::ProofRefusal::Contract));
                }
                let observed = SyntaxTerm::Call {
                    name: "to_integer".to_string(),
                    arguments: vec![expression.clone()].into(),
                };
                let lowered = self
                    .lower_written_integer_term(&observed, &context)
                    .map_err(|message| {
                        ClickError::new(format!(
                            "loop {loop_index} `decreases` component `{source}`: {message}"
                        ))
                        .with_proof_refusal(crate::surface::ProofRefusal::Contract)
                    })?;
                components.push(crate::kernel::RankingComponent::PureInteger {
                    source,
                    expression: lowered,
                });
                continue;
            }
            // A measure whose declared type is `Integer` is lowered in the
            // Integer carrier, by the same rule that picks the carrier for an
            // invariant's operand. Its two obligations are the same two, built
            // over `Integer`.
            if self.contract_expression_is_integer(expression, &TypingEnvironment::of(&context)) {
                let lowered = self
                    .lower_written_integer_term(expression, &context)
                    .map_err(|message| {
                        ClickError::new(format!(
                            "loop {loop_index} `decreases` component `{source}`: {message}"
                        ))
                        .with_proof_refusal(crate::surface::ProofRefusal::Contract)
                    })?;
                components.push(crate::kernel::RankingComponent::PureInteger {
                    source,
                    expression: lowered,
                });
                continue;
            }
            let lowered = self
                .lower_written_native_term(expression, &context)
                .map_err(|message| {
                    ClickError::new(format!(
                        "loop {loop_index} `decreases` component `{source}`: {message}"
                    ))
                    .with_proof_refusal(crate::surface::ProofRefusal::Contract)
                })?;
            components.push(crate::kernel::RankingComponent::Pure {
                source,
                expression: lowered,
            });
        }
        Ok(components)
    }

    /// The function's declared `decreases` measure as its contract interface
    /// carries it, or `None` when the clause is one of the two measures the
    /// termination checker resolves by itself.
    ///
    /// `decreases n` for a C int32 parameter `n`, and a structural resource
    /// measure, keep naming exactly what they named before: those clauses are read by
    /// `program_function_termination_plans` and analysed by the checker, and nothing
    /// about them reaches the interface. Anything else is a pure expression,
    /// lowered here the way a `requires` is, in this same function-contract
    /// context, so it names no state of its own and the kernel is the one
    /// that picks the two states to read it at.
    fn function_recursion_measure(
        &mut self,
        function_block: &FunctionBlock,
        context: &SpecElaborationContext,
    ) -> Result<Vec<crate::kernel::RankingComponent>, ClickError> {
        let components = match function_block.decreases() {
            Some(FunctionDecrease::Numeric(expression)) => std::slice::from_ref(expression),
            Some(FunctionDecrease::Lexicographic(components)) => components.as_slice(),
            _ => return Ok(Vec::new()),
        };
        components
            .iter()
            .map(|expression| {
                self.function_recursion_component(function_block, expression, context)
            })
            .collect()
    }

    /// One component of a function-level expression measure, lowered as a
    /// loop component is.
    fn function_recursion_component(
        &mut self,
        function_block: &FunctionBlock,
        expression: &SyntaxTerm,
        context: &SpecElaborationContext,
    ) -> Result<crate::kernel::RankingComponent, ClickError> {
        let name = function_block.signature().name();
        // The kernel reads the one declared measure at the function's entry
        // and again at each recursive call, and requires the second value to
        // be smaller. A component that names a state of its own reads one
        // state twice, so it can never decrease -- the same rule the loop
        // slot states, for the same reason.
        if let Some(fixed) = fixed_measure_state(expression) {
            return Err(ClickError::new(format!(
                "function-level `decreases` component `{}` in `{name}` names the fixed state `{}`; \
                 a termination measure must be a function of the current state alone, because the \
                 kernel evaluates the one declared component at the function's entry and again at \
                 each recursive call and requires the second value to be smaller. Write the \
                 measure over current values, and use a `requires` clause to relate them to an \
                 earlier state.",
                crate::surface::verification::termination_measure_source(expression),
                fixed.spelling()
            ))
            .with_proof_refusal(crate::surface::ProofRefusal::Contract));
        }
        // The carrier is chosen exactly as the loop slot chooses it: an
        // `Integer`-typed measure lowers into the Integer carrier and owes the
        // same two obligations there.
        if self.contract_expression_is_integer(expression, &TypingEnvironment::of(context)) {
            let lowered = self
                .lower_written_integer_term(expression, context)
                .map_err(|message| {
                    ClickError::new(format!(
                        "function-level `decreases` component `{}` in `{name}`: {message}",
                        crate::surface::verification::termination_measure_source(expression)
                    ))
                    .with_proof_refusal(crate::surface::ProofRefusal::Contract)
                })?;
            return Ok(crate::kernel::RankingComponent::PureInteger {
                source: crate::surface::verification::termination_measure_source(expression),
                expression: lowered,
            });
        }
        let lowered = self
            .lower_written_native_term(expression, context)
            .map_err(|message| {
                ClickError::new(format!(
                    "function-level `decreases` component `{}` in `{name}`: {message}",
                    crate::surface::verification::termination_measure_source(expression)
                ))
                .with_proof_refusal(crate::surface::ProofRefusal::Contract)
            })?;
        Ok(crate::kernel::RankingComponent::Pure {
            source: crate::surface::verification::termination_measure_source(expression),
            expression: lowered,
        })
    }

    /// The loop head's declared measure, split into the two clauses the
    /// kernel loop statement carries.
    fn loop_measure_clauses(
        &mut self,
        loop_index: usize,
        source_bindings: Option<&syntax::CSourceBindings>,
    ) -> Result<(Vec<crate::kernel::RankingComponent>, Option<String>), ClickError> {
        Ok(
            match self.loop_ranking_measures(loop_index, source_bindings)? {
                Some(LoopMeasureClauses::Ranking(components)) => (components, None),
                Some(LoopMeasureClauses::Structural(binder)) => (Vec::new(), Some(binder)),
                None => (Vec::new(), None),
            },
        )
    }

    fn loop_invariant_checks(
        &mut self,
        loop_index: usize,
    ) -> Result<Vec<LoopInvariantCheck>, ClickError> {
        let Some(structural) = self.structural_clauses.for_loop(loop_index) else {
            return Ok(Vec::new());
        };
        let mut context = SpecElaborationContext::for_loop_invariant(loop_index);
        context.algebraic_values = structural.algebraic_scope.clone();
        structural
            .items()
            .iter()
            .enumerate()
            .map(|(item_index, item)| {
                // Every invariant was elaborated where it is written before
                // the function was lowered (`elaborate_loop_invariants`).
                let clause = self
                    .elaborated_loop_invariants
                    .get(&(loop_index, item_index))
                    .cloned()
                    .ok_or_else(|| {
                        ClickError::new(format!(
                            "loop {loop_index} {} was not elaborated before lowering",
                            item.title(item_index)
                        ))
                        .with_kind(ClickErrorKind::Internal)
                    })?;
                Ok(LoopInvariantCheck::new(
                    self.lower_elaborated_proof_clause(&clause, &context)
                        .map_err(|message| {
                            ClickError::new(format!(
                                "loop {loop_index} {}: {message}",
                                item.title(item_index)
                            ))
                            .with_proof_refusal(crate::surface::ProofRefusal::Contract)
                        })?,
                    Some(format!(
                        "loop {loop_index} {} entry",
                        item.title(item_index)
                    )),
                    Some(format!(
                        "loop {loop_index} {} preservation",
                        item.title(item_index)
                    )),
                ))
            })
            .collect()
    }

    // Keep recursive connective dispatch separate from large leaf/binder temporaries.
    // Inlining the helpers would put those temporaries back on every nesting level.
    #[inline(never)]
    /// Lower a proposition through Surface: elaborate it, then lower the
    /// Surface form (`design/typed-surface.md`).
    /// Lower a proposition written in Syntax: elaborate the whole clause,
    /// binder bodies included, then lower the Surface, so no part of the
    /// clause is elaborated inside its lowering (`design/typed-surface.md`).
    /// Runs one lowering as a binder-numbering scope. Binder numbers are
    /// levels: a nested scope hands its level back when it ends, so sibling
    /// scopes reuse identities they never share and one written term lowers
    /// to one term at the same depth. The outermost scope, a whole clause,
    /// instead ends at the highest level it reached, so the next clause
    /// lowered by this context binds above every identity this one used.
    fn binder_scope<T>(&mut self, lower: impl FnOnce(&mut Self) -> T) -> T {
        let level = self.next_quantifier_variable;
        self.binder_scope_depth += 1;
        let lowered = lower(self);
        self.binder_scope_depth -= 1;
        self.quantifier_high_water = self
            .quantifier_high_water
            .max(self.next_quantifier_variable);
        self.next_quantifier_variable = if self.binder_scope_depth == 0 {
            self.quantifier_high_water
        } else {
            level
        };
        lowered
    }

    fn click_proposition_to_spec_proposition(
        &mut self,
        proposition: &SyntaxProposition,
        environment: &SpecElaborationContext,
    ) -> Result<SpecProposition, String> {
        self.binder_scope(|lowerer| {
            lowerer.click_proposition_to_spec_proposition_at_level(proposition, environment)
        })
    }

    fn click_proposition_to_spec_proposition_at_level(
        &mut self,
        proposition: &SyntaxProposition,
        environment: &SpecElaborationContext,
    ) -> Result<SpecProposition, String> {
        // The clause is elaborated from declarations and the Click names the
        // context binds, never from the values lowering bound to its names.
        let declarations = self.declarations();
        let scope = declared_scope::DeclaredScope::of_context(
            &declarations,
            environment,
            self.retained_states,
        );
        let surface = self.with_elaborator(|elaborator| {
            elaborator.elaborate_clause(proposition, &TypingEnvironment::in_scope(&scope))
        });
        // Debug builds, while lowering still answers typing queries from the
        // lowering context: the declarations' elaboration refines the
        // lowering context's (`SurfaceProposition::refines`).
        #[cfg(debug_assertions)]
        crate::instrumentation::uncharged_debug_check(|| {
            let here = self
                .elaborator()
                .elaborate_clause(proposition, &TypingEnvironment::of(environment));
            assert!(
                surface.refines(&here),
                "clause `{proposition:?}` elaborates from its declarations to what does not refine its lowering-context elaboration\n declared: {surface:?}\n     here: {here:?}"
            );
        });
        self.lower_surface_proposition(&surface, environment)
    }

    /// `forall` or `exists` over `name` at `click_type`, its body elaborated
    /// where `name` has that type; the kernel binder carries `display_name`.
    /// Binder numbering is a de Bruijn level: whatever this lowering binds,
    /// it hands the level back, so one written term lowers to one term
    /// wherever it occurs at the same depth.
    pub(super) fn lower_surface_quantifier(
        &mut self,
        quantifier: crate::surface::typed_surface::Quantifier,
        name: &SurfaceBinder,
        display_name: &crate::kernel::BindingName,
        click_type: &ClickType,
        body: &SurfaceProposition,
        environment: &SpecElaborationContext,
    ) -> Result<SpecProposition, String> {
        self.binder_scope(|lowerer| {
            lowerer.lower_surface_quantifier_at_level(
                quantifier,
                name,
                display_name,
                click_type,
                body,
                environment,
            )
        })
    }

    #[inline(never)]
    fn lower_surface_quantifier_at_level(
        &mut self,
        quantifier: crate::surface::typed_surface::Quantifier,
        name: &SurfaceBinder,
        display_name: &crate::kernel::BindingName,
        click_type: &ClickType,
        body: &SurfaceProposition,
        environment: &SpecElaborationContext,
    ) -> Result<SpecProposition, String> {
        let all = quantifier == crate::surface::typed_surface::Quantifier::All;
        let name_ = display_name.clone();
        let variable = allocate_quantifier_variable(
            &mut self.next_quantifier_variable,
            self.quantifier_producer,
        )?;
        let mut body_environment = environment.under_lexical_binding();
        body_environment.shadow(name);
        if *click_type == ClickType::Integer {
            body_environment.integer_values.insert(
                name.clone(),
                crate::kernel::SpecIntegerExpression::Term(
                    crate::kernel::IntegerTerm::var(variable).into(),
                ),
            );
            #[cfg(test)]
            typing_environment::check_declared_binder(name, click_type, &body_environment);
            let body = Box::new(self.lower_surface_proposition(body, &body_environment)?);
            return Ok(if all {
                SpecProposition::ForAllInteger {
                    name: name_,
                    variable,
                    body,
                }
            } else {
                SpecProposition::ExistsInteger {
                    name: name_,
                    variable,
                    body,
                }
            });
        }
        if let ClickType::Algebraic(application) = click_type {
            let algebraic_type = self.resolve_algebraic_type(application)?;
            body_environment.algebraic_values.insert(
                name.clone(),
                SpecAlgebraicExpression {
                    algebraic_type: algebraic_type.clone(),
                    node: SpecAlgebraicExpressionNode::Variable(variable),
                },
            );
            #[cfg(test)]
            typing_environment::check_declared_binder(name, click_type, &body_environment);
            let body = Box::new(self.lower_surface_proposition(body, &body_environment)?);
            return Ok(if all {
                SpecProposition::ForAllAlgebraic {
                    name: name_,
                    variable,
                    algebraic_type,
                    body,
                }
            } else {
                SpecProposition::ExistsAlgebraic {
                    name: name_,
                    variable,
                    algebraic_type,
                    body,
                }
            });
        }
        let program_type = click_type
            .interface_type()
            .ok_or("only C quantifier binders are currently supported")?
            .to_kernel_type();
        let value = match program_type {
            ProgramType::Parameter(parameter) if parameter.has_abstract_size() => {
                crate::surface::program_parameter_variable(parameter.algebraic_type(), variable)
            }
            program_type
                if crate::kernel::MachineIntegerType::from_program_type(program_type).is_some() =>
            {
                crate::kernel::MachineIntegerType::from_program_type(program_type)
                    .expect("machine integer")
                    .symbolic_value(variable)
            }
            program_type if program_type.is_thin_pointer() => {
                if matches!(
                    program_type,
                    ProgramType::Pointer(interned!(ProgramType::Function(_)))
                ) {
                    ProgramValue::typed_pointer(Address::symbolic_function(variable), program_type)
                } else {
                    ProgramValue::typed_pointer(Address::symbolic(variable), program_type)
                }
            }
            _ => {
                return Err("only machine-integer and pointer binders are supported".to_string());
            }
        };
        body_environment
            .values
            .insert(name.clone(), SpecExpression::value(value.clone()).into());
        let previous = self.quantified_values.insert(name.clone(), value);
        #[cfg(test)]
        typing_environment::check_declared_binder(name, click_type, &body_environment);
        let body = self.lower_surface_proposition(body, &body_environment);
        match previous {
            Some(value) => {
                self.quantified_values.insert(name.clone(), value);
            }
            None => {
                self.quantified_values.remove(name);
            }
        }
        let body = Box::new(body?);
        if let ProgramType::Parameter(parameter) = program_type {
            let algebraic_type = parameter.algebraic_type();
            return Ok(if all {
                SpecProposition::ForAllAlgebraic {
                    name: name_,
                    variable,
                    algebraic_type,
                    body,
                }
            } else {
                SpecProposition::ExistsAlgebraic {
                    name: name_,
                    variable,
                    algebraic_type,
                    body,
                }
            });
        }
        let integer_type = crate::kernel::MachineIntegerType::from_program_type(program_type);
        Ok(
            match (all, program_type == ProgramType::Int32, integer_type) {
                (true, true, _) => SpecProposition::ForAllInt32 {
                    name: name_,
                    variable,
                    written_range: false,
                    body,
                },
                (false, true, _) => SpecProposition::ExistsInt32 {
                    name: name_,
                    variable,
                    body,
                },
                (true, false, Some(integer_type)) => SpecProposition::ForAllMachineInteger {
                    name: name_,
                    variable,
                    integer_type,
                    written_range: false,
                    body,
                },
                (false, false, Some(integer_type)) => SpecProposition::ExistsMachineInteger {
                    name: name_,
                    variable,
                    integer_type,
                    body,
                },
                (true, false, None) => SpecProposition::ForAllPointer {
                    name: name_,
                    variable,
                    program_type,
                    body,
                },
                (false, false, None) => SpecProposition::ExistsPointer {
                    name: name_,
                    variable,
                    program_type,
                    body,
                },
            },
        )
    }

    /// A range over `item` between the lowered `start` and `end`: for all
    /// (`all`) or some item in the range, the body holds. The item has
    /// `item_type`, the type elaboration gives it from the endpoints.
    #[allow(clippy::too_many_arguments)]
    /// Binder numbering is a de Bruijn level: whatever this lowering binds,
    /// it hands the level back, so one written term lowers to one term
    /// wherever it occurs at the same depth.
    pub(super) fn lower_range_binder(
        &mut self,
        all: bool,
        item: &SurfaceBinder,
        item_type: ProgramType,
        start: SpecExpression,
        end: SpecExpression,
        body: &SurfaceProposition,
        environment: &SpecElaborationContext,
    ) -> Result<SpecProposition, String> {
        self.binder_scope(|lowerer| {
            lowerer.lower_range_binder_at_level(all, item, item_type, start, end, body, environment)
        })
    }

    fn lower_range_binder_at_level(
        &mut self,
        all: bool,
        item: &SurfaceBinder,
        item_type: ProgramType,
        start: SpecExpression,
        end: SpecExpression,
        body: &SurfaceProposition,
        environment: &SpecElaborationContext,
    ) -> Result<SpecProposition, String> {
        let display_item = item.kernel_name();
        let variable = allocate_quantifier_variable(
            &mut self.next_quantifier_variable,
            self.quantifier_producer,
        )?;
        let integer_type = crate::kernel::MachineIntegerType::from_program_type(item_type)
            .ok_or("a range's item is a machine integer")?;
        let wide = integer_type != crate::kernel::MachineIntegerType::Int32;
        let item_carrier = integer_type.symbolic_value(variable);
        let item_value = SpecExpression::value(item_carrier.clone());
        let mut body_environment = environment.under_lexical_binding();
        body_environment.shadow(item);
        body_environment
            .values
            .insert(item.clone(), item_value.clone().into());
        let previous = self.quantified_values.insert(item.clone(), item_carrier);
        let body = self.lower_surface_proposition(body, &body_environment);
        match previous {
            Some(value) => {
                self.quantified_values.insert(item.clone(), value);
            }
            None => {
                self.quantified_values.remove(item);
            }
        }
        let body = body?;
        let range = spec_range_membership_proposition(start, item_value, end);
        Ok(if all {
            let body = Box::new(SpecProposition::Implies(Box::new(range), Box::new(body)));
            if wide {
                SpecProposition::ForAllMachineInteger {
                    name: display_item.clone(),
                    variable,
                    integer_type,
                    written_range: true,
                    body,
                }
            } else {
                SpecProposition::ForAllInt32 {
                    name: display_item.clone(),
                    variable,
                    written_range: true,
                    body,
                }
            }
        } else {
            let body = Box::new(SpecProposition::And(Box::new(range), Box::new(body)));
            if wide {
                SpecProposition::ExistsMachineInteger {
                    name: display_item.clone(),
                    variable,
                    integer_type,
                    body,
                }
            } else {
                SpecProposition::ExistsInt32 {
                    name: display_item.clone(),
                    variable,
                    body,
                }
            }
        })
    }

    /// Apply an elaborated user predicate whose parameters are C values: an
    /// array argument at its point,
    /// cast to the parameter's element pointer when viewed, and a value
    /// argument converted to its parameter's type.
    pub(super) fn lower_user_predicate(
        &mut self,
        definition: &PredicateDefinition,
        arguments: &[crate::surface::SurfaceArgument],
        environment: &SpecElaborationContext,
    ) -> Result<SpecProposition, String> {
        if self.unfolding_predicates.is_some() {
            let scope = predicate_scope::PredicateScope::new(definition.parameters());
            let body = self
                .elaborator()
                .elaborate_clause(definition.body(), &TypingEnvironment::in_scope(&scope));
            return self.lower_inlined_predicate(definition, arguments, &body, environment);
        }
        let whole_state = self
            .spec_definitions
            .predicate_reads_whole_state(definition.name());
        let mut lowered_arguments = Vec::with_capacity(arguments.len());
        for (parameter, argument) in definition.parameters().iter().zip(arguments) {
            lowered_arguments.push(match argument {
                crate::surface::SurfaceArgument::ArrayRef { array, view } => {
                    let array_ref = self.lower_surface_array_ref(array, environment)?;
                    let pointer = match view.map(ProgramType::ptr) {
                        Some(pointer_type) => {
                            SpecExpression::Cast(Box::new(array_ref.pointer), pointer_type)
                        }
                        None => array_ref.pointer,
                    };
                    SpecPredicateArgument::ArrayRef {
                        point: array_ref.point,
                        pointer,
                        whole_state,
                    }
                }
                crate::surface::SurfaceArgument::Native(term) => {
                    let conversion = pure_function_parameter_conversion(parameter);
                    // An untyped pointer carries no state its callee reads in.
                    if matches!(
                        conversion,
                        Some((_, crate::kernel::IntegerCastMode::PointerCoercion))
                    ) {
                        environment.refuse_unplaced_read(Some(parameter.name()))?;
                    }
                    let value = self.lower_surface_native(term, environment)?;
                    SpecPredicateArgument::Value(match conversion {
                        Some((target, crate::kernel::IntegerCastMode::PointerCoercion)) => {
                            SpecExpression::PointerCoercion(Box::new(value), target)
                        }
                        Some((target, _)) => SpecExpression::Cast(Box::new(value), target),
                        None => value,
                    })
                }
                _ => unreachable!("a user predicate elaborates only array and native arguments"),
            });
        }
        // Surface predicate definitions cannot observe the population ledger.
        // Count arguments are values evaluated in the caller's environment.
        Ok(SpecProposition::Predicate {
            resource_state_dependent: false,
            resource_snapshot: None,
            name: definition.name().to_string(),
            arguments: lowered_arguments,
        })
    }

    /// Lower an elaborated inlined predicate: its body, elaborated in the parameters' scope, lowered where the
    /// parameters are bound to their arguments and nothing else is.
    pub(super) fn lower_inlined_predicate(
        &mut self,
        definition: &PredicateDefinition,
        arguments: &[crate::surface::SurfaceArgument],
        body: &crate::surface::SurfaceProposition,
        environment: &SpecElaborationContext,
    ) -> Result<SpecProposition, String> {
        let mut predicate_environment = if self.unfolding_predicates.is_some() {
            environment.state_only()
        } else {
            SpecElaborationContext::with_current_point(environment.current_point.clone())
        };
        predicate_environment.hides_declarations = true;
        predicate_environment.arrays_at_different_states = environment.arrays_at_different_states;
        for (parameter, argument) in definition.parameters().iter().zip(arguments) {
            let name = parameter.name().to_string();
            match argument {
                crate::surface::SurfaceArgument::Integer(term) => {
                    let value = self.lower_surface_integer(term, environment)?;
                    predicate_environment.integer_values.insert(name, value);
                }
                crate::surface::SurfaceArgument::Algebraic(term) => {
                    let value = self.lower_surface_algebraic(term, environment)?;
                    predicate_environment.algebraic_values.insert(name, value);
                }
                // An array viewed as the parameter's own elements is bound
                // as the call applies it: its pointer cast to theirs.
                crate::surface::SurfaceArgument::ArrayRef { array, view } => {
                    let mut array_ref = self.lower_surface_array_ref(array, environment)?;
                    if let Some(view) = view {
                        array_ref.pointer =
                            SpecExpression::Cast(Box::new(array_ref.pointer), view.ptr());
                        array_ref.element_type = *view;
                    } else if matches!(array_ref.pointer, SpecExpression::PointerOffset { .. }) {
                        array_ref.pointer = SpecExpression::Cast(
                            Box::new(array_ref.pointer),
                            array_ref.element_type.ptr(),
                        );
                    }
                    // A bare read of the parameter is the array's pointer.
                    predicate_environment
                        .values
                        .insert(name.clone(), array_ref.pointer.clone().into());
                    predicate_environment.array_refs.insert(name, array_ref);
                }
                crate::surface::SurfaceArgument::Native(term) => {
                    let value = self.lower_surface_native(term, environment)?;
                    predicate_environment.values.insert(
                        name,
                        match pure_function_parameter_conversion(parameter) {
                            Some((target, crate::kernel::IntegerCastMode::PointerCoercion)) => {
                                SpecExpression::PointerCoercion(Box::new(value), target)
                            }
                            Some((target, _)) => SpecExpression::Cast(Box::new(value), target),
                            None => value,
                        }
                        .into(),
                    );
                }
                crate::surface::SurfaceArgument::NullPointer => {
                    unreachable!("predicate pointer arguments elaborate as native values")
                }
            }
        }
        let unfolding = self.unfolding_predicates.is_some();
        if let Some(unfolding) = self.unfolding_predicates.as_mut() {
            if !unfolding.active.insert(definition.name().to_string()) {
                return Err(format!(
                    "recursive unfold of predicate `{}`",
                    definition.name()
                ));
            }
            unfolding.unfolded = true;
        }
        // Debug builds: the body elaborated from the declared parameters
        // refines its elaboration from the values lowering bound them to.
        #[cfg(debug_assertions)]
        crate::instrumentation::uncharged_debug_check(|| {
            let here = self.elaborator().elaborate_clause(
                definition.body(),
                &TypingEnvironment::of(&predicate_environment),
            );
            assert!(
                body.refines(&here),
                "predicate `{}`'s body elaborates from its parameters to what does not refine its lowering-context elaboration\n declared: {body:?}\n     here: {here:?}",
                definition.name()
            );
        });
        let lowered = self.lower_surface_proposition(body, &predicate_environment);
        if unfolding && let Some(unfolding) = self.unfolding_predicates.as_mut() {
            unfolding.active.remove(definition.name());
        }
        lowered
    }

    /// The value a fixed state gives one resource field.
    ///
    /// Only an explicit `at(...)` state fixes one. That state names a
    /// state, so a field the instance does not hold there is an error: no
    /// other reading exists.
    ///
    /// `old(...)` is not a named state but the function entry, and a binder's
    /// entry field always has a symbolic reading of its own -- the kernel's
    /// entry projection, which the caller emits when this answers `None`.
    /// Reading it out of whatever state this lowering was handed instead made
    /// `old(name.field)` in a loop invariant mean the generation that state
    /// held, so a proof that unfolded and refolded the binder before the loop
    /// changed what `old(...)` meant, and the frontier and contract
    /// certification lowered the same invariant two ways.
    /// The instance a point-scoped `at(point, name.field)` names: the one
    /// `name` named in the proof scope at the point. One lookup in the
    /// point's recorded scope; a name not in it is refused.
    /// The instance `access.owner` named in the proof scope at the point of
    /// `at(point, ..)`, if it named one there: one lookup in the point's
    /// recorded scope. A name that named another resource there is refused.
    fn point_scope_binding(
        &self,
        access: &ResourceFieldAccess,
        environment: &SpecElaborationContext,
    ) -> Option<Result<crate::kernel::InstanceId, String>> {
        let point = environment.call_result_point.as_ref()?;
        let (identity, resource) = self.retained_states?.scope_name_at(point, &access.owner)?;
        Some(if *resource == access.resource_name {
            Ok(*identity)
        } else {
            Err(format!(
                "`{}` names a `{resource}` instance at `{}`, not a `{}` instance",
                access.owner,
                crate::surface::diagnostics::describe_program_point_selector(point),
                access.resource_name
            ))
        })
    }

    fn point_scoped_instance(
        &self,
        access: &ResourceFieldAccess,
        environment: &SpecElaborationContext,
    ) -> Result<crate::kernel::InstanceId, String> {
        let owner = &access.owner;
        let Some(point) = environment.call_result_point.as_ref() else {
            return Err(format!(
                "the resource instance `{owner}` is out of scope here: `at(point, name.field)` reads a name whose block has ended only at a point the proof recorded inside that block"
            ));
        };
        let point_text = crate::surface::diagnostics::describe_program_point_selector(point);
        match self
            .retained_states
            .and_then(|states| states.scope_name_at(point, owner))
        {
            Some((identity, resource)) if *resource == access.resource_name => Ok(*identity),
            Some((_, resource)) => Err(format!(
                "`{owner}` names a `{resource}` instance at `{point_text}`, not the `{}` instance it named where its block ended",
                access.resource_name
            )),
            None => Err(format!(
                "the resource instance `{owner}` is not in scope at `{point_text}`: `at(point, name.field)` reads a name whose block has ended only at a point inside that block"
            )),
        }
    }

    fn fixed_resource_field(
        &self,
        access: &ResourceFieldAccess,
        environment: &SpecElaborationContext,
    ) -> Result<Option<AlgebraicValue>, String> {
        // Every field access reaches here, whichever of the three lowering
        // paths it takes, and here both halves of `c.rank` are in hand: the
        // reader's own name for the instance, and the kernel identity the
        // fresh field variables were registered under. One insert per access,
        // so that a refusal downstream can spell a model-field variable
        // instead of printing it (`crate::kernel::model_fields`).
        if let crate::surface::PointScope::Shadowed(depth) = access.point_scope {
            return self.shadowed_resource_field(depth, access).map(Some);
        }
        let identity = match access.point_scope {
            crate::surface::PointScope::Shadowed(_) => unreachable!("read above"),
            crate::surface::PointScope::Lexical => access.identity,
            crate::surface::PointScope::PointThenLexical => {
                match self.point_scope_binding(access, environment) {
                    Some(binding) => binding?.into(),
                    None => access.identity,
                }
            }
            crate::surface::PointScope::PointOnly => {
                self.point_scoped_instance(access, environment)?.into()
            }
        };
        if let Some(state) = environment.reference_state.as_ref() {
            let value = if access.field_index == crate::kernel::ResourceFieldProjection::WITNESS {
                state
                    .resource_witness(identity, &access.children, &access.field)
                    .cloned()
                    .map(AlgebraicValue::Program)
            } else {
                let (instance, index) = self.point_resource_field(
                    state,
                    environment.call_result_point.as_ref(),
                    identity,
                    access,
                )?;
                crate::kernel::record_transport_field(instance, index);
                instance
                    .fields()
                    .get(index)
                    .map(crate::kernel::ResourceFieldValue::into_native)
            };
            return value.map(Some).ok_or_else(|| {
                format!(
                    "resource instance `{}` is not owned at this state",
                    access.owner
                )
            });
        }
        Ok(self.retired_bare_resource_field(identity, access, environment))
    }

    pub(super) fn shadowed_resource(
        &self,
        depth: u32,
        owner: &str,
    ) -> Result<&crate::kernel::ResourceInstance, String> {
        let Some(states) = self.retained_states else {
            return Err(format!(
                "`shadowed({depth}, {owner})` reads a proof's scope, so it is written only in a proof"
            ));
        };
        let instance = states
            .scope_names()
            .shadowed(depth, owner)
            .map_err(|gap| match gap {
                crate::surface::ShadowedGap::TooDeep { bound } => format!(
                    "`{owner}` has been bound to a new value only {bound} time(s) here; `shadowed({depth}, {owner})` needs {depth}"
                ),
                crate::surface::ShadowedGap::Zero => {
                    format!("`shadowed(0, {owner})` is `{owner}` itself")
                }
            })?;
        Ok(instance)
    }

    /// `shadowed(k, X).f`: the field of the instance value `X` named before
    /// its `k`-th latest binding on this path. Two keyed lookups in the
    /// path's proof scope; the term depends only on that scope, never on
    /// facts.
    fn shadowed_resource_field(
        &self,
        depth: u32,
        access: &ResourceFieldAccess,
    ) -> Result<AlgebraicValue, String> {
        let owner = &access.owner;
        let instance = self.shadowed_resource(depth, owner)?;
        if instance.name() != access.resource_name {
            return Err(format!(
                "`shadowed({depth}, {owner})` is a `{}` instance, not a `{}` instance",
                instance.name(),
                access.resource_name
            ));
        }
        if !access.children.is_empty()
            || access.field_index == crate::kernel::ResourceFieldProjection::WITNESS
        {
            return Err(format!(
                "`shadowed({depth}, {owner})` is read by one of its own fields"
            ));
        }
        crate::kernel::record_transport_field(instance, access.field_index);
        instance
            .fields()
            .get(access.field_index)
            .map(crate::kernel::ResourceFieldValue::into_native)
            .ok_or_else(|| {
                format!(
                    "`shadowed({depth}, {owner})` has no field `{}`",
                    access.field
                )
            })
    }

    /// The value a bare `X.f` in a fixed-state proof clause reads when the
    /// current state no longer holds `X` but this path retired it: the value
    /// `X` last held. Otherwise `None`, and the read stays the held-only
    /// projection. One held lookup and one retired lookup; the term depends
    /// only on which instances the state holds or retired, never on facts.
    fn retired_bare_resource_field(
        &self,
        identity: crate::kernel::InstanceRef,
        access: &ResourceFieldAccess,
        environment: &SpecElaborationContext,
    ) -> Option<AlgebraicValue> {
        if !self.reads_retired_instances
            || environment.at_function_entry
            || access.point_scope != crate::surface::PointScope::Lexical
            || !access.children.is_empty()
            || access.field_index == crate::kernel::ResourceFieldProjection::WITNESS
        {
            return None;
        }
        let current = self.local_type_state?;
        let projected_name = access.projected_name();
        if current
            .projected_resource_field(
                identity,
                &access.children,
                access.field_index,
                projected_name.as_deref(),
            )
            .is_some()
        {
            return None;
        }
        let instance = current.retired_resource_instance(identity)?;
        crate::kernel::record_transport_field(instance, access.field_index);
        instance
            .fields()
            .get(access.field_index)
            .map(crate::kernel::ResourceFieldValue::into_native)
    }

    /// The instance and field index `at(point, name.field)` reads in the
    /// point's recorded state `state`: the instance the state holds; else,
    /// where the instance was retired at or before the point, the value it
    /// last held; else, where it was introduced at the point's program point
    /// after the state was recorded, its current value. Otherwise it did not
    /// exist yet at the point, and the refusal names where it was introduced.
    /// Each case is one lookup.
    fn point_resource_field<'s>(
        &'s self,
        state: &'s ExecutionState,
        point: Option<&ProgramPointSelector>,
        identity: crate::kernel::InstanceRef,
        access: &ResourceFieldAccess,
    ) -> Result<(&'s crate::kernel::ResourceInstance, usize), String> {
        let projected_name = access.projected_name();
        if let Some(found) = state.projected_resource_field(
            identity,
            &access.children,
            access.field_index,
            projected_name.as_deref(),
        ) {
            return Ok(found);
        }
        let field_index = |instance: &crate::kernel::ResourceInstance| {
            if access.children.is_empty() {
                return Some(access.field_index);
            }
            let field = access
                .children
                .iter()
                .map(String::as_str)
                .chain(std::iter::once(access.field.as_str()))
                .collect::<Vec<_>>()
                .join(".");
            instance
                .schema()
                .fields()
                .iter()
                .position(|(name, _)| *name == field)
        };
        let not_held = || {
            format!(
                "resource instance `{}` is not owned at this state",
                access.owner
            )
        };
        if !access.children.is_empty() {
            return Err(not_held());
        }
        let instance = self.unheld_point_instance(state, point, identity, &access.owner)?;
        field_index(instance)
            .map(|index| (instance, index))
            .ok_or_else(not_held)
    }

    /// The instance `identity` a proof term reads at a point whose recorded
    /// state `state` does not hold it: where it was retired at or before the
    /// point, the value it last held; else, where it was introduced at the
    /// point's program point after the state was recorded (by a loop head,
    /// a join, refinement or a contract entry; a call's instance exists only
    /// after the call), its current value.
    /// Otherwise it did not exist yet at the point, and the refusal names
    /// where it was introduced. Each case is one lookup.
    fn unheld_point_instance<'s>(
        &'s self,
        state: &'s ExecutionState,
        point: Option<&ProgramPointSelector>,
        identity: crate::kernel::InstanceRef,
        name: &str,
    ) -> Result<&'s crate::kernel::ResourceInstance, String> {
        let current =
            match crate::surface::unheld_point_instance(state, self.local_type_state, identity) {
                Ok(instance) => return Ok(instance),
                Err(crate::surface::PointInstanceGap::NotOwned) => {
                    return Err(format!(
                        "resource instance `{name}` is not owned at this state"
                    ));
                }
                Err(crate::surface::PointInstanceGap::NotYet(current)) => current,
            };
        let point = point.map_or_else(
            || "this point".to_string(),
            |point| {
                format!(
                    "`{}`",
                    crate::surface::diagnostics::describe_program_point_selector(point)
                )
            },
        );
        Err(
            match self
                .retained_states
                .and_then(|states| states.introduced_instance_point(current, self.local_type_state))
            {
                Some(selector) => format!(
                    "`{name}` did not exist yet at {point}; it was introduced at `{}`",
                    crate::surface::diagnostics::describe_program_point_selector(&selector)
                ),
                None => format!("`{name}` did not exist yet at {point}; it was introduced later"),
            },
        )
    }

    fn contract_expression_is_integer(
        &self,
        expression: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> bool {
        self.elaborator()
            .contract_expression_is_integer(expression, typing)
    }

    /// Infer the result kind needed when choosing between the C and Integer
    /// lowering paths.  Surface validation already checks algebraic match
    /// arms against their datatype schema, but the fixed-state lowerer does
    /// not retain that result type in the syntax tree.  Recover it here so a
    /// match whose arms return an Integer binding is still recognized when
    /// the other comparison operand is an untyped numeral.
    fn contract_expression_click_type(
        &self,
        expression: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ClickType> {
        self.elaborator()
            .contract_expression_click_type(expression, typing)
    }

    /// The Integer resource field `access` reads: its fixed value where the
    /// context fixes one, and its projection otherwise.
    pub(super) fn integer_resource_field_to_spec(
        &mut self,
        access: &ResourceFieldAccess,
        environment: &SpecElaborationContext,
    ) -> Result<crate::kernel::SpecIntegerExpression, String> {
        if access.click_type != Some(ClickType::Integer) {
            return Err("expected an Integer resource field".into());
        }
        if let Some(value) = self.fixed_resource_field(access, environment)? {
            let AlgebraicValue::Integer(value) = value else {
                return Err("resource field type mismatch".into());
            };
            return Ok(crate::kernel::SpecIntegerExpression::Term(value.into()));
        }
        Ok(crate::kernel::SpecIntegerExpression::ResourceField(
            crate::kernel::ResourceFieldProjection {
                identity: access.identity,
                children: access.children.clone(),
                field_name: access.projected_name(),
                field_index: access.field_index,
                at_entry: environment.at_function_entry,
            },
        ))
    }

    /// The field at `offset_bytes` from `pointer`, the lowered base of a
    /// field read through a state reference or `result`, read as the front
    /// end's `lowered` read says: an array field is its address, any other
    /// a load of the field's cell.
    pub(super) fn program_point_field_read(
        &mut self,
        pointer: SpecExpression,
        lowered: &ProgramExpression,
        offset_bytes: crate::kernel::LayoutOffset,
        point: SpecPoint,
        environment: &SpecElaborationContext,
    ) -> Result<SpecExpression, String> {
        let pointer = if offset_bytes == crate::kernel::LayoutOffset::Bytes(0) {
            pointer
        } else {
            SpecExpression::PointerOffset {
                pointer: Box::new(pointer),
                elements: Box::new(layout_offset_elements(offset_bytes)),
                byte_width: 1,
            }
        };
        match lowered {
            ProgramExpression::TypedLoad {
                value_type: ProgramType::Array(element, _),
                ..
            } => Ok(SpecExpression::PointerCoercion(
                Box::new(pointer),
                element.get().ptr(),
            )),
            ProgramExpression::TypedLoad { value_type, .. } => Ok(SpecExpression::MemoryLoad {
                point,
                pointer: Box::new(pointer),
                value_type: *value_type,
                exact: false,
            }),
            ProgramExpression::Load(pointer_expression) => Ok(SpecExpression::MemoryLoad {
                point,
                pointer: Box::new(pointer),
                value_type: self.known_pointee_type(pointer_expression, environment)?,
                exact: false,
            }),
            _ => Ok(pointer),
        }
    }

    /// `count(R(arguments))` of the declared resource `name`, each argument
    /// lowered or `None` for a wildcard: the population's count here, in a
    /// recorded state the environment reads, or at the function entry.
    pub(super) fn lower_resource_count(
        &mut self,
        name: &str,
        arguments: Vec<Option<SpecExpression>>,
        environment: &SpecElaborationContext,
    ) -> Result<SpecExpression, String> {
        let count = SpecExpression::CountedResourceCount {
            name: name.to_string(),
            arguments,
        };
        // `at(point, count(R))` is the population's count in that
        // recorded state, which holds its own ledger and authority.
        // It is read there, as a field or instance under `at` is.
        if let Some(state) = environment.reference_state.as_ref() {
            let path = crate::kernel::evaluate_speprogram_expression_path(
                state,
                &count,
                None,
                &crate::kernel::PureFactContext::new(),
            )?;
            if !path.obligations.is_empty() {
                return Err("`count(...)` at a recorded state must not owe obligations".to_string());
            }
            return Ok(SpecExpression::value(path.value));
        }
        // A count named at the function entry is the entry's
        // population, which the kernel evaluates at the entry state.
        Ok(if environment.at_function_entry {
            SpecExpression::LoopEntryState(Box::new(count))
        } else {
            count
        })
    }

    /// A resource's scalar field read as a native value: its fixed value
    /// where the field is fixed here, or the projection of the instance.
    pub(super) fn lower_native_resource_field(
        &mut self,
        access: &crate::surface::ResourceFieldAccess,
        environment: &SpecElaborationContext,
    ) -> Result<SpecExpression, String> {
        let Some(ClickType::Program(interface_type)) = &access.click_type else {
            return Err("expected a scalar resource field".into());
        };
        if let Some(value) = self.fixed_resource_field(access, environment)? {
            let AlgebraicValue::Program(value) = value else {
                return Err("resource field type mismatch".into());
            };
            return Ok(SpecExpression::value(value));
        }
        Ok(SpecExpression::ResourceField {
            projection: crate::kernel::ResourceFieldProjection {
                identity: access.identity,
                children: access.children.clone(),
                field_name: access.projected_name(),
                field_index: access.field_index,
                at_entry: environment.at_function_entry,
            },
            program_type: interface_type.to_kernel_type(),
        })
    }

    /// Binder numbering is a de Bruijn level: whatever this lowering binds,
    /// it hands the level back, so one written term lowers to one term
    /// wherever it occurs at the same depth.
    /// A written C-valued term, elaborated from declarations and the names
    /// `environment` binds and lowered from its Surface form, as a clause is.
    fn lower_written_native_term(
        &mut self,
        expression: &SyntaxTerm,
        environment: &SpecElaborationContext,
    ) -> Result<SpecExpression, String> {
        let declarations = self.declarations();
        let scope = declared_scope::DeclaredScope::of_context(
            &declarations,
            environment,
            self.retained_states,
        );
        let typing = TypingEnvironment::in_scope(&scope);
        let surface = self.with_elaborator(|elaborator| {
            elaborator
                .program_operand(expression, &typing)
                .ok_or_else(|| elaborator.no_c_value_refusal(expression, &typing))
        })?;
        self.lower_surface_native(&surface, environment)
    }

    /// A written Integer term, elaborated and lowered from its Surface form.
    fn lower_written_integer_term(
        &mut self,
        expression: &SyntaxTerm,
        environment: &SpecElaborationContext,
    ) -> Result<crate::kernel::SpecIntegerExpression, String> {
        let declarations = self.declarations();
        let scope = declared_scope::DeclaredScope::of_context(
            &declarations,
            environment,
            self.retained_states,
        );
        let typing = TypingEnvironment::in_scope(&scope);
        let surface = self.with_elaborator(|elaborator| {
            elaborator.integer_surface_term(expression.clone(), &typing)
        });
        self.lower_surface_integer(&surface, environment)
    }

    /// A written algebraic term, elaborated and lowered from its Surface form.
    fn lower_written_algebraic_term(
        &mut self,
        expression: &SyntaxTerm,
        environment: &SpecElaborationContext,
    ) -> Result<SpecAlgebraicExpression, String> {
        let declarations = self.declarations();
        let scope = declared_scope::DeclaredScope::of_context(
            &declarations,
            environment,
            self.retained_states,
        );
        let typing = TypingEnvironment::in_scope(&scope);
        let surface = self.with_elaborator(|elaborator| {
            elaborator.algebraic_surface_term(expression.clone(), &typing)
        });
        self.lower_surface_algebraic(&surface, environment)
    }

    /// `let name = value in body` of a lowered algebraic value: the body,
    /// lowered by `lower_body`, with `name` bound to the value, once the
    /// value has the type the `let` declares.
    pub(super) fn algebraic_let_to_spec(
        &mut self,
        name: &SurfaceBinder,
        click_type: Option<&ClickType>,
        value: SpecAlgebraicExpression,
        environment: &SpecElaborationContext,
        lower_body: impl FnOnce(&mut Self, &SpecElaborationContext) -> Result<SpecExpression, String>,
    ) -> Result<SpecExpression, String> {
        if let Some(ClickType::Algebraic(expected)) = click_type
            && value.algebraic_type != self.resolve_algebraic_type(expected)?
        {
            return Err(format!(
                "let binding `{name}` has an algebraic value of the wrong type"
            ));
        }
        let mut body_environment = environment.under_lexical_binding();
        body_environment.shadow(name);
        body_environment
            .algebraic_values
            .insert(name.clone(), value);
        lower_body(self, &body_environment)
    }

    /// `let name = value in body` of a lowered C value: a specification
    /// `let`, once a fixed value has the type the `let` declares, whose body
    /// `lower_body` lowers with `name` read as the bound value. `source` is the
    /// elaborated term `value` was lowered from.
    pub(super) fn native_let_to_spec(
        &mut self,
        name: &SurfaceBinder,
        click_type: Option<&ClickType>,
        source: &crate::surface::SurfaceTerm,
        value: SpecExpression,
        environment: &SpecElaborationContext,
        lower_body: impl FnOnce(&mut Self, &SpecElaborationContext) -> Result<SpecExpression, String>,
    ) -> Result<SpecExpression, String> {
        let value = typed_let_program_value(value, click_type);
        if let (Some(ClickType::Program(interface_type)), SpecExpression::Value(fixed)) =
            (click_type, &value)
            && !crate::surface::lowering::contract_environment::retained_value_matches_click_type(
                fixed.value(),
                *interface_type,
            )
        {
            return Err(format!(
                "let binding `{name}` evaluated to `{}` of type `{}`, which does not match the declared type `{}`",
                crate::surface::diagnostics::describe_execution_value(
                    fixed.value(),
                    ParameterBinding::default()
                ),
                crate::kernel::program_type_spelling(fixed.program_type()),
                crate::surface::validation::describe_interface_type(*interface_type)
            ));
        }
        let mut body_environment = environment.under_lexical_binding();
        let reference_type = click_type
            .and_then(ClickType::interface_type)
            .or_else(|| spec_expression_click_type(&value).and_then(|ty| ty.interface_type()));
        body_environment.shadow(name);
        body_environment.bind_pointer_alias(name, source, environment);
        body_environment.bind_by_name(name, reference_type);
        Ok(SpecExpression::Let {
            name: name.kernel_name(),
            value: Box::new(value),
            body: Box::new(lower_body(self, &body_environment)?),
        })
    }

    /// An algebraic resource field: the value a recorded point fixes, or
    /// the field's projection of the resource.
    pub(super) fn lower_algebraic_resource_field(
        &mut self,
        access: &ResourceFieldAccess,
        environment: &SpecElaborationContext,
    ) -> Result<SpecAlgebraicExpression, String> {
        let Some(ClickType::Algebraic(ty)) = &access.click_type else {
            return Err("expected an algebraic resource field".into());
        };
        let algebraic_type = self.resolve_algebraic_type(ty)?;
        let node = match self.fixed_resource_field(access, environment)? {
            Some(AlgebraicValue::Algebraic(value)) => match value.node {
                AlgebraicTermNode::Variable(variable) => {
                    SpecAlgebraicExpressionNode::Variable(variable)
                }
                // A recorded point fixes the whole value, including
                // constructor payloads and their original pointers.
                _ => SpecAlgebraicExpressionNode::ProgramValue(Box::new(SpecExpression::value(
                    ProgramValue::Parameter(Box::new(value)),
                ))),
            },
            Some(_) => return Err("resource field type mismatch".into()),
            None => {
                SpecAlgebraicExpressionNode::ResourceField(crate::kernel::ResourceFieldProjection {
                    identity: access.identity,
                    children: access.children.clone(),
                    field_name: access.projected_name(),
                    field_index: access.field_index,
                    at_entry: environment.at_function_entry,
                })
            }
        };
        Ok(SpecAlgebraicExpression {
            algebraic_type,
            node,
        })
    }

    fn symbolic_algebraic_variable(
        &mut self,
        name: &SurfaceBinder,
        algebraic_type: &AlgebraicTypeApplication,
        binder_index: usize,
    ) -> Result<SpecAlgebraicExpression, String> {
        if let Some(value) = self.algebraic_variables.get(name) {
            return Ok(value.clone());
        }
        let binder = algebraic_binder_variable(binder_index)?;
        let value = SpecAlgebraicExpression {
            algebraic_type: self.resolve_algebraic_type(algebraic_type)?,
            node: SpecAlgebraicExpressionNode::Variable(binder),
        };
        self.algebraic_variables.insert(name, value.clone());
        Ok(value)
    }

    pub(super) fn resolve_algebraic_type(
        &self,
        application: &AlgebraicTypeApplication,
    ) -> Result<AlgebraicType, String> {
        algebraic_kernel_type(self.spec_definitions.functions, application)
    }

    fn symbolic_match_scope(
        &mut self,
        environment: &SpecElaborationContext,
        bindings: &[SurfaceBinder],
        field_types: &[AlgebraicValueType],
    ) -> Result<SpecElaborationContext, String> {
        let mut scope = environment.under_lexical_binding();
        for (binding, field_type) in bindings.iter().zip(field_types) {
            scope.shadow(binding);
            match field_type {
                AlgebraicValueType::Program(ty) | AlgebraicValueType::ObjectPointer(ty, _) => {
                    scope.bind_by_name(binding, Some(InterfaceType::from(*ty)));
                }
                AlgebraicValueType::Application(_) | AlgebraicValueType::Parameter(_) => {
                    let algebraic_type = match field_type {
                        AlgebraicValueType::Application(app) => {
                            self.spec_definitions.functions.datatypes()?.resolve(app)?
                        }
                        AlgebraicValueType::Parameter(name) => {
                            AlgebraicType::parameter(name.clone())
                        }
                        _ => unreachable!(),
                    };
                    scope.algebraic_values.insert(
                        binding,
                        SpecAlgebraicExpression {
                            algebraic_type,
                            node: SpecAlgebraicExpressionNode::Binding(binding.kernel_name()),
                        },
                    );
                }
                AlgebraicValueType::Integer => {
                    let variable = allocate_quantifier_variable(
                        &mut self.next_quantifier_variable,
                        self.quantifier_producer,
                    )?;
                    scope.integer_values.insert(
                        binding,
                        SpecIntegerExpression::Term(
                            crate::kernel::IntegerTerm::var(variable).into(),
                        ),
                    );
                }
            }
        }
        Ok(scope)
    }

    /// Select the monomorphized declaration before lowering its operands.
    /// An array parameter has an element type and a separate point of read.
    /// A scalar pointer argument keeps the declaration's object class.
    pub(super) fn lower_click_function_call(
        &mut self,
        selected: &SurfaceFunction,
        arguments: &[crate::surface::SurfaceArgument],
        environment: &SpecElaborationContext,
    ) -> Result<crate::kernel::SpecPureCall, String> {
        let definition = &selected.source;
        let function = selected.signature.clone()?;
        function.bind_arguments(arguments.iter().enumerate().map(|(index, argument)| {
            let parameter = &definition.parameters()[index];
            match argument {
                crate::surface::SurfaceArgument::Integer(argument) => Ok(object_pointer_argument(
                    parameter,
                    crate::kernel::SpecPureFunctionArgument::Integer(
                        self.lower_surface_integer(argument, environment)?,
                    ),
                )),
                crate::surface::SurfaceArgument::Algebraic(argument) => {
                    Ok(object_pointer_argument(
                        parameter,
                        crate::kernel::SpecPureFunctionArgument::Algebraic(
                            self.lower_surface_algebraic(argument, environment)?,
                        ),
                    ))
                }
                crate::surface::SurfaceArgument::NullPointer => Ok(object_pointer_argument(
                    parameter,
                    self.null_pointer_argument(definition, parameter, environment),
                )),
                crate::surface::SurfaceArgument::ArrayRef { array, view } => {
                    let memory_independent = self
                        .spec_definitions
                        .functions
                        .is_memory_independent(definition.name());
                    let mut array_ref = self.lower_surface_array_ref(array, environment)?;
                    // A character array of the other signedness is passed
                    // as the parameter's own element pointer.
                    if let Some(view) = view {
                        array_ref.pointer =
                            cast_pure_function_array_pointer(array_ref.pointer, view.ptr());
                        array_ref.element_type = *view;
                    }
                    Ok(object_pointer_argument(
                        parameter,
                        crate::kernel::SpecPureFunctionArgument::ArrayRef {
                            // A function that reads no memory reads its
                            // pointer arguments at no state.
                            point: (!memory_independent).then_some(array_ref.point),
                            pointer: array_ref.pointer,
                            element_type: array_ref.element_type,
                        },
                    ))
                }
                crate::surface::SurfaceArgument::Native(argument) => {
                    let value = self.lower_surface_native(argument, environment)?;
                    let lowered = native_parameter_argument(parameter, value);
                    // The body reads through a slice at the state where the
                    // application is evaluated, whatever state its address
                    // and count were read at.
                    let lowered = match (slice_parameter_view(parameter), lowered) {
                        (
                            Some(element_type),
                            crate::kernel::SpecPureFunctionArgument::Value(pointer),
                        ) => crate::kernel::SpecPureFunctionArgument::ArrayRef {
                            point: (!self
                                .spec_definitions
                                .functions
                                .is_memory_independent(definition.name()))
                            .then(|| environment.current_point.clone()),
                            pointer,
                            element_type,
                        },
                        (_, lowered) => lowered,
                    };
                    Ok(object_pointer_argument(parameter, lowered))
                }
            }
        }))
    }

    /// Lower one argument at its parameter's type.
    /// The C null pointer constant at the pointer-typed parameter
    /// `parameter`: that pointer type's null value, not an `int32` zero, so
    /// `rb_parent_is(sub, 0)` compares the model's parent payload with a
    /// pointer. At an array-reference parameter it is a null array, read,
    /// by a function that reads memory, at the current point.
    fn null_pointer_argument(
        &self,
        definition: &ClickFunctionDefinition,
        parameter: &FunctionParameter,
        environment: &SpecElaborationContext,
    ) -> crate::kernel::SpecPureFunctionArgument {
        let interface_type = parameter
            .click_type()
            .interface_type()
            .expect("a null pointer argument is at a pointer parameter");
        let memory_independent = self
            .spec_definitions
            .functions
            .is_memory_independent(definition.name());
        let pointer = SpecExpression::value(ProgramValue::typed_pointer(
            crate::kernel::Address::null(),
            interface_type.to_kernel_type(),
        ));
        match interface_type.to_kernel_type().subscript_type() {
            Some(element_type) => crate::kernel::SpecPureFunctionArgument::ArrayRef {
                // A function that reads no memory reads its arrays at no
                // state.
                point: (!memory_independent).then(|| environment.current_point.clone()),
                pointer,
                element_type,
            },
            None => crate::kernel::SpecPureFunctionArgument::Value(pointer),
        }
    }

    /// Lower a contract clause elaboration already gave its Surface, with
    /// the type-inference failure that elaboration recorded, if any. The
    /// failure is held where in-place elaboration would have left it, as
    /// lowering starts, so a type error escaping lowering is classified as
    /// before.
    fn lower_elaborated_contract_proposition(
        &mut self,
        surface: &SurfaceProposition,
        elaboration_failure: Option<String>,
        environment: &SpecElaborationContext,
    ) -> Result<SpecProposition, ClickError> {
        self.type_inference_failure = elaboration_failure;
        let lowered = self.lower_surface_proposition(surface, environment);
        lowered.map_err(|message| self.contract_lowering_error(message))
    }

    /// Retain the clause's named form when lowering actually unfolds a
    /// predicate. An applied lambda can introduce a call while elaborating
    /// its body, after a scan of the written clause has finished.
    fn lower_contract_predicate_forms(
        &mut self,
        surface: &SurfaceProposition,
        elaboration_failure: Option<String>,
        environment: &SpecElaborationContext,
    ) -> Result<(SpecProposition, Option<SpecProposition>), ClickError> {
        self.unfolding_predicates = Some(UnfoldingPredicates::default());
        let unfolded = self.lower_elaborated_contract_proposition(
            surface,
            elaboration_failure.clone(),
            environment,
        );
        let unfolded_any = self
            .unfolding_predicates
            .take()
            .is_some_and(|unfolding| unfolding.unfolded);
        let unfolded = unfolded?;
        let named = if unfolded_any {
            self.lower_elaborated_contract_proposition(surface, elaboration_failure, environment)
                .ok()
        } else {
            None
        };
        Ok((unfolded, named))
    }

    /// A contract clause's lowering error: a type error when it is the
    /// type-inference failure that escaped the lowering.
    fn contract_lowering_error(&self, message: String) -> ClickError {
        // The general elaborator still uses strings. Only a type inference
        // failure that actually escaped this lowering supplies the type
        // diagnosis, including after spec probes.
        let is_type_error = self.type_inference_failure.as_ref() == Some(&message);
        let error = ClickError::new(message);
        if is_type_error {
            error.with_kind(ClickErrorKind::Type)
        } else {
            error
        }
    }

    /// A C-valued range fold of lowered endpoints and seed, as the kernel
    /// carries it: `int32` endpoints and accumulator, the body lowered by
    /// `lower_body` with both binders bound as C variables.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn native_range_fold(
        &mut self,
        start: SpecExpression,
        end: SpecExpression,
        initial: SpecExpression,
        accumulator: &SurfaceBinder,
        item: &SurfaceBinder,
        environment: &SpecElaborationContext,
        lower_body: impl FnOnce(&mut Self, &SpecElaborationContext) -> Result<SpecExpression, String>,
    ) -> Result<SpecExpression, String> {
        // C-valued subfolds can occur inside Integer expressions, so
        // guard the kernel's carrier here as well as in validation.
        let interface_type = |expression: &SpecExpression| match expression {
            SpecExpression::Cast(_, ty) | SpecExpression::PointerCoercion(_, ty) => {
                Some(ClickType::Program(InterfaceType::from(*ty)))
            }
            _ => spec_expression_click_type(expression),
        };
        let unsupported = |expression: &SpecExpression| {
            interface_type(expression)
                .is_some_and(|ty| ty != ClickType::Program(InterfaceType::Int32))
        };
        if unsupported(&start) || unsupported(&end) {
            return Err("C-valued range fold requires int32 bounds; uint64 bounds require an Integer accumulator".to_string());
        }
        if unsupported(&initial) {
            return Err("C-valued range fold requires an int32 accumulator; other C accumulator types are not supported".to_string());
        }
        let mut body_environment = environment.under_lexical_binding();
        for name in [accumulator, item] {
            body_environment.shadow(name);
            body_environment.bind_by_name(name, Some(InterfaceType::Int32));
        }
        Ok(SpecExpression::RangeFold {
            start: Box::new(start),
            end: Box::new(end),
            initial: Box::new(initial),
            accumulator: accumulator.kernel_name(),
            item: item.kernel_name(),
            body: Box::new(lower_body(self, &body_environment)?),
        })
    }

    pub(super) fn spec_segment_environment(
        &self,
        segment: &ContractSegment,
        environment: &SpecElaborationContext,
    ) -> Result<SpecElaborationContext, String> {
        match segment.state {
            ContractSegmentState::Current => Ok(environment.clone()),
            ContractSegmentState::Old => environment.old_state(
                &self.entry_values,
                Some(self.entry_state),
                self.local_type_state,
            ),
        }
    }

    /// A lowered range's element width. A range whose base points to no
    /// cell type is a type error in the clause, not a lowering failure.
    pub(super) fn typed_segment_element_width(
        &mut self,
        segment: &ContractSegment,
        environment: &SpecElaborationContext,
    ) -> Result<u32, String> {
        self.contract_segment_element_width(segment, environment)
            .map_err(|error| match error {
                SegmentWidthError::Untyped => {
                    let message = super::resource_lowering::untyped_range_message(segment);
                    self.type_inference_failure = Some(message.clone());
                    message
                }
                SegmentWidthError::Lowering(message) => message,
            })
    }

    pub(super) fn contract_segment_element_width(
        &self,
        segment: &ContractSegment,
        environment: &SpecElaborationContext,
    ) -> Result<u32, SegmentWidthError> {
        if let Some(width) = segment.stored_element_width() {
            return Ok(width);
        }
        // Whole-object and field syntax has already lowered its storage
        // size to the carrier's coordinates. Only an element range still
        // needs the instantiated generic pointee's physical stride.
        if matches!(segment.surface, ContractSegmentSurface::Range { .. })
            && let Some(width) = self
                .program_expression_array_element_width(&segment.base, environment)
                .map_err(SegmentWidthError::Lowering)?
        {
            return Ok(width);
        }
        self.spec_definitions
            .element_width_if_pointer(self.program_expression_array_element_type(
                &segment.base,
                &TypingEnvironment::of(environment),
            ))
            .map_err(SegmentWidthError::Lowering)?
            .ok_or(SegmentWidthError::Untyped)
    }

    pub(super) fn lower_contract_segment_base_to_spec(
        &self,
        expression: &ProgramExpression,
        environment: &SpecElaborationContext,
    ) -> Result<SpecExpression, String> {
        self.lower_program_expression_to_spec(expression, environment)
    }

    /// The resource instance `identity` as the recorded state `selector`
    /// holds it, when that state is recorded: naming a saved instance needs
    /// only the snapshot's identity lookup, not a value environment for
    /// unrelated locals.
    pub(super) fn recorded_resource_instance(
        &self,
        selector: &ProgramPointSelector,
        identity: crate::kernel::InstanceId,
        name: &str,
    ) -> Result<Option<SpecResource>, String> {
        let Some(state) = self.retained_states.and_then(|states| states.get(selector)) else {
            return Ok(None);
        };
        let instance = match state.resource_instance_at_path(identity, &[]) {
            Some(instance) => instance,
            None => self.unheld_point_instance(state, Some(selector), identity.into(), name)?,
        };
        Ok(Some(SpecResource::Value(Resource::Instance(
            instance.clone(),
        ))))
    }

    /// The held resource instance `identity`: `at(point, name)` reads the
    /// named state; inside an enclosing state a bare name reads that
    /// state; otherwise it is the instance at this point or the entry.
    pub(super) fn lower_resource_instance(
        &self,
        name: &str,
        identity: crate::kernel::InstanceId,
        at: Option<&ProgramPointSelector>,
        environment: &SpecElaborationContext,
    ) -> Result<SpecResource, String> {
        let named = match at {
            Some(selector) => Some(
                self.retained_states
                    .and_then(|retained_states| retained_states.get(selector))
                    .ok_or_else(|| {
                        format!("`at(..., {name})` names a state that is not recorded here")
                    })?,
            ),
            None => None,
        };
        if let Some(state) = named.or(environment.reference_state.as_ref()) {
            let point = at.or(environment.call_result_point.as_ref());
            let instance = match state.resource_instance_at_path(identity, &[]) {
                Some(instance) => instance,
                None => self.unheld_point_instance(state, point, identity.into(), name)?,
            };
            Ok(SpecResource::Value(Resource::Instance(instance.clone())))
        } else {
            Ok(SpecResource::Instance {
                identity,
                at_entry: environment.at_function_entry,
            })
        }
    }

    /// The footprint of the code region `region`, from the recorded
    /// execution states.
    pub(super) fn lower_resource_footprint(
        &self,
        region: &CodeRegionRef,
    ) -> Result<SpecResource, String> {
        Ok(SpecResource::Value(
            self.retained_states
                .ok_or("region footprint requires execution states")?
                .footprint(region)?,
        ))
    }

    fn point_environment(
        &self,
        selector: &ProgramPointSelector,
        environment: &SpecElaborationContext,
    ) -> Result<Option<SpecElaborationContext>, String> {
        point_environment(
            selector,
            environment,
            self.retained_states,
            &self.entry_values,
            self.local_type_state,
            self.capture_referenced_names.as_deref(),
        )
    }

    /// `R.parameter(name)`: the object itself, as an aggregate local is, its
    /// address. Out of line, so the recursive lowering's frame stays small.
    #[inline(never)]
    fn lower_region_parameter_object(
        &mut self,
        region: &CodeRegionRef,
        name: &str,
        environment: &SpecElaborationContext,
    ) -> Result<SpecExpression, String> {
        let retained_states = self.retained_states.ok_or_else(|| {
            format!(
                "`{}.parameter({name})` names a call of a function body being executed",
                diagnostics::describe_code_region_ref(region)
            )
        })?;
        let (object, _) = retained_states.region_parameter(region, name)?;
        region_parameter_lives(region, name, &object, environment)?;
        self.lower_program_expression_to_spec(&ProgramExpression::Variable(object), environment)
    }

    /// `memory(R.parameter(name))`: the object's whole storage, one element
    /// of the object's size at its address, as the call's allocation of it
    /// holds it.
    pub(super) fn lower_region_parameter_memory(
        &mut self,
        region: &CodeRegionRef,
        name: &str,
        environment: &SpecElaborationContext,
    ) -> Result<SpecResource, String> {
        let retained_states = self.retained_states.ok_or_else(|| {
            format!(
                "`memory({}.parameter({name}))` names a call of a function body being executed",
                diagnostics::describe_code_region_ref(region)
            )
        })?;
        let (_, layout) = retained_states.region_parameter(region, name)?;
        let crate::kernel::LayoutSize::Bytes(element_width) = layout.size() else {
            return Err(format!(
                "`{}.parameter({name})` has a symbolic size, so its memory has no constant extent",
                diagnostics::describe_code_region_ref(region)
            ));
        };
        let base = self.lower_region_parameter_object(region, name, environment)?;
        Ok(saved_memory_resource(
            base,
            SpecExpression::int32_literal(0),
            Some(SpecExpression::int32_literal(1)),
            element_width,
        ))
    }

    /// Where a native `at(selector, ..)` reads its operand: in a recorded
    /// state's context, in this one, at the function entry, or at the entry
    /// of the loop whose invariant this is.
    fn native_point_scope<'e>(
        &self,
        selector: &ProgramPointSelector,
        environment: &'e SpecElaborationContext,
    ) -> Result<PointScope<'e>, String> {
        if let Some(retained_state) = self.point_environment(selector, environment)? {
            return Ok(PointScope::At(std::borrow::Cow::Owned(retained_state)));
        }
        match self.resolve_visit_selector(selector, environment)? {
            ResolvedProgramPoint::Current => {
                Ok(PointScope::At(std::borrow::Cow::Borrowed(environment)))
            }
            ResolvedProgramPoint::FunctionEntry => Ok(PointScope::At(std::borrow::Cow::Owned(
                self.entry_scope(environment)?,
            ))),
            ResolvedProgramPoint::LoopEntry(loop_index) => {
                if environment.current_loop_entry != Some(loop_index) {
                    return Err(format!(
                        "`at(loop({loop_index}).entry, ...)` is currently supported only inside that loop's invariant"
                    ));
                }
                Ok(PointScope::LoopEntry)
            }
        }
    }

    /// Where an Integer `at(selector, ..)` reads its operand: a recorded
    /// state's context, this one, or the function entry's. `at(function.entry,
    /// e)` is `old(e)` and the current point is `e`, as for C values and
    /// sequences; a loop's entry is no recorded point.
    fn integer_point_scope<'e>(
        &self,
        selector: &ProgramPointSelector,
        environment: &'e SpecElaborationContext,
    ) -> Result<std::borrow::Cow<'e, SpecElaborationContext>, String> {
        if let Some(retained_state) = self.point_environment(selector, environment)? {
            return Ok(std::borrow::Cow::Owned(retained_state));
        }
        match self.resolve_visit_selector(selector, environment)? {
            ResolvedProgramPoint::Current => Ok(std::borrow::Cow::Borrowed(environment)),
            ResolvedProgramPoint::FunctionEntry => {
                Ok(std::borrow::Cow::Owned(self.entry_scope(environment)?))
            }
            ResolvedProgramPoint::LoopEntry(_) => {
                Err("Integer values require a recorded program point".to_string())
            }
        }
    }

    /// Where an `at(selector, ..)` proposition reads its body: a recorded
    /// state's context, this one, or the function entry's. A loop's entry is
    /// none of a proof script's states.
    fn proposition_point_scope<'e>(
        &self,
        selector: &ProgramPointSelector,
        environment: &'e SpecElaborationContext,
    ) -> Result<std::borrow::Cow<'e, SpecElaborationContext>, String> {
        if let Some(retained_state) = self.point_environment(selector, environment)? {
            return Ok(std::borrow::Cow::Owned(retained_state));
        }
        match self.resolve_visit_selector(selector, environment)? {
            ResolvedProgramPoint::Current => Ok(std::borrow::Cow::Borrowed(environment)),
            ResolvedProgramPoint::FunctionEntry => {
                Ok(std::borrow::Cow::Owned(self.entry_scope(environment)?))
            }
            _ => Err("`at(...)` propositions are proof-script states".to_string()),
        }
    }

    /// The context `old(..)` reads its operand in: the function entry's.
    fn entry_scope(
        &self,
        environment: &SpecElaborationContext,
    ) -> Result<SpecElaborationContext, String> {
        environment.old_state(
            &self.entry_values,
            Some(self.entry_state),
            self.local_type_state,
        )
    }

    /// A native `at(selector, operand)` whose operand elaboration typed at
    /// that point.
    fn lower_surface_native_at(
        &mut self,
        selector: &ProgramPointSelector,
        operand: &SurfaceTerm,
        environment: &SpecElaborationContext,
    ) -> Result<SpecExpression, String> {
        match self.native_point_scope(selector, environment)? {
            PointScope::At(scope) => self.lower_surface_native(operand, &scope),
            PointScope::LoopEntry => Ok(SpecExpression::LoopEntryState(Box::new(
                self.lower_surface_native(operand, environment)?,
            ))),
        }
    }

    fn resolve_visit_selector(
        &self,
        selector: &ProgramPointSelector,
        environment: &SpecElaborationContext,
    ) -> Result<ResolvedProgramPoint, String> {
        match selector {
            ProgramPointSelector::ProgramPoint(program_point)
                if self.branch_join_target == Some(program_point) =>
            {
                Ok(ResolvedProgramPoint::Current)
            }
            ProgramPointSelector::ProgramPoint(program_point) => {
                self.resolve_program_point_ref(program_point, environment)
            }
        }
    }

    fn resolve_program_point_ref(
        &self,
        program_point: &ProgramPointRef,
        environment: &SpecElaborationContext,
    ) -> Result<ResolvedProgramPoint, String> {
        if let CodeRegionRef::Path(_) = &program_point.region {
            let retained_states = self
                .retained_states
                .ok_or("`statement(i)` regions name points of a function body being executed")?;
            let point = retained_states.source_point(program_point)?;
            return self
                .resolve_program_point_ref(&point, environment)
                .map_err(|error| {
                    format!(
                        "`{}` is `{}`: {error}",
                        crate::surface::diagnostics::describe_program_point_ref(program_point),
                        crate::surface::diagnostics::describe_program_point_ref_as_recorded(&point)
                    )
                });
        }
        let region = self.resolve_code_region_ref(&program_point.region)?;
        match (region, program_point.kind) {
            (CodeRegion::Function | CodeRegion::Loop(_), ProgramPointKind::Effect) => {
                Err("`.effect` names a point of a call's region".to_string())
            }
            (CodeRegion::Function | CodeRegion::Statement(_), ProgramPointKind::Head) => {
                Err("`.head` names the head of a loop: `loop(i).head`".to_string())
            }
            (CodeRegion::Loop(index), ProgramPointKind::Head) => Err(format!(
                "no symbolic state was recorded for `loop({index}).head`; it is recorded where the loop is proved by its rule, after the loop and in its `maintain` proof, and a loop whose passes are stepped has no one head"
            )),
            (CodeRegion::Function, ProgramPointKind::Entry) => {
                Ok(ResolvedProgramPoint::FunctionEntry)
            }
            (CodeRegion::Loop(index), ProgramPointKind::Entry) => {
                if let Some(refusal) = self.retained_states.and_then(|retained_states| {
                    retained_states.unavailable_point_refusal(&program_point.clone().into())
                }) {
                    return Err(refusal);
                }
                Ok(ResolvedProgramPoint::LoopEntry(index))
            }
            // Each finished path reads its own exit state. Only a returning
            // path has a `result` binding.
            (CodeRegion::Function, ProgramPointKind::Exit)
                if environment.contract_result_in_scope || environment.at_exceptional_exit =>
            {
                Ok(ResolvedProgramPoint::Current)
            }
            (CodeRegion::Function, ProgramPointKind::Exit) => Err(
                "`at(function.exit, ...)` is available only once the function has returned"
                    .to_string(),
            ),
            (CodeRegion::Loop(_), ProgramPointKind::Exit) | (CodeRegion::Statement(_), _)
                if self.retained_states.is_some() =>
            {
                if let Some(refusal) = self.retained_states.and_then(|retained_states| {
                    retained_states.unavailable_point_refusal(&ProgramPointSelector::ProgramPoint(
                        program_point.clone(),
                    ))
                }) {
                    return Err(refusal);
                }
                Err(format!(
                    "no symbolic state was recorded for `{}`; run `step()` across that statement before using it in `at(...)`",
                    crate::surface::diagnostics::describe_program_point_ref(program_point)
                ))
            }
            (CodeRegion::Loop(index), ProgramPointKind::Exit) => Err(format!(
                "`at(loop({index}).exit, ...)` requires a recorded state in an execution proof"
            )),
            (CodeRegion::Statement(_), _) => Err(format!(
                "`at({}, ...)` is not supported in this context yet",
                crate::surface::diagnostics::describe_program_point_ref(program_point)
            )),
        }
    }

    fn resolve_code_region_ref(&self, region_ref: &CodeRegionRef) -> Result<CodeRegion, String> {
        region_ref
            .resolve(self.structural_clauses)
            .map_err(|error| match error {
                CodeRegionResolutionError::ExecutionTargetOnly(_) => {
                    format!("{error}; use a statement-relative point")
                }
                CodeRegionResolutionError::UnknownLabel(_)
                | CodeRegionResolutionError::StatementRegionTarget => error.to_string(),
            })
    }

    pub(super) fn lower_program_binding_to_spec(
        &self,
        name: impl Into<crate::kernel::BindingName>,
        environment: &SpecElaborationContext,
    ) -> Result<SpecExpression, String> {
        self.lower_binding_to_spec(name.into(), environment, &environment.values)
    }

    /// `program::name`: the program's variable, past every binder around it.
    /// A recorded value or a read through an address means the same under any
    /// binder. A bare variable is left for the kernel to look up, which would
    /// find a binder of the same name first, so it is refused under one.
    pub(super) fn lower_qualified_program_binding(
        &self,
        name: &str,
        environment: &SpecElaborationContext,
    ) -> Result<SpecExpression, String> {
        let values = environment
            .program_values
            .as_ref()
            .unwrap_or(&environment.values);
        let value = self.lower_binding_to_spec(name.into(), environment, values)?;
        if environment.captured_names.contains_key(name)
            && matches!(
                value,
                SpecExpression::ProgramExpression(ProgramExpression::Variable(_))
            )
        {
            return Err(format!(
                "`program::{name}` cannot be read under a binder that is also named `{name}`; give the binder another name"
            ));
        }
        Ok(value)
    }

    fn lower_binding_to_spec(
        &self,
        name: crate::kernel::BindingName,
        environment: &SpecElaborationContext,
        values: &PersistentBinderMap<SpecBinding>,
    ) -> Result<SpecExpression, String> {
        crate::instrumentation::record_deterministic_work(1);
        if let Some(id) = name.static_id() {
            let metadata = id
                .metadata()
                .ok_or_else(|| format!("unknown C static declaration `{id}`"))?;
            let pointer = crate::kernel::SymbolicMemory::global_pointer(&name);
            if metadata.program_type.is_aggregate() {
                let pointer_type = metadata
                    .program_type
                    .array_element_type()
                    .unwrap_or(metadata.program_type)
                    .ptr();
                return Ok(SpecExpression::value(ProgramValue::typed_pointer(
                    pointer,
                    pointer_type,
                )));
            }
            if metadata.volatile {
                return Err(format!(
                    "volatile object `{id}` cannot be read in a specification"
                ));
            }
            let pointer_type = metadata.program_type.ptr();
            return Ok(SpecExpression::MemoryLoad {
                point: environment.current_point.clone(),
                pointer: Box::new(SpecExpression::value(ProgramValue::typed_pointer(
                    pointer,
                    pointer_type,
                ))),
                value_type: metadata.program_type,
                exact: false,
            });
        }

        if name.local_id().is_some()
            && let Some(state) = environment.reference_state.as_ref().or_else(|| {
                (environment.at_function_entry && !environment.function_contract)
                    .then_some(self.entry_state)
            })
            && let Some(value) = state
                .locals()
                .get(&name)
                .map(|value| value.clone().into_value())
                .or_else(|| state.held_local_value(&name).map(Into::into))
                .or_else(|| {
                    state
                        .locals()
                        .array_object_value(&name)
                        .map(|(value, _)| value.into())
                })
        {
            return Ok(SpecExpression::value(value));
        }
        // Reference carriers are program bindings, outside the lexical binder
        // namespace. Their pointer is fixed when the reference is initialized;
        // old-state reads change the referent's memory, never that pointer.
        if let Some(referent) = name.reference_referent() {
            let state = environment.reference_state.as_ref().or({
                if environment.at_function_entry {
                    Some(self.entry_state)
                } else {
                    self.local_type_state
                }
            });
            if let Some(value) = state
                .and_then(|state| state.locals().get(&name))
                .map(|value| value.clone().into_value())
                .or_else(|| {
                    referent
                        .named()
                        .and_then(|name| self.entry_values.get_retained(name))
                        .map(|value| value.value().clone())
                })
            {
                return Ok(SpecExpression::value(value));
            }
            if environment.function_contract {
                return Ok(SpecExpression::ProgramExpression(
                    ProgramExpression::Variable(name),
                ));
            }
        }
        if name == crate::kernel::CONTRACT_RESULT
            && let Some(value) = &environment.contract_result
        {
            return Ok(SpecExpression::value(value.clone()));
        }
        // `program::name` is the binding the program resolves at the point
        // read: a live local that hides a parameter of that spelling, such
        // as a Rust `let bytes = ...` shadowing a slice parameter. One lookup.
        // A theorem's own parameter is the clause's binder, not a program
        // name: it names the application's argument.
        if let crate::kernel::BindingName::Named(source) = &name
            && !self.click_parameter_types.contains_key(source.as_str())
        {
            if let Some(state) = environment.reference_state.as_ref().or(
                if matches!(environment.current_point, SpecPoint::Current) {
                    self.local_type_state
                } else {
                    None
                },
            ) && let Some(id) = state.locals().visible_local_declaration(source)
                && state
                    .local_object_type(crate::kernel::BindingName::Local(id.clone()))
                    .is_some_and(|ty| ty.is_slice_pointer())
            {
                return self.lower_program_binding_to_spec(
                    crate::kernel::BindingName::Local(id.clone()),
                    environment,
                );
            }
            if matches!(environment.current_point, SpecPoint::Current)
                && environment.reference_state.is_none()
                && let Some((_, binding @ crate::kernel::BindingName::Local(id))) =
                    self.source_bindings.as_ref().and_then(|b| b.get(source))
                && id.program_type().is_some_and(|ty| ty.is_slice_pointer())
            {
                return self.lower_program_binding_to_spec(binding.clone(), environment);
            }
        }
        match name.named_in(values) {
            Some(SpecBinding::Variable(_)) => Ok(SpecExpression::ProgramExpression(
                ProgramExpression::Variable(name),
            )),
            Some(SpecBinding::Expression(value)) => Ok(value.clone()),
            // The name is the local's from its declaration on, so it does not
            // fall back to a global the local hides.
            None if environment
                .reference_state
                .as_ref()
                .is_some_and(|state| state.locals().is_uninitialized_object(&name)) =>
            {
                Err(format!("local `{name}` has no value at that point"))
            }
            None if environment
                .reference_state
                .as_ref()
                .is_some_and(|state| state.locals().aggregate_object_pointer(&name).is_some()) =>
            {
                // Automatic aggregates are places rather than ordinary
                // object-value bindings. Resolve only the named place in
                // this recorded state, including after it leaves scope.
                let state = environment
                    .reference_state
                    .as_ref()
                    .expect("checked aggregate state binding");
                let pointer = state
                    .locals()
                    .aggregate_object_pointer(&name)
                    .expect("checked aggregate state binding");
                // An object that holds one value of a library or enum type, a
                // borrowed Rust `Vec` or iterator, is read as that value, as
                // the program reads it.
                let layout = state
                    .locals()
                    .aggregate_layout(&name)
                    .expect("checked aggregate state binding");
                if let Some(value_type @ ProgramType::Parameter(parameter)) = layout.value_type() {
                    return Ok(SpecExpression::MemoryLoad {
                        point: environment.current_point.clone(),
                        pointer: Box::new(SpecExpression::value(ProgramValue::typed_pointer(
                            pointer.clone(),
                            ProgramType::Parameter(parameter).ptr(),
                        ))),
                        value_type,
                        exact: false,
                    });
                }
                Ok(SpecExpression::value(ProgramValue::typed_pointer(
                    pointer.clone(),
                    layout.address_type(),
                )))
            }
            // An automatic array names its storage, decayed to a pointer to
            // its first element, in the recorded state, including after it
            // leaves scope: `&loc[u]` at a point after the function returns.
            None if let Some((pointer, _)) = environment
                .reference_state
                .as_ref()
                .and_then(|state| state.locals().array_object_value(&name)) =>
            {
                Ok(SpecExpression::value(pointer))
            }
            // An entry read names the aggregate place recorded at entry. A
            // proof binds a by-value parameter's argument, the input object,
            // in the entry values above, so its private copy is read here
            // only where no argument is bound. Later automatic
            // locals have no entry binding. Static storage also keeps its
            // place in other fixed-memory contexts.
            None if matches!(environment.current_point, SpecPoint::At(_))
                && self
                    .entry_state
                    .locals()
                    .aggregate_object_pointer(&name)
                    .is_some_and(|pointer| {
                        environment.at_function_entry || pointer.base.is_static_storage_block()
                    }) =>
            {
                let pointer = self
                    .entry_state
                    .locals()
                    .aggregate_object_pointer(&name)
                    .expect("checked storage aggregate binding");
                Ok(SpecExpression::value(ProgramValue::typed_pointer(
                    pointer.clone(),
                    self.entry_state
                        .locals()
                        .aggregate_layout(&name)
                        .expect("checked storage aggregate binding")
                        .address_type(),
                )))
            }
            // A contract's parameter hides the global of its name.
            None if let Some(value_type) = self
                .entry_state
                .global_object_type(&name)
                .filter(|_| !self.is_contract_parameter(&name, environment)) =>
            {
                let pointer = match self.hidden_global_address(&name, environment) {
                    Some(pointer) => SpecExpression::value(pointer),
                    None => SpecExpression::ProgramExpression(ProgramExpression::AddressOf(
                        Box::new(ProgramExpression::Variable(name.clone())),
                    )),
                };
                Ok(SpecExpression::MemoryLoad {
                    point: environment.current_point.clone(),
                    pointer: Box::new(pointer),
                    value_type,
                    exact: false,
                })
            }
            None if matches!(environment.current_point, SpecPoint::At(_)) => {
                if name == crate::kernel::CONTRACT_RESULT {
                    Err("`result` is not available inside `old(...)`".to_string())
                } else {
                    Err(format!("unknown old-state variable `{name}`"))
                }
            }
            None => Ok(SpecExpression::ProgramExpression(
                ProgramExpression::Variable(name.clone()),
            )),
        }
    }

    /// Whether `name` is a parameter of the function whose contract
    /// `environment` reads.
    fn is_contract_parameter(
        &self,
        name: &crate::kernel::BindingName,
        environment: &SpecElaborationContext,
    ) -> bool {
        environment.function_contract
            && name
                .named()
                .is_some_and(|name| self.program_parameter_types.contains_key(name))
    }

    /// The address of the scalar global `name` means at an earlier point,
    /// where a local hides it now: `&name` would be the local's.
    fn hidden_global_address(
        &self,
        name: &crate::kernel::BindingName,
        environment: &SpecElaborationContext,
    ) -> Option<ProgramValue> {
        if !matches!(environment.current_point, SpecPoint::At(_)) {
            return None;
        }
        let source = name.named()?;
        if !self.local_type_state?.locals().hides_parameter(source) {
            return None;
        }
        // The state read may be one the local already names.
        let there = environment
            .reference_state
            .as_ref()
            .unwrap_or(self.entry_state);
        let value_type = there.global_object_type(name)?;
        let pointer = there.locals().global_object_pointer(name)?;
        Some(ProgramValue::typed_pointer(
            pointer.clone(),
            value_type.ptr(),
        ))
    }

    fn lower_program_expression_to_spec(
        &self,
        expression: &ProgramExpression,
        environment: &SpecElaborationContext,
    ) -> Result<SpecExpression, String> {
        let boxed = |child: &ProgramExpression| {
            self.lower_program_expression_to_spec(child, environment)
                .map(Box::new)
        };
        if let ProgramExpression::AddressOf(target) = expression
            && let ProgramExpression::Variable(name) = target.as_ref()
            && let Some(pointer) = self.hidden_global_address(name, environment)
        {
            return Ok(SpecExpression::value(pointer));
        }
        // Construction binds the return object's address at entry. Its storage
        // can be named before the result value is in scope.
        if !environment.contract_result_in_scope
            && let ProgramExpression::AddressOf(target) = expression
            && matches!(target.as_ref(), ProgramExpression::Variable(name)
                if name == &crate::kernel::CONTRACT_RESULT)
            && let Some(destination) = self
                .entry_state
                .locals()
                .aggregate_object_pointer(crate::kernel::CONTRACT_RESULT)
        {
            return Ok(SpecExpression::value(ProgramValue::typed_pointer(
                destination.clone(),
                self.entry_state
                    .locals()
                    .aggregate_layout(crate::kernel::CONTRACT_RESULT)
                    .expect("checked result object")
                    .address_type(),
            )));
        }

        if let ProgramExpression::AddressOf(target)
        | ProgramExpression::CheckedObjectAddress(_, target) = expression
            && let ProgramExpression::Variable(crate::kernel::BindingName::Generated(_)) =
                target.as_ref()
        {
            return Err("a specification binder has no C storage address".into());
        }

        if let ProgramExpression::AddressOf(target)
        | ProgramExpression::CheckedObjectAddress(_, target) = expression
            && let ProgramExpression::Variable(name) = target.as_ref()
            && let Some(id) = name.static_id()
        {
            let metadata = id
                .metadata()
                .ok_or_else(|| format!("unknown C static declaration `{id}`"))?;
            let pointer_type = metadata.program_type.ptr();
            return Ok(SpecExpression::value(ProgramValue::typed_pointer(
                crate::kernel::SymbolicMemory::global_pointer(name),
                pointer_type,
            )));
        }
        // `&name` of a local at a recorded point is that point's place for
        // it, as a read of `name` there is its value there: the object can
        // have left scope by the state the clause is checked in.
        if let ProgramExpression::AddressOf(target) = expression
            && let ProgramExpression::Variable(name) = target.as_ref()
            && name.static_id().is_none()
            && let Some(state) = environment.reference_state.as_ref()
            && let Some(address) = crate::kernel::recorded_local_address(state, name)
        {
            return Ok(SpecExpression::value(address));
        }
        if !environment.checking_definedness
            && let ProgramExpression::AddressOf(target)
            | ProgramExpression::CheckedObjectAddress(_, target) = expression
            && let ProgramExpression::Index(base, index) = target.as_ref()
            && matches!(
                base.as_ref(),
                ProgramExpression::TypedLoad {
                    value_type: ProgramType::Array(..),
                    ..
                }
            )
            && let Some(element_type) = self
                .program_expression_array_element_type(base, &TypingEnvironment::of(environment))
        {
            let pointer_type = element_type.ptr();
            // An inline array decays to its logical address without reading
            // its elements. Preserve that rule when taking an element's address.
            return Ok(SpecExpression::PointerOffset {
                pointer: Box::new(SpecExpression::PointerCoercion(boxed(base)?, pointer_type)),
                elements: boxed(index)?,
                byte_width: element_type.byte_width(),
            });
        }
        if !environment.checking_definedness
            && let ProgramExpression::AddressOf(target)
            | ProgramExpression::CheckedObjectAddress(_, target) = expression
            && let ProgramExpression::Index(base, index) = target.as_ref()
            && let Some(byte_width) =
                self.program_expression_array_element_width(base, environment)?
        {
            // Taking an element's address retains its physical stride,
            // including the concrete layout of a generic struct pointee.
            return Ok(SpecExpression::PointerOffset {
                pointer: boxed(base)?,
                elements: boxed(index)?,
                byte_width,
            });
        }
        if let ProgramExpression::AddressOf(target)
        | ProgramExpression::CheckedObjectAddress(_, target) = expression
            && let ProgramExpression::TypedLoad {
                pointer,
                value_type,
                volatile,
                pointee_constant,
                access_class,
                source,
            } = target.as_ref()
        {
            // Evaluate only the base through the selected specification state.
            // Retain the C place steps for provenance, bounds and qualification.
            let mut base = pointer.as_ref();
            let mut steps = Vec::new();
            loop {
                match base {
                    ProgramExpression::Subobject { pointer, width } => {
                        steps.push(crate::kernel::SpecAddressStep::Subobject { width: *width });
                        base = pointer;
                    }
                    ProgramExpression::PointerOffsetBytes { pointer, bytes } => {
                        steps.push(crate::kernel::SpecAddressStep::OffsetBytes { bytes: *bytes });
                        base = pointer;
                    }
                    _ => break,
                }
            }
            let mut source = source.clone();
            if steps
                .iter()
                .any(|step| matches!(step, crate::kernel::SpecAddressStep::Subobject { .. }))
                && let ProgramExpression::Cast {
                    expression,
                    target_type: ProgramType::Pointer(interned!(ProgramType::Struct(tag))),
                    pointee_struct_size,
                    pointee_volatile: false,
                    pointee_constant: false,
                    ..
                } = base
                && let ProgramExpression::Cast {
                    target_type: character_view,
                    pointee_volatile: false,
                    pointee_constant: false,
                    ..
                } = expression.as_ref()
                && character_view.is_character_pointer()
            {
                source.member_cast = Some(std::sync::Arc::new(crate::kernel::MemberCastSpelling {
                    tag: std::sync::Arc::from(tag.name()),
                    size: *pointee_struct_size,
                    character_view: *character_view,
                }));
            }
            return Ok(SpecExpression::ObjectAddress(Box::new(
                crate::kernel::SpecObjectAddress {
                    base: boxed(base)?,
                    steps,
                    value_type: *value_type,
                    volatile: *volatile,
                    pointee_constant: *pointee_constant,
                    access_class: access_class.clone(),
                    source,
                    checked_extent: match expression {
                        ProgramExpression::CheckedObjectAddress(extent, _) => Some(*extent),
                        _ => None,
                    },
                },
            )));
        }
        match expression {
            ProgramExpression::Value(value) => Ok(SpecExpression::value(value.clone())),
            ProgramExpression::Variable(name) => self.lower_program_binding_to_spec(
                if name.is_named("result") && environment.contract_result_in_scope {
                    crate::kernel::CONTRACT_RESULT
                } else {
                    name.clone()
                },
                environment,
            ),
            ProgramExpression::Subobject { pointer, width } => Ok(SpecExpression::Subobject {
                pointer: boxed(pointer)?,
                width: *width,
            }),
            ProgramExpression::PointerOffsetBytes { pointer, bytes } => {
                Ok(SpecExpression::PointerOffset {
                    pointer: boxed(pointer)?,
                    elements: Box::new(layout_offset_elements(*bytes)),
                    byte_width: 1,
                })
            }
            // Arithmetic on a pointer offsets it by whole elements, as C does;
            // a `void *` steps by one byte, as Click's C side does.
            ProgramExpression::Add(left, right) => {
                let void_step = |operand: &ProgramExpression| {
                    self.pointee_less_program_operand(operand, environment) == Some("void *")
                };
                if let Some((pointer, offset)) = match (void_step(left), void_step(right)) {
                    (true, false) => Some((left, right)),
                    (false, true) => Some((right, left)),
                    _ => None,
                } {
                    return Ok(SpecExpression::PointerOffset {
                        pointer: boxed(pointer)?,
                        elements: boxed(offset)?,
                        byte_width: 1,
                    });
                }
                if let Some(element_width) =
                    self.program_expression_array_element_width(left, environment)?
                {
                    return Ok(SpecExpression::PointerOffset {
                        pointer: boxed(left)?,
                        elements: boxed(right)?,
                        byte_width: element_width,
                    });
                }
                if let Some(element_width) =
                    self.program_expression_array_element_width(right, environment)?
                {
                    return Ok(SpecExpression::PointerOffset {
                        pointer: boxed(right)?,
                        elements: boxed(left)?,
                        byte_width: element_width,
                    });
                }
                Ok(SpecExpression::Add(boxed(left)?, boxed(right)?))
            }
            ProgramExpression::Subtract(left, right) => {
                let void_step = self.pointee_less_program_operand(left, environment)
                    == Some("void *")
                    && self
                        .pointee_less_program_operand(right, environment)
                        .is_none();
                let element_width = match void_step {
                    true => Some(1),
                    false => self.program_expression_array_element_width(left, environment)?,
                };
                if let Some(element_width) = element_width
                    && self
                        .program_expression_array_element_type(
                            right,
                            &TypingEnvironment::of(environment),
                        )
                        .is_none()
                {
                    let count = SyntaxTerm::ProgramExpression((**right).clone());
                    let count_type = self
                        .elaborator()
                        .step_count_type(&count, &TypingEnvironment::of(environment))?;
                    return Ok(SpecExpression::PointerOffset {
                        pointer: boxed(left)?,
                        elements: Box::new(step_elements(*boxed(right)?, Some(count_type))),
                        byte_width: element_width,
                    });
                }
                Ok(SpecExpression::Subtract(boxed(left)?, boxed(right)?))
            }
            ProgramExpression::Multiply(left, right) => {
                Ok(SpecExpression::Multiply(boxed(left)?, boxed(right)?))
            }
            ProgramExpression::Divide(left, right) => {
                Ok(SpecExpression::Divide(boxed(left)?, boxed(right)?))
            }
            ProgramExpression::Remainder(left, right) => {
                Ok(SpecExpression::Remainder(boxed(left)?, boxed(right)?))
            }
            ProgramExpression::ShiftLeft(left, right) => {
                Ok(SpecExpression::ShiftLeft(boxed(left)?, boxed(right)?))
            }
            ProgramExpression::RustShiftLeft(left, right) => {
                Ok(SpecExpression::RustShiftLeft(boxed(left)?, boxed(right)?))
            }
            ProgramExpression::ShiftRight(left, right) => {
                Ok(SpecExpression::ShiftRight(boxed(left)?, boxed(right)?))
            }
            ProgramExpression::RustShiftRight(left, right) => {
                Ok(SpecExpression::RustShiftRight(boxed(left)?, boxed(right)?))
            }
            ProgramExpression::BitwiseAnd(left, right) => {
                Ok(SpecExpression::BitwiseAnd(boxed(left)?, boxed(right)?))
            }
            ProgramExpression::BitwiseOr(left, right) => {
                Ok(SpecExpression::BitwiseOr(boxed(left)?, boxed(right)?))
            }
            ProgramExpression::BitwiseXor(left, right) => {
                Ok(SpecExpression::BitwiseXor(boxed(left)?, boxed(right)?))
            }
            ProgramExpression::Negate(expression) => Ok(SpecExpression::Negate(boxed(expression)?)),
            ProgramExpression::BitwiseNot(expression) => {
                Ok(SpecExpression::BitwiseNot(boxed(expression)?))
            }
            // Keep scalar operands in the selected environment, including
            // historical range bounds. Raw C evaluation would read live locals
            // under an `at` proposition. Recursive lowering also preserves a
            // byte read's pointee type and a pointer operand's layout width.
            ProgramExpression::Cast {
                expression,
                target_type,
                integer_mode,
                ..
            } if matches!(
                *target_type,
                ProgramType::Int32 | ProgramType::UInt32 | ProgramType::Int64
            ) || *target_type == ProgramType::UInt64
                && (!matches!(environment.current_point, SpecPoint::Current)
                        || environment.current_loop_entry.is_some()
                        // A cast introduced by parameter substitution still
                        // reads a quantified value from its lexical environment.
                        || matches!(expression.as_ref(), ProgramExpression::Variable(name)
                            if name.named_in(&environment.values).is_some())
                        || self.elaborator()
                            .program_expression_pointer_element(expression, &TypingEnvironment::of(environment))
                            .is_some())
                || target_type.is_thin_pointer() =>
            {
                let value = boxed(expression)?;
                Ok(
                    if *integer_mode == crate::kernel::IntegerCastMode::PointerCoercion {
                        SpecExpression::PointerCoercion(value, *target_type)
                    } else {
                        SpecExpression::Cast(value, *target_type)
                    },
                )
            }
            ProgramExpression::Index(base, index) => {
                let element_type = self.known_pointee_type(base, environment)?;
                let pointer = SpecExpression::PointerOffset {
                    pointer: boxed(base)?,
                    elements: boxed(index)?,
                    byte_width: element_type.byte_width(),
                };
                Ok(SpecExpression::MemoryLoad {
                    point: environment.program_read_point(base)?,
                    pointer: Box::new(pointer),
                    value_type: element_type,
                    exact: false,
                })
            }
            // An inline array designates its storage. Decay preserves the
            // complete element type, including a pointer or a nested row.
            ProgramExpression::TypedLoad {
                pointer,
                value_type: ProgramType::Array(element, _),
                ..
            } => Ok(SpecExpression::PointerCoercion(
                boxed(pointer)?,
                element.get().ptr(),
            )),
            ProgramExpression::TypedLoad {
                pointer,
                value_type,
                ..
            } => {
                if let Some(parameter) = aggregate_projection_root(pointer)
                    && self.projects_aggregate(parameter, environment)
                {
                    let mut projection_environment = environment.clone();
                    if let Some(name) = parameter.named() {
                        projection_environment.values.insert(
                            name.to_owned(),
                            SpecExpression::ProgramExpression(ProgramExpression::Variable(
                                parameter.clone(),
                            ))
                            .into(),
                        );
                    }
                    return Ok(SpecExpression::AggregateFieldValue {
                        parameter: parameter.clone(),
                        pointer: Box::new(
                            self.lower_program_expression_to_spec(
                                pointer,
                                &projection_environment,
                            )?,
                        ),
                        value_type: *value_type,
                    });
                }
                Ok(SpecExpression::MemoryLoad {
                    point: environment.program_read_point(pointer)?,
                    pointer: boxed(pointer)?,
                    value_type: *value_type,
                    exact: false,
                })
            }
            ProgramExpression::Load(pointer) => Ok(SpecExpression::MemoryLoad {
                point: environment.program_read_point(pointer)?,
                pointer: boxed(pointer)?,
                value_type: self.known_pointee_type(pointer, environment)?,
                exact: false,
            }),
            // A slice component read at a recorded point, `at(p, s.len())`,
            // reads the slice that point's state names: its operand is
            // lowered there, as a scalar local's read is, since the program
            // expression would read the current state's locals
            // (`design/rust-slice-values.md`, step 3c-i).
            ProgramExpression::SliceLength(slice)
                if environment.reference_state.is_some() || environment.at_function_entry =>
            {
                Ok(SpecExpression::SliceLength(boxed(slice)?))
            }
            ProgramExpression::SliceData(slice)
                if environment.reference_state.is_some() || environment.at_function_entry =>
            {
                Ok(SpecExpression::SliceData(boxed(slice)?))
            }
            expression => {
                let expression = if environment.contract_result_in_scope {
                    substitute_program_expression_in(
                        expression,
                        &ContractSubstitutions::for_contract_result(&BTreeMap::from([(
                            "result".to_string(),
                            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                                crate::kernel::CONTRACT_RESULT,
                            )),
                        )])),
                    )?
                } else {
                    expression.clone()
                };
                Ok(SpecExpression::ProgramExpression(expression))
            }
        }
    }

    /// Add the selected declaration's pointer evidence to a program call.
    pub(super) fn native_function_application(
        &self,
        definition: &ClickFunctionDefinition,
        call: crate::kernel::SpecPureCall,
    ) -> SpecExpression {
        SpecExpression::PureFunctionApplication {
            call,
            pointer_result: self
                .spec_definitions
                .functions
                .pointer_results
                .get(generic_instance_source_name(definition.name()))
                .cloned()
                .flatten(),
            result_object_class: definition.return_object_class().cloned(),
        }
    }

    /// Whether `name` is a name-table entry of the built-in slice or `str`
    /// type, which lowering reads as the kernel's slice operation.
    pub(in crate::surface) fn is_slice_operation(name: &str) -> bool {
        matches!(
            generic_instance_source_name(name),
            crate::surface::RUST_STR_LEN
                | crate::surface::RUST_STR_AS_PTR
                | crate::surface::RUST_STR_AS_BYTES
                | crate::surface::RUST_STR_FROM_UTF8_UNCHECKED
                | crate::surface::RUST_SLICE_LEN
                | crate::surface::RUST_SLICE_AS_PTR
                | crate::surface::RUST_SLICE_FROM_RAW_PARTS
                | crate::surface::RUST_SUBSLICE
        )
    }

    /// Whether an index through the projection root `root` reads the
    /// entry value of a by-value aggregate it names, as it does in the
    /// current state outside a loop's entry.
    pub(super) fn projects_aggregate(
        &self,
        root: &crate::kernel::BindingName,
        environment: &SpecElaborationContext,
    ) -> bool {
        matches!(environment.current_point, SpecPoint::Current)
            && environment.current_loop_entry.is_none()
            // A local that hides the aggregate is what the name means now.
            && !root.named().zip(self.local_type_state).is_some_and(
                |(root, current)| current.locals().hides_parameter(root),
            )
            && (root
                .named()
                .is_some_and(|parameter| self.aggregate_parameters.contains(parameter))
                || self.entry_state.locals().aggregate_layout(root).is_some())
    }

    /// Where the array `array` is read: its pointer, and the state whose
    /// memory holds it.
    pub(super) fn lower_surface_array(
        &mut self,
        array: &crate::surface::SurfaceArray,
        element: ProgramType,
        environment: &SpecElaborationContext,
    ) -> Result<(SpecPoint, SpecExpression), String> {
        use crate::surface::SurfaceArray;
        match array {
            SurfaceArray::Name(name) => self.array_name_location(name, environment),
            SurfaceArray::Old(array) => {
                let entry = self.entry_scope(environment)?;
                self.lower_surface_array(array, element, &entry)
            }
            SurfaceArray::At { selector, array } => {
                if let Some(retained_state) = self.point_environment(selector, environment)? {
                    return self.lower_surface_array(array, element, &retained_state);
                }
                match self.resolve_visit_selector(selector, environment)? {
                    ResolvedProgramPoint::Current => {
                        self.lower_surface_array(array, element, environment)
                    }
                    ResolvedProgramPoint::FunctionEntry => {
                        let entry = self.entry_scope(environment)?;
                        self.lower_surface_array(array, element, &entry)
                    }
                    ResolvedProgramPoint::LoopEntry(loop_index) => {
                        if environment.current_loop_entry != Some(loop_index) {
                            return Err(format!(
                                "`at(loop({loop_index}).entry, ...)` is currently supported only inside that loop's invariant"
                            ));
                        }
                        let (memory, pointer) =
                            self.lower_surface_array(array, element, environment)?;
                        let memory = match memory {
                            SpecPoint::Current => SpecPoint::LoopEntry,
                            memory => memory,
                        };
                        Ok((memory, SpecExpression::LoopEntryState(Box::new(pointer))))
                    }
                }
            }
            // Reads a pointer-valued base: the
            // pointer, where the name it starts from is read.
            SurfaceArray::Pointer(pointer) => Ok((
                environment.term_read_point(pointer)?,
                self.lower_surface_native(pointer, environment)?,
            )),
            // Steps an array: `a - k` moves by
            // `0 - k` elements.
            SurfaceArray::Step {
                array,
                elements,
                backward,
            } => {
                let (point, pointer) = self.lower_surface_array(array, element, environment)?;
                let elements = self.lower_surface_native(elements, environment)?;
                let elements = step_elements(elements, *backward);
                Ok((
                    point,
                    SpecExpression::PointerOffset {
                        pointer: Box::new(pointer),
                        elements: Box::new(elements),
                        byte_width: element.byte_width(),
                    },
                ))
            }
        }
    }

    /// Where the array the name `name` holds is read: its pointer, and the
    /// state whose memory holds it.
    pub(super) fn array_name_location(
        &mut self,
        name: &str,
        environment: &SpecElaborationContext,
    ) -> Result<(SpecPoint, SpecExpression), String> {
        if let Some(array_ref) = environment.array_refs.get(name) {
            return Ok((array_ref.point.clone(), array_ref.pointer.clone()));
        }
        Ok((
            environment.name_read_point(name)?,
            self.lower_program_expression_to_spec(
                &ProgramExpression::Variable((name.to_owned()).into()),
                environment,
            )?,
        ))
    }

    fn pointee_less_program_operand(
        &self,
        operand: &ProgramExpression,
        environment: &SpecElaborationContext,
    ) -> Option<&'static str> {
        self.elaborator()
            .pointee_less_program_operand(operand, &TypingEnvironment::of(environment))
    }

    fn program_expression_array_element_width(
        &self,
        expression: &ProgramExpression,
        environment: &SpecElaborationContext,
    ) -> Result<Option<u32>, String> {
        self.elaborator()
            .program_expression_array_element_width(expression, &TypingEnvironment::of(environment))
    }

    /// The type `*pointer` and `pointer[i]` read at. A pointer without one
    /// (a `void *`, a `Pointer`, or one whose pointee is not known) is
    /// refused rather than read at an invented type.
    fn known_pointee_type(
        &self,
        pointer: &ProgramExpression,
        environment: &SpecElaborationContext,
    ) -> Result<ProgramType, String> {
        self.program_expression_array_element_type(pointer, &TypingEnvironment::of(environment))
            .ok_or_else(
                || match self.pointee_less_program_operand(pointer, environment) {
                    Some(spelling) => pointee_less_access_message(spelling),
                    None => "pointer operation has no known pointee type".to_string(),
                },
            )
    }

    fn program_expression_array_element_type(
        &self,
        expression: &ProgramExpression,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ProgramType> {
        self.declarations()
            .program_expression_array_element_type(expression, typing)
    }

    fn loop_frame_checks(&self, loop_index: usize) -> Result<Vec<LoopEffectCheck>, ClickError> {
        let mut checks: Vec<LoopEffectCheck> = Vec::new();
        // A loop body can only write memory the function owns, so a loop with
        // no clause of its own inherits the function's owned write footprint
        // instead of becoming an unconditional havoc. An owned footprint that
        // is empty -- a contract that only `views` memory -- is an inherited
        // empty footprint, not the absence of one: the loop still may not
        // write any of the memory it can reach, so every viewed cell is framed
        // across it. The inherited claim stays checked at every back edge, so
        // a body that does write outside the footprint fails there.
        if self.loop_resources.contains_key(&loop_index) {
            // A loop that declares its own resources has the shape of a
            // callee: its footprint is the memory it owns, not everything the
            // function owns. The footprint itself is not lowered here: the
            // kernel derives it from the loop's specs at entry and installs
            // it as the check's validated ranges. The claim stays checked at
            // every back edge.
            checks.push(LoopEffectCheck::new_with_origin(
                LoopEffect::Mutable(Vec::new()),
                LoopEffectSpan::Whole,
                LoopEffectOrigin::DeclaredResource,
                Some(format!("loop {loop_index} declared owned resource frame")),
            ));
        } else if self.inherits_resource_derived_frame
            || !self.implicit_contract_mutable_segments.is_empty()
        {
            checks.push(LoopEffectCheck::new_with_origin(
                LoopEffect::Mutable(self.implicit_contract_mutable_segments.to_vec()),
                LoopEffectSpan::Whole,
                LoopEffectOrigin::InheritedResourceDerived,
                Some(format!("loop {loop_index} inherited owned resource frame")),
            ));
        }
        Ok(checks)
    }
}
/// The context the array `root[...]` is read in: where `root` projects a
/// by-value aggregate, one that reads `root` itself rather than a value
/// the clause binds to its spelling.
pub(super) fn aggregate_projection_environment(
    projection: Option<&crate::kernel::BindingName>,
    environment: &SpecElaborationContext,
) -> SpecElaborationContext {
    let mut projection_environment = environment.clone();
    if let Some(parameter) = projection
        && let Some(name) = parameter.named()
    {
        projection_environment.values.insert(
            name.to_owned(),
            SpecExpression::ProgramExpression(ProgramExpression::Variable(parameter.clone()))
                .into(),
        );
    }
    projection_environment
}

/// The element `index` elements past `pointer`, of type `element`: the
/// aggregate's entry value where `projection` projects one, and otherwise
/// the memory of `point`.
pub(super) fn indexed_array_read(
    projection: Option<&crate::kernel::BindingName>,
    point: SpecPoint,
    pointer: SpecExpression,
    index: SpecExpression,
    element: ProgramType,
) -> SpecExpression {
    let pointer = Box::new(SpecExpression::PointerOffset {
        pointer: Box::new(pointer),
        elements: Box::new(index),
        byte_width: element.byte_width(),
    });
    match projection {
        Some(parameter) => SpecExpression::AggregateFieldValue {
            parameter: parameter.clone(),
            pointer,
            value_type: element,
        },
        None => SpecExpression::MemoryLoad {
            point,
            pointer,
            value_type: element,
            exact: false,
        },
    }
}

/// Only direct object projections qualify. Address-taking, casts and loaded
/// pointers keep ordinary C memory semantics.
pub(super) fn aggregate_projection_root(
    expression: &ProgramExpression,
) -> Option<&crate::kernel::BindingName> {
    match expression {
        // A static object is storage, read from memory at the selected
        // state, not a by-value parameter's entry value. The entry state
        // binds it as an aggregate, so name it here rather than there.
        ProgramExpression::Variable(name) if name.static_id().is_some() => None,
        ProgramExpression::Variable(name) => Some(name),
        ProgramExpression::PointerOffsetBytes { pointer, .. }
        | ProgramExpression::Subobject { pointer, .. } => aggregate_projection_root(pointer),
        ProgramExpression::Add(pointer, _) | ProgramExpression::Subtract(pointer, _) => {
            aggregate_projection_root(pointer)
        }
        ProgramExpression::TypedLoad {
            pointer,
            value_type,
            ..
        } if value_type.array_element_type().is_some() => aggregate_projection_root(pointer),
        _ => None,
    }
}

/// The subslice `slice[start..end]` as its bounds and its components: it
/// requires `start <= end <= slice.len()`, its data pointer is
/// `slice.as_ptr() + start` and its length `end - start`. A subslice from the
/// start, `slice[..end]`, requires only `end <= slice.len()`; its data pointer
/// is `slice.as_ptr()` and its length `end`.
fn subslice_parts(
    slice: &SyntaxTerm,
    start: &SyntaxTerm,
    end: &SyntaxTerm,
) -> (SyntaxProposition, SyntaxTerm, SyntaxTerm) {
    let component = |name: &str| SyntaxTerm::Call {
        name: name.to_string(),
        arguments: vec![slice.clone()].into(),
    };
    let at_most = |left: &SyntaxTerm, right: &SyntaxTerm| SyntaxProposition::Comparison {
        left: left.clone(),
        operator: ComparisonOperator::LessEqual,
        right: right.clone(),
    };
    let length = component(crate::surface::RUST_SLICE_LEN);
    let from_start = matches!(start, SyntaxTerm::IntegerLiteral(text) if text == "0")
        || matches!(
            start,
            SyntaxTerm::ProgramExpression(ProgramExpression::Value(_))
        ) && crate::surface::diagnostics::describe_contract_expression(start) == "0u64";
    let data = component(crate::surface::RUST_SLICE_AS_PTR);
    if from_start {
        return (at_most(end, &length), data, end.clone());
    }
    (
        SyntaxProposition::And(
            Box::new(at_most(start, end)),
            Box::new(at_most(end, &length)),
        ),
        SyntaxTerm::Add(Box::new(data), Box::new(start.clone())),
        SyntaxTerm::Subtract(Box::new(end.clone()), Box::new(start.clone())),
    )
}

/// The type a bound value points to: a pointer value's pointee, and any
/// other value's own type's pointee, such as a generated binder bound to its
/// cast to the pointer type its binder declared.
fn bound_value_pointee_type(value: &SpecExpression) -> Option<ProgramType> {
    match value {
        SpecExpression::Value(value) => value.value().pointer()?.program_type().pointee_type(),
        value => spec_expression_click_type(value)?
            .interface_type()?
            .to_kernel_type()
            .pointee_type(),
    }
}

fn spec_expression_click_type(expression: &SpecExpression) -> Option<ClickType> {
    let program_type = match expression {
        SpecExpression::Value(value) => {
            return Some(generics::click_type_from_stored_value(value.retained()));
        }
        SpecExpression::PureFunctionApplication { .. } => expression.declared_program_type()?,
        SpecExpression::LoopEntryState(inner) => {
            return spec_expression_click_type(inner);
        }
        SpecExpression::If { then_branch, .. } => {
            return spec_expression_click_type(then_branch);
        }
        SpecExpression::Let { body, .. } => {
            return spec_expression_click_type(body);
        }
        SpecExpression::SliceLength(_) => ProgramType::UInt64,
        SpecExpression::SliceData(slice) => {
            let wide = spec_expression_click_type(slice)?.interface_type()?;
            return Some(ClickType::Program(wide.slice_element()?.ptr()));
        }
        SpecExpression::SliceFromRawParts { data, .. } => {
            let thin = spec_expression_click_type(data)?.interface_type()?;
            return Some(ClickType::Program(thin.widened()?));
        }
        _ => expression.declared_program_type()?,
    };
    Some(ClickType::Program(InterfaceType::from(program_type)))
}

fn algebraic_kernel_type_arguments(
    application: &AlgebraicTypeApplication,
) -> Result<Vec<AlgebraicValueType>, String> {
    application
        .arguments
        .iter()
        .map(click_type_to_algebraic_value_type)
        .collect()
}

pub(in crate::surface) fn click_type_to_algebraic_value_type(
    click_type: &ClickType,
) -> Result<AlgebraicValueType, String> {
    match click_type {
        ClickType::Resource => Err("Resource is not an algebraic field type".into()),
        ClickType::Proposition | ClickType::Function { .. } => {
            Err("specification function datatype fields are not supported".into())
        }
        ClickType::Parameter(name) => Err(format!("unresolved type parameter `{name}`")),
        ClickType::Program(ty) => Ok(ty.algebraic_value_type()),
        ClickType::Integer => Ok(AlgebraicValueType::Integer),
        ClickType::Algebraic(application) if application.rigid => {
            Ok(AlgebraicValueType::Parameter(application.name.clone()))
        }
        ClickType::Algebraic(application) => Ok(AlgebraicValueType::application(
            application.name.clone(),
            algebraic_kernel_type_arguments(application)?,
        )),
    }
}

/// Project a closed source declaration once, independently of any call's
/// arguments, path state or proof facts.
pub(in crate::surface) fn click_function_signature(
    definition: &ClickFunctionDefinition,
    datatypes: &Result<crate::kernel::DatatypeDeclarations, String>,
) -> Result<crate::kernel::PureFunctionSignature, String> {
    use crate::kernel::{KernelType as K, PureFunctionSignature};
    let value_type = |ty: &ClickType| -> Result<K, String> {
        match ty {
            ClickType::Integer => Ok(K::Integer),
            ClickType::Algebraic(app) => Ok(K::Algebraic(declared_algebraic_type(datatypes, app)?)),
            _ => ty
                .interface_type()
                .map(|t| K::Program(t.to_kernel_type()))
                .ok_or_else(|| {
                    format!(
                        "unresolved value type in pure function `{}`",
                        definition.name()
                    )
                }),
        }
    };
    let parameters = definition
        .parameters()
        .iter()
        .map(|p| {
            let ty = p.click_type();
            if let Some(element) = ty
                .interface_type()
                .and_then(|ty| ty.to_kernel_type().pointee_type())
            {
                return Ok(K::ArrayRef(element));
            }
            if let Some(view) = slice_parameter_view(p) {
                return Ok(K::ArrayRef(view));
            }
            value_type(ty)
        })
        .collect::<Result<Vec<_>, String>>()?;
    let result = value_type(definition.return_type())?;
    PureFunctionSignature::new(definition.name().to_owned(), parameters, result)
}

pub(in crate::surface) fn algebraic_kernel_type(
    environment: &ClickFunctionEnvironment,
    application: &AlgebraicTypeApplication,
) -> Result<AlgebraicType, String> {
    declared_algebraic_type(&environment.datatypes, application)
}

fn declared_algebraic_type(
    datatypes: &Result<crate::kernel::DatatypeDeclarations, String>,
    application: &AlgebraicTypeApplication,
) -> Result<AlgebraicType, String> {
    if application.rigid {
        return Ok(AlgebraicType::parameter(application.name.clone()));
    }
    let arguments = algebraic_kernel_type_arguments(application)?;
    datatypes
        .as_ref()
        .map_err(Clone::clone)?
        .instantiate(&application.name, &arguments)
}

#[cfg(test)]
mod integer_source_quantifier_tests {
    use super::*;
    use crate::kernel::{IntegerTerm, SpecIntegerExpression};

    #[test]
    fn captured_integer_freshness_ignores_unrelated_heap_state() {
        use crate::kernel::{
            Address, AddressBase, AddressOffset, ProgramType, ProgramValue, SpecExpression,
            SpecPoint, SpecPureFunctionArgument, SymbolicMemory,
        };

        let explicit = Variable::produced(crate::kernel::Producer::ProofQuantifier, 2_001);
        let unrelated_heap_variable = Variable(9_000_001);
        let heap_pointer = Address::new(AddressBase::Heap(77), AddressOffset::constant(0));
        let memory = SymbolicMemory::new()
            .with_block(heap_pointer.base.clone(), 4)
            .store(
                heap_pointer,
                crate::kernel::int32(crate::kernel::StoredMachineTerm::variable(
                    crate::kernel::MachineIntegerType::Int32,
                    unrelated_heap_variable,
                )),
            );
        let captured_array = SpecIntegerExpression::PureFunctionApplication {
            call: crate::kernel::SpecPureCall::fixture(
                "captured_array_value".to_string(),
                crate::kernel::KernelType::Integer,
                vec![SpecPureFunctionArgument::ArrayRef {
                    point: Some(SpecPoint::At(crate::kernel::ProgramPoint::of_memory(
                        &memory,
                    ))),
                    pointer: SpecExpression::value(ProgramValue::pointer(Address::null())),
                    element_type: ProgramType::Int32,
                }],
            ),
        };
        let captured_from_machine_load =
            SpecIntegerExpression::FromMachine(Box::new(SpecExpression::MemoryLoad {
                point: SpecPoint::At(crate::kernel::ProgramPoint::of_memory(&memory)),
                pointer: Box::new(SpecExpression::value(
                    ProgramValue::pointer(Address::null()),
                )),
                value_type: ProgramType::Int32,
                exact: false,
            }));
        let captured = SpecIntegerExpression::Add(
            Box::new(SpecIntegerExpression::Term(
                IntegerTerm::var(explicit).into(),
            )),
            Box::new(SpecIntegerExpression::Add(
                Box::new(captured_array),
                Box::new(captured_from_machine_load),
            )),
        );

        assert_eq!(
            max_spec_integer_expression_variable(
                &captured,
                crate::kernel::Producer::ProofQuantifier
            ),
            Some(explicit),
            "freshness must follow explicit expression identities, not cells in an unrelated state"
        );
    }

    #[test]
    fn machine_quantifier_avoids_referenced_native_captures() {
        let file = crate::surface::parse(
            "theorem capture(x: uint64) { ensures forall (z: uint64) { x == z }; }",
        )
        .unwrap();
        let Ensure::Proposition(proposition) = file.theorem_definitions()[0].ensures()[0].ensure()
        else {
            panic!("expected proposition")
        };
        let state = ExecutionState::new();
        for captured_variable in [
            Variable(1_999_999),
            crate::kernel::Variable::produced(crate::kernel::Producer::ProofQuantifier, 0),
            crate::kernel::Variable::produced(crate::kernel::Producer::ProofQuantifier, 17),
        ] {
            let captured = crate::kernel::test_terms::uint64_value(
                crate::kernel::test_terms::uint64_var(captured_variable),
            );
            for embedded in [false, true] {
                let mut proposition = proposition.clone();
                if embedded {
                    let SyntaxProposition::ForAll { body, .. } = &mut proposition else {
                        panic!("expected forall")
                    };
                    let SyntaxProposition::Comparison { left, .. } = body.as_mut() else {
                        panic!("expected comparison")
                    };
                    *left =
                        SyntaxTerm::ProgramExpression(ProgramExpression::value(captured.clone()));
                }
                // The theorem's parameter `x` is typed where it is read.
                let lowered = elaborate_fixed_state_proposition_with_algebraic_and_integer_values(
                    &proposition,
                    BTreeMap::new(),
                    BTreeMap::new(),
                    &state,
                    &state,
                    ProgramValueBindings::new(),
                    [("x".to_string(), captured.clone())].into_iter().collect(),
                    Default::default(),
                    &PersistentBinderMap::default(),
                    None,
                    &RecordedStates::new(),
                    SpecDefinitions::new(
                        &PredicateEnvironment::new(&[]),
                        &ClickFunctionEnvironment::new(&[]),
                    ),
                    BTreeSet::new(),
                    // The theorem declares `x`, as its application does.
                    FixedStateDeclarations {
                        click_parameter_types: BTreeMap::from([(
                            "x".to_string(),
                            ClickType::Program(crate::languages::interface::InterfaceType::UInt64(
                                crate::languages::c::target::LongRank::Long,
                            )),
                        )]),
                        ..Default::default()
                    },
                    None,
                );
                let lowered = lowered.unwrap();
                let SpecProposition::ForAllMachineInteger { variable, body, .. } = lowered else {
                    panic!("expected machine forall")
                };
                assert_ne!(variable, captured_variable);
                let SpecProposition::Comparison { left, right, .. } = *body else {
                    panic!("expected native comparison")
                };
                assert_eq!(left, SpecExpression::value(captured.clone()));
                assert_eq!(
                    right,
                    SpecExpression::value(crate::kernel::test_terms::uint64_value(
                        crate::kernel::test_terms::uint64_var(variable)
                    ))
                );
            }
        }
    }

    #[test]
    fn integer_quantifier_is_its_own_producer_and_avoids_caller_bindings() {
        let file = crate::surface::parse(
            "theorem capture(x: Integer) { ensures forall (z: Integer) { x == z }; }",
        )
        .unwrap();
        let Ensure::Proposition(proposition) = file.theorem_definitions()[0].ensures()[0].ensure()
        else {
            panic!("expected proposition")
        };
        let state = ExecutionState::new().with_population_creation_tracking();

        // An execution identity cannot collide with a quantifier variable.
        // The first quantifier identity is also captured here to ensure the
        // binder advances past caller data.
        for captured_variable in [
            Variable(1_999_999),
            crate::kernel::Variable::produced(crate::kernel::Producer::ProofQuantifier, 0),
        ] {
            let integer_values = [(
                "x".to_string(),
                SpecIntegerExpression::Term(IntegerTerm::var(captured_variable).into()),
            )]
            .into_iter()
            .collect();
            let lowered = elaborate_fixed_state_proposition_with_algebraic_and_integer_values(
                proposition,
                BTreeMap::new(),
                BTreeMap::new(),
                &state,
                &state,
                ProgramValueBindings::new(),
                ProgramValueBindings::new(),
                Default::default(),
                &integer_values,
                None,
                &RecordedStates::new(),
                SpecDefinitions::new(
                    &PredicateEnvironment::new(&[]),
                    &ClickFunctionEnvironment::new(&[]),
                ),
                BTreeSet::new(),
                Default::default(),
                None,
            )
            .unwrap();
            let SpecProposition::ForAllInteger { variable, body, .. } = lowered else {
                panic!("expected Integer forall")
            };
            assert_ne!(variable, captured_variable);
            assert_eq!(
                variable.producer(),
                Some(crate::kernel::Producer::ProofQuantifier),
                "quantifier variable {variable:?} must be the lowering's own producer"
            );
            let SpecProposition::IntegerComparison {
                left: SpecIntegerExpression::Term(left),
                right: SpecIntegerExpression::Term(right),
                ..
            } = *body
            else {
                panic!("expected Integer comparison")
            };
            assert_eq!(left.as_variable(), Some(captured_variable));
            assert_eq!(right.as_variable(), Some(variable));
        }
    }
}

#[cfg(test)]
mod quantifier_capture_scaling_tests {
    include!(
        "../../scaling_tests/surface/lowering/annotations/quantifier_capture_scaling_tests.rs"
    );
}

#[cfg(test)]
mod old_aggregate_tests;

thread_local! {
    /// Why a function's contract could not be lowered for opaque use: the
    /// first clause's lowering error, by function name. A diagnostic only;
    /// the verdict is the contract's own.
    static OPAQUE_CONTRACT_REFUSALS: std::cell::RefCell<BTreeMap<String, ClickError>> =
        const { std::cell::RefCell::new(BTreeMap::new()) };
}

fn clear_opaque_contract_refusal(function: &str) {
    OPAQUE_CONTRACT_REFUSALS.with(|refusals| {
        refusals.borrow_mut().remove(function);
    });
}

fn note_opaque_contract_refusal(function: &str, error: ClickError) {
    OPAQUE_CONTRACT_REFUSALS.with(|refusals| {
        refusals
            .borrow_mut()
            .entry(function.to_string())
            .or_insert(error);
    });
}

/// Notes a clause no call can use, such as one
/// `proposition_supported_in_opaque_contract` refuses.
fn note_clause_unusable_at_a_call(function: &str) {
    note_opaque_contract_refusal(
        function,
        ClickError::new(
            "a clause uses `at(...)`, a type test or another form that a call cannot take from a contract",
        ),
    );
}

/// Preserve the first clause's cause and add the opaque-use site.
pub(in crate::surface) fn opaque_contract_refusal(function: &str, message: String) -> ClickError {
    let error = OPAQUE_CONTRACT_REFUSALS.with(|refusals| match refusals.borrow().get(function) {
        Some(reason) => reason.clone().with_context(message),
        None => ClickError::new(message),
    });
    // A clause's own classified error keeps its kind.
    let error = match (error.kind(), error.proof_refusal()) {
        (crate::surface::ClickErrorKind::Proof, None) => {
            error.with_kind(crate::surface::ClickErrorKind::Unsupported)
        }
        _ => error,
    };
    error.at_declaration(function)
}

/// One step of a read through a call's parameter, `R.parameter(v).f[i]`.
#[derive(Clone, Copy, Debug)]
pub(in crate::surface) enum RegionParameterAccess<'a> {
    Field(&'a str),
    Index(&'a SyntaxTerm),
}

/// The call region, parameter and accesses of `expression` when it reads
/// through `R.parameter(v)`: a chain of fields and indexes rooted there.
/// The lowered `value` cast to `target_type` under the cast's integer
/// rule.
pub(super) fn cast_to_spec(
    value: SpecExpression,
    target_type: ProgramType,
    integer_mode: crate::kernel::IntegerCastMode,
) -> SpecExpression {
    if integer_mode == crate::kernel::IntegerCastMode::PointerCoercion {
        SpecExpression::PointerCoercion(Box::new(value), target_type)
    } else if integer_mode == crate::kernel::IntegerCastMode::ResultConversion {
        // A pure function's body is at its result type (G2).
        SpecExpression::Cast(Box::new(value.at_machine_type(target_type)), target_type)
    } else {
        SpecExpression::Cast(Box::new(value), target_type)
    }
}

/// Declarations of theorem parameters visible in a fixed-state clause.
#[derive(Default)]
pub(in crate::surface) struct FixedStateDeclarations {
    pub(in crate::surface) at_exceptional_exit: bool,
    pub(in crate::surface) click_parameter_types: BTreeMap<String, ClickType>,
    /// The resource each `Resource` parameter of a theorem an application
    /// instantiates is bound to: the resource its argument names.
    pub(in crate::surface) resource_values: PersistentBinderMap<crate::kernel::Resource>,
    /// Proof-local machine values bound by name, shadowing the program's.
    pub(in crate::surface) local_values: PersistentBinderMap<SpecExpression>,
    /// See [`SpecElaborationContext::arrays_at_different_states`].
    pub(in crate::surface) arrays_at_different_states: bool,
    /// The state the clause reads, when it is not the lowering state.
    pub(in crate::surface) read_point: Option<SpecPoint>,
}

/// The unsized target of a slice parameter, which its argument views at a
/// state as an array argument views its elements.
fn slice_parameter_view(parameter: &FunctionParameter) -> Option<ProgramType> {
    let ty = parameter.click_type().interface_type()?.to_kernel_type();
    ty.is_slice_pointer().then(|| ty.pointee()).flatten()
}

/// A lowered argument as its parameter takes it: an object pointer's with
/// its object class.
/// A native argument `value` at the C-valued parameter `parameter`: coerced
/// to an untyped pointer parameter's type, or converted to a scalar one's,
/// and a scalar at its parameter's machine type (G2).
fn native_parameter_argument(
    parameter: &FunctionParameter,
    value: SpecExpression,
) -> crate::kernel::SpecPureFunctionArgument {
    let value = match pure_function_parameter_conversion(parameter) {
        Some((target, crate::kernel::IntegerCastMode::PointerCoercion)) => {
            SpecExpression::PointerCoercion(Box::new(value), target)
        }
        // A Boolean match binding already carries its type as a cast.
        // Keep that single cast so a known-constructor match can retain its arms.
        Some((ProgramType::Bool, _))
            if matches!(value, SpecExpression::Cast(_, ProgramType::Bool)) =>
        {
            value
        }
        Some((target, _)) => SpecExpression::Cast(Box::new(value), target),
        None => value,
    };
    let value = match parameter.click_type() {
        ClickType::Program(interface_type) => {
            value.at_machine_type(interface_type.to_kernel_type())
        }
        _ => value,
    };
    crate::kernel::SpecPureFunctionArgument::Value(value)
}

/// The memory resource from `start` to `end` of `base`, `element_width`
/// bytes an element, or the one cell at `start` without computing
/// `start + 1`.
fn saved_memory_resource(
    base: SpecExpression,
    start: SpecExpression,
    end: Option<SpecExpression>,
    element_width: u32,
) -> SpecResource {
    match end {
        Some(end) => SpecResource::Memory {
            base,
            start,
            end,
            element_width,
        },
        None => SpecResource::Memory {
            base: SpecExpression::PointerOffset {
                pointer: Box::new(base),
                elements: Box::new(start),
                byte_width: element_width,
            },
            start: SpecExpression::int32_literal(0),
            end: SpecExpression::int32_literal(1),
            element_width,
        },
    }
}

/// The declared resource `name` of `kind` applied to `arguments`.
fn declared_resource(
    kind: ResourceKind,
    name: &str,
    arguments: Vec<SpecExpression>,
    moment: Option<crate::kernel::SpecResourceMoment>,
) -> SpecResource {
    match kind {
        ResourceKind::Composite => SpecResource::Composite {
            name: name.to_string(),
            arguments,
            moment,
        },
        ResourceKind::Token => SpecResource::Token {
            name: name.to_string(),
            arguments,
        },
    }
}

fn object_pointer_argument(
    parameter: &FunctionParameter,
    lowered: crate::kernel::SpecPureFunctionArgument,
) -> crate::kernel::SpecPureFunctionArgument {
    match parameter.pointer_object_class() {
        Some(object_class) => crate::kernel::SpecPureFunctionArgument::ObjectPointer {
            argument: Box::new(lowered),
            object_class,
        },
        None => lowered,
    }
}

/// A call with immediate Integer arguments can use its value producer
/// directly. Other arguments keep their selected signature until evaluation.
pub(super) fn integer_function_application(
    call: crate::kernel::SpecPureCall,
) -> crate::kernel::SpecIntegerExpression {
    use crate::kernel::SpecIntegerExpression;
    let expression = SpecIntegerExpression::PureFunctionApplication { call };
    if let Some(term) = spec_integer_to_term(&expression) {
        SpecIntegerExpression::Term(term.into())
    } else {
        expression
    }
}

/// `truncating_quotient(left, right)`, or `truncating_remainder` when
/// `remainder`, of lowered Integer operands.
pub(super) fn integer_truncation(
    remainder: bool,
    left: crate::kernel::SpecIntegerExpression,
    right: crate::kernel::SpecIntegerExpression,
) -> Result<crate::kernel::SpecIntegerExpression, String> {
    use crate::kernel::SpecIntegerExpression;
    // Only a pure, nonzero constant divisor removes the domain check.
    // Deferred operand effects must survive surrounding simplification.
    if let (SpecIntegerExpression::Term(a), SpecIntegerExpression::Term(b)) = (&left, &right)
        && b.as_constant()
            .is_some_and(|b| b != &num_bigint::BigInt::from(0))
    {
        check_integer_lowering_work(integer_root_work(a).saturating_mul(integer_root_work(b)))?;
        return construct_integer_operation(
            if remainder {
                crate::kernel::KernelIntegerOperator::TruncatingRemainder
            } else {
                crate::kernel::KernelIntegerOperator::TruncatingQuotient
            },
            vec![a.shared().clone(), b.shared().clone()],
        );
    }
    Ok(if remainder {
        SpecIntegerExpression::TruncatingRemainder(Box::new(left), Box::new(right))
    } else {
        SpecIntegerExpression::TruncatingQuotient(Box::new(left), Box::new(right))
    })
}

/// The Integer value of the lowered machine integer `argument`, as
/// `to_integer` reads it.
pub(super) fn machine_value_to_integer(
    argument: SpecExpression,
) -> Result<crate::kernel::SpecIntegerExpression, String> {
    use crate::kernel::SpecIntegerExpression;
    if let SpecExpression::Value(value) = &argument {
        let destination = crate::kernel::MachineIntegerType::from_program_type(
            value.program_type(),
        )
        .ok_or_else(|| "to_integer expects a signed or unsigned machine integer".to_string())?;
        let numeric = value.retained().numeric_value();
        let (_, operand) = numeric
            .value()
            .written_machine()
            .ok_or_else(|| "to_integer expects a signed or unsigned machine integer".to_string())?;
        return operand
            .observe(destination)
            .map(|term| SpecIntegerExpression::Term(term.into()))
            .ok_or_else(|| "invalid machine integer representation".to_string());
    }
    Ok(SpecIntegerExpression::FromMachine(Box::new(argument)))
}

pub(in crate::surface) fn region_parameter_read(
    expression: &SyntaxTerm,
) -> Option<(&CodeRegionRef, &str, Vec<RegionParameterAccess<'_>>)> {
    if !matches!(
        expression,
        SyntaxTerm::Field { .. } | SyntaxTerm::Index(..) | SyntaxTerm::ArrayIndex { .. }
    ) {
        return None;
    }
    let mut accesses = Vec::new();
    let mut current = expression;
    loop {
        match current {
            SyntaxTerm::Field { base, field, .. } => {
                accesses.push(RegionParameterAccess::Field(field.as_str()));
                current = base;
            }
            SyntaxTerm::Index(base, index) => {
                accesses.push(RegionParameterAccess::Index(index));
                current = base;
            }
            SyntaxTerm::ArrayIndex { base, indexes, .. } => {
                accesses.extend(indexes.iter().rev().map(RegionParameterAccess::Index));
                current = base;
            }
            SyntaxTerm::RegionParameter { region, name } => {
                accesses.reverse();
                return Some((region, name.as_str(), accesses));
            }
            _ => return None,
        }
    }
}

fn region_result_read(
    expression: &SyntaxTerm,
) -> Option<(&CodeRegionRef, Vec<RegionParameterAccess<'_>>)> {
    let mut accesses = Vec::new();
    let mut current = expression;
    loop {
        match current {
            SyntaxTerm::Field { base, field, .. } => {
                accesses.push(RegionParameterAccess::Field(field));
                current = base;
            }
            SyntaxTerm::Index(base, index) => {
                accesses.push(RegionParameterAccess::Index(index));
                current = base;
            }
            SyntaxTerm::RegionResult(region) if !accesses.is_empty() => {
                accesses.reverse();
                return Some((region, accesses));
            }
            _ => return None,
        }
    }
}

/// A literal element index, as written or as a C constant.
fn literal_element_index(index: &SyntaxTerm) -> Option<u32> {
    match index {
        SyntaxTerm::IntegerLiteral(value) => value.parse().ok(),
        SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) => {
            use crate::kernel::{MachineIntegerType as M, WrittenMachineLeaf::Literal};
            let (M::Int32 | M::UInt32 | M::Int64 | M::UInt64, word) =
                value.value().written_machine()?
            else {
                return None;
            };
            let Literal(M::Int32 | M::UInt32 | M::Int64 | M::UInt64, bits) =
                word.written_input_view().written_leaf()?
            else {
                return None;
            };
            u32::try_from(bits).ok()
        }
        _ => None,
    }
}

/// A member offset as byte elements of a pointer offset: its number, or a
/// symbolic layout's 64-bit `offsetof` term. A pointer offset reads an `int32`
/// number as signed, so an offset of 2 GiB or more is a `uint64` one.
fn layout_offset_elements(bytes: crate::kernel::LayoutOffset) -> SpecExpression {
    match bytes {
        crate::kernel::LayoutOffset::Bytes(bytes) if i32::try_from(bytes).is_err() => {
            SpecExpression::uint64_literal(u64::from(bytes))
        }
        crate::kernel::LayoutOffset::Bytes(bytes) => SpecExpression::int32_literal(bytes),
        crate::kernel::LayoutOffset::Field(layout, field) => layout.offset_spec_expression(field),
    }
}

/// A struct value's type and its fields' expressions, `pair::pair(a, b)` as
/// `("pair", [a, b])`, seeing through `old`, `exact` and `at`, which read
/// each field at their point.
fn struct_constructor_fields(expression: &SyntaxTerm) -> Option<(String, Vec<SyntaxTerm>)> {
    match expression {
        SyntaxTerm::AlgebraicConstructor {
            algebraic_type,
            variant,
            arguments,
        } if algebraic_type.name() == variant && algebraic_type.arguments().is_empty() => {
            Some((variant.clone(), arguments.clone()))
        }
        SyntaxTerm::Old(inner) => {
            let (name, fields) = struct_constructor_fields(inner)?;
            Some((
                name,
                fields
                    .into_iter()
                    .map(|field| SyntaxTerm::Old(Box::new(field)))
                    .collect(),
            ))
        }
        SyntaxTerm::Exact(inner) => {
            let (name, fields) = struct_constructor_fields(inner)?;
            Some((
                name,
                fields
                    .into_iter()
                    .map(|field| SyntaxTerm::Exact(Box::new(field)))
                    .collect(),
            ))
        }
        SyntaxTerm::At {
            selector,
            expression,
        } => {
            let (name, fields) = struct_constructor_fields(expression)?;
            Some((
                name,
                fields
                    .into_iter()
                    .map(|field| SyntaxTerm::At {
                        selector: selector.clone(),
                        expression: Box::new(field),
                    })
                    .collect(),
            ))
        }
        _ => None,
    }
}

/// Whether `expression` is a reference to `binder`: a written name's
/// `Binding`, or a generated one's program variable.
fn contract_expression_names_binder(expression: &SyntaxTerm, binder: &SurfaceBinder) -> bool {
    match expression {
        SyntaxTerm::Binding(name) => binder == name,
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) => {
            *name == binder.kernel_name()
        }
        _ => false,
    }
}

/// Refuses a read of the object the call at `region` receives as its
/// by-value parameter `name` where that object does not live
/// (`TypeScope::object_lives`). The object lives only while the call runs,
/// so the read is written at the call's entry.
fn region_parameter_lives(
    region: &CodeRegionRef,
    name: &str,
    object: &crate::kernel::BindingName,
    environment: &SpecElaborationContext,
) -> Result<(), String> {
    if typing_environment::TypeScope::object_lives(environment, object) {
        return Ok(());
    }
    Err(region_parameter_not_live_message(region, name))
}

/// The refusal of a read of the object the call at `region` receives as its
/// by-value parameter `name` where that object does not live.
pub(super) fn region_parameter_not_live_message(region: &CodeRegionRef, name: &str) -> String {
    let call = diagnostics::describe_code_region_ref(region);
    format!(
        "`{call}.parameter({name})` is the object the call receives, which lives only while the call runs; read it at the call's entry, as `at({call}.entry, ...)`"
    )
}

/// Whether `name` is one local at both the earlier `state` and `current`, so
/// that its value now answers where it had none yet. Constant work.
fn is_the_same_local(state: &ExecutionState, current: &ExecutionState, name: &str) -> bool {
    state.locals().visible_local_declaration(name)
        == current.locals().visible_local_declaration(name)
}

/// Whether `name` is a local of `current` and means another object at the
/// earlier `state`: a parameter, a global or an outer local that the local
/// hides from its declaration on. What the name is now is then not what it
/// was there. Constant work.
pub(in crate::surface) fn names_another_object_before(
    state: &ExecutionState,
    current: &ExecutionState,
    name: &str,
) -> bool {
    current.locals().hides_parameter(name)
        && state.locals().binds(name)
        && !is_the_same_local(state, current, name)
}

/// Drop from `values`, the names a clause binds, each local of `current`
/// that names another object at the earlier `state`.
pub(in crate::surface) fn drop_locals_naming_another_object(
    values: &mut PersistentBinderMap<SpecBinding>,
    state: &ExecutionState,
    current: &ExecutionState,
) {
    let hidden = values
        .iter()
        .filter_map(|(name, binding)| {
            let name = name.written()?;
            if !names_another_object_before(state, current, name) {
                return None;
            }
            // A binder of the clause with the same spelling is not the
            // local, and stays.
            let value = current
                .locals()
                .get(name)
                .map(|value| value.clone().into_value())
                .or_else(|| current.held_local_value(name).map(Into::into))?;
            matches!(binding, SpecBinding::Expression(bound)
                if *bound == SpecExpression::value(value))
            .then(|| name.to_owned())
        })
        .collect::<Vec<_>>();
    for name in hidden {
        values.remove(name.as_str());
    }
}

/// The lowering context at the recorded state `selector` names, for
/// `at(selector, ..)`; `None` when no state is recorded there.
/// The elaboration context of a state a proof recorded under `selector`:
/// its locals are fixed values and its memory is fixed, so the kernel
/// lowers loads there exactly as the proof observed them.
fn point_environment(
    selector: &ProgramPointSelector,
    environment: &SpecElaborationContext,
    retained_states: Option<&RecordedStates>,
    entry_values: &ProgramValueBindings,
    current: Option<&ExecutionState>,
    capture_referenced_names: Option<&BTreeSet<String>>,
) -> Result<Option<SpecElaborationContext>, String> {
    let Some(state) = retained_states.and_then(|retained_states| retained_states.get(selector))
    else {
        return Ok(None);
    };
    // A local that hides a parameter at that state takes its name even
    // before it holds a value. The entry values also hold a local's own later
    // value, which is not the hidden parameter's, and stays.
    let hidden_parameters = entry_values
        .iter_retained()
        .filter(|(name, value)| {
            state.locals().hides_parameter(name)
                && !current.is_some_and(|current| {
                    is_the_same_local(state, current, name)
                        && current.locals().get(name.as_str()).is_some_and(|own| {
                            crate::kernel::RetainedProgramValue::from(own.clone().into_value())
                                == **value
                        })
                })
        })
        .map(|(name, _)| name)
        .collect::<Vec<_>>();
    let at_state = |mut values: PersistentBinderMap<SpecBinding>| -> Result<_, String> {
        if let Some(current) = current {
            drop_locals_naming_another_object(&mut values, state, current);
        }
        // A parameter reads as its entry value at any state that does not
        // bind it as a local, which is every state taken before its first
        // statement. The context's own binding is the current value, and a
        // mark taken before a reassignment used to read the value after it.
        values.extend(
            entry_values
                .iter_retained()
                .map(|(name, value)| (name.clone(), SpecExpression::value(value.clone()).into())),
        );
        for name in &hidden_parameters {
            values.remove(name.as_str());
        }
        if let Some(names) = &capture_referenced_names {
            for name in names.iter() {
                check_integer_lowering_work(1)?;
                if let Some(value) = state
                    .locals()
                    .get(name)
                    .map(|value| value.clone().into_value())
                    .or_else(|| state.held_local_value(name).map(Into::into))
                    .or_else(|| {
                        // Aggregates are address-backed places, not entries in
                        // object_values. A recorded private parameter must
                        // override the caller-image entry binding even after
                        // the live parameter has left scope.
                        let layout = state.locals().aggregate_layout(name)?;
                        if matches!(layout.value_type(), Some(ProgramType::Parameter(_))) {
                            return None;
                        }
                        Some(
                            ProgramValue::typed_pointer(
                                state.locals().aggregate_object_pointer(name)?.clone(),
                                layout.address_type(),
                            )
                            .into(),
                        )
                    })
                {
                    values.insert(name.clone(), SpecExpression::value(value).into());
                }
            }
        } else {
            values.extend(state.locals().object_values().filter_map(|(name, value)| {
                Some((
                    state.locals().active_source_name(name)?.to_owned(),
                    SpecExpression::value(value.clone().into_value()).into(),
                ))
            }));
            // A local that keeps its value in memory is named by the read of
            // its object in the state's memory.
            values.extend(
                state
                    .locals()
                    .held_value_locals()
                    .filter_map(|(name, _, _)| {
                        Some((
                            state.locals().active_source_name(name)?.to_owned(),
                            SpecExpression::value(state.held_local_value(name)?).into(),
                        ))
                    }),
            );
        }
        Ok(values)
    };
    let program_values = environment
        .program_values
        .clone()
        .map(&at_state)
        .transpose()?;
    let mut values = at_state(environment.values.clone())?;
    // A proof local's captured value is the same in every state.
    for (name, value) in environment.proof_local_values.iter() {
        values.insert(name.clone(), value.clone().into());
    }
    let mut array_refs = environment
        .array_refs
        .iter()
        .filter(|(name, _)| {
            !name
                .written()
                .zip(current)
                .is_some_and(|(name, current)| names_another_object_before(state, current, name))
        })
        .map(|(name, array_ref)| {
            (
                name.clone(),
                SpecArrayRef {
                    point: SpecPoint::At(state.program_point()),
                    pointer: array_ref.pointer.clone(),
                    element_type: array_ref.element_type,
                },
            )
        })
        .collect::<BTreeMap<_, _>>();
    for name in &hidden_parameters {
        array_refs.remove(&SurfaceBinder::from(name.as_str()));
    }
    if let Some(names) = &capture_referenced_names {
        for name in names.iter() {
            check_integer_lowering_work(1)?;
            if let Some((value, element_type)) = state.locals().array_object_value(name) {
                array_refs.insert(
                    name.clone().into(),
                    SpecArrayRef {
                        point: SpecPoint::At(state.program_point()),
                        pointer: SpecExpression::value(value),
                        element_type,
                    },
                );
            }
        }
    } else {
        array_refs.extend(state.locals().array_object_values().filter_map(
            |(name, value, element_type)| {
                Some((
                    SurfaceBinder::from(state.locals().active_source_name(name)?),
                    SpecArrayRef {
                        point: SpecPoint::At(state.program_point()),
                        pointer: SpecExpression::value(value),
                        element_type,
                    },
                ))
            },
        ));
    }
    for (name, _) in environment.proof_local_values.iter() {
        array_refs.remove(name);
    }
    let array_refs = array_refs.into_iter().collect::<PersistentBinderMap<_>>();
    Ok(Some(SpecElaborationContext {
        values,
        program_values,
        program_arrays: environment
            .program_arrays
            .as_ref()
            .map(|_| (array_refs.clone(), PersistentBinderMap::default())),
        captured_names: environment.captured_names.clone(),
        integer_values: environment.integer_values.clone(),
        algebraic_values: environment.algebraic_values.clone(),
        array_refs,
        resource_values: environment.resource_values.clone(),
        // The state's own memory is the memory here; an outer
        // binding's state does not reach into it.
        array_points: PersistentBinderMap::default(),
        arrays_at_different_states: environment.arrays_at_different_states,
        current_point: SpecPoint::At(state.program_point()),
        current_loop_entry: None,
        function_contract: false,
        at_function_entry: false,
        reference_state: Some(state.clone()),
        call_result_point: Some(selector.clone()),
        contract_result_in_scope: environment.contract_result_in_scope,
        at_exceptional_exit: false,
        contract_result: environment.contract_result.clone(),
        contract_exception_type: environment.contract_exception_type,
        checking_definedness: environment.checking_definedness,
        hides_declarations: environment.hides_declarations,
        proof_local_values: environment.proof_local_values.clone(),
    }))
}

/// `read`, the lowered operand of `exact(place)`, as its cell's exact
/// value; refused where it is not a memory read of a supported cell type.
pub(super) fn exact_memory_read(
    read: SpecExpression,
    place: &str,
) -> Result<SpecExpression, String> {
    fn exact_read(read: SpecExpression) -> Result<SpecExpression, SpecExpression> {
        match read {
            SpecExpression::MemoryLoad {
                point,
                pointer,
                value_type,
                ..
            } if exact_readable_type(value_type) => Ok(SpecExpression::MemoryLoad {
                point,
                pointer,
                value_type,
                exact: true,
            }),
            // A loop-entry read keeps its state selector.
            SpecExpression::LoopEntryState(inner) => match exact_read(*inner) {
                Ok(read) => Ok(SpecExpression::LoopEntryState(Box::new(read))),
                Err(inner) => Err(SpecExpression::LoopEntryState(Box::new(inner))),
            },
            other => Err(other),
        }
    }
    match exact_read(read) {
        Ok(read) => Ok(read),
        Err(SpecExpression::MemoryLoad { .. }) => Err(format!(
            "`exact` does not support the cell type of `{place}`"
        )),
        Err(_) => Err(format!(
            "`exact` takes a memory read, such as `p[i]` or `h->next`; `{place}` is not one"
        )),
    }
}

/// A read of a field of a region's record result, with whether it reads
/// through a pointer result: an aggregate result is read in its storage
/// at the producer's exit; a pointer to a record is read through, here.
/// Other pointer results keep their usual indexing, and with no
/// execution there is none.
#[allow(clippy::type_complexity)]
pub(super) fn region_result_record_read<'t>(
    retained_states: Option<&RecordedStates>,
    expression: &'t SyntaxTerm,
) -> Result<Option<(&'t CodeRegionRef, Vec<RegionParameterAccess<'t>>, bool)>, String> {
    let Some((region, accesses)) = region_result_read(expression) else {
        return Ok(None);
    };
    let Some(retained_states) = retained_states else {
        return Ok(None);
    };
    let index = retained_states.result_region_index(region)?;
    let layout = retained_states.source_layout.as_ref();
    if layout.is_some_and(|layout| layout.is_aggregate_result(index)) {
        return Ok(Some((region, accesses, false)));
    }
    if layout.is_some_and(|layout| layout.is_pointee_result(index))
        && matches!(accesses.first(), Some(RegionParameterAccess::Field(_)))
    {
        return Ok(Some((region, accesses, true)));
    }
    Ok(None)
}

/// The typed load a region result read resolves to, and the producer's
/// exit it is read at for an aggregate result; one through a pointer
/// result is read in the state in scope.
pub(super) fn resolve_region_result_read(
    retained_states: Option<&RecordedStates>,
    region: &CodeRegionRef,
    accesses: &[RegionParameterAccess<'_>],
    through_pointer: bool,
) -> Result<(ProgramExpression, Option<ProgramPointSelector>), String> {
    let retained_states =
        retained_states.ok_or("aggregate result requires a function execution")?;
    let index = retained_states.result_region_index(region)?;
    let layout = retained_states
        .source_layout
        .as_ref()
        .ok_or("aggregate result requires a source layout")?;
    let (offset_bytes, value_type) =
        region_result_field(layout, index, region, accesses, through_pointer)?;
    region_result_field_load(
        retained_states,
        region,
        offset_bytes,
        value_type,
        through_pointer,
    )
}

/// The byte offset and type of the C field `accesses` select in the record
/// the call at `index` (spelled `region`) returns, or, `through_pointer`,
/// in the record its pointer result points at: what a read through that
/// result loads, from the program alone.
pub(super) fn region_result_field(
    layout: &crate::surface::lowering::source_layout::SourceExecutionLayout,
    index: usize,
    region: &CodeRegionRef,
    accesses: &[RegionParameterAccess<'_>],
    through_pointer: bool,
) -> Result<(crate::kernel::LayoutOffset, ProgramType), String> {
    let mut path = String::new();
    for access in accesses {
        match access {
            RegionParameterAccess::Field(name) => {
                if !path.is_empty() {
                    path.push('.');
                }
                path.push_str(name);
            }
            RegionParameterAccess::Index(index) => {
                let i = literal_element_index(index)
                    .ok_or("aggregate result array fields require a literal index")?;
                path.push_str(&format!("[{i}]"));
            }
        }
    }
    let field_of = |path: &str| {
        if through_pointer {
            layout.pointee_result_field(index, path)
        } else {
            layout.aggregate_result_field(index, path)
        }
    };
    let (field, element) = match field_of(&path) {
        Some(field) => (field, None),
        None => {
            let Some((last, _)) = accesses.split_last() else {
                unreachable!()
            };
            let RegionParameterAccess::Index(position) = last else {
                return Err(format!(
                    "`{}.result` has no aggregate field `{path}`",
                    diagnostics::describe_code_region_ref(region)
                ));
            };
            let position = literal_element_index(position)
                .ok_or("aggregate result array fields require a literal index")?;
            let cut = path.rfind('[').expect("indexed path");
            let field = field_of(&path[..cut])
                .ok_or_else(|| format!("aggregate result has no field `{}`", &path[..cut]))?;
            (field, Some(position))
        }
    };
    let (offset, value_type) = match element {
        Some(position) => {
            let (element, count) = field
                .program_type()
                .array_parts()
                .ok_or("result field is not an array")?;
            if position >= count {
                return Err(format!("result array field has {count} elements"));
            }
            (
                field
                    .offset()
                    .bytes()
                    .and_then(|base| base.checked_add(position.checked_mul(element.byte_width())?))
                    .ok_or("aggregate result array element needs a concrete byte offset")?
                    .into(),
                element,
            )
        }
        None => (field.offset(), field.program_type()),
    };
    if value_type.array_parts().is_some() {
        return Err("read an element of the aggregate result array field".into());
    }
    Ok((offset, value_type))
}

/// The typed load of `value_type` `offset_bytes` into the record the call
/// `region` returned, through its recorded result pointer, and the
/// producer's exit it is read at for an aggregate result; one through a
/// pointer result is read in the state in scope.
pub(super) fn region_result_field_load(
    retained_states: &RecordedStates,
    region: &CodeRegionRef,
    offset_bytes: crate::kernel::LayoutOffset,
    value_type: ProgramType,
    through_pointer: bool,
) -> Result<(ProgramExpression, Option<ProgramPointSelector>), String> {
    let index = retained_states.result_region_index(region)?;
    let pointer = retained_states
        .region_result_value(region)?
        .into_native_compat();
    let read = ProgramExpression::TypedLoad {
        pointer: Box::new(crate::kernel::program_expression::pointer_offset_bytes(
            ProgramExpression::value(pointer),
            offset_bytes,
        )),
        value_type,
        volatile: false,
        pointee_constant: false,
        access_class: None,
        source: Default::default(),
    };
    let exit = (!through_pointer).then_some({
        ProgramPointSelector::ProgramPoint(ProgramPointRef {
            region: CodeRegionRef::Region(index),
            kind: ProgramPointKind::Exit,
        })
    });
    Ok((read, exit))
}

/// The model field a read of the view a call's reference parameter binds
/// names, `call(f, k).parameter(s).field`: the field of the instance the
/// binding produced, read in the state in scope as a binder's field is.
/// `None` when `name` is no reference parameter the call binds, for the
/// by-value reading. Each step is one keyed lookup, and the field one
/// lookup by name in the instance's schema.
pub(super) fn resolve_region_view_read(
    retained_states: Option<&RecordedStates>,
    region: &CodeRegionRef,
    name: &str,
    accesses: &[RegionParameterAccess<'_>],
) -> Option<Result<crate::surface::ResourceFieldAccess, String>> {
    let instance = match retained_states?.region_view(region, name)? {
        Ok(instance) => instance,
        Err(message) => return Some(Err(message)),
    };
    let spelled = format!(
        "{}.parameter({name})",
        diagnostics::describe_code_region_ref(region)
    );
    let [RegionParameterAccess::Field(field)] = accesses else {
        return Some(Err(format!("read one model field of `{spelled}`")));
    };
    let Some((field_index, (_, field_type))) = instance
        .schema()
        .fields()
        .iter()
        .enumerate()
        .find(|(_, (declared, _))| declared == field)
    else {
        return Some(Err(format!("`{spelled}` has no model field `{field}`")));
    };
    let click_type = match field_type {
        crate::kernel::ResourceFieldType::Integer => ClickType::Integer,
        crate::kernel::ResourceFieldType::Program(field_type) => {
            ClickType::Program(InterfaceType::from(*field_type))
        }
        crate::kernel::ResourceFieldType::Algebraic(field_type) => ClickType::Algebraic(
            crate::surface::proof::surface_synthesis::surface_algebraic_type(field_type),
        ),
    };
    Some(Ok(crate::surface::ResourceFieldAccess {
        owner: spelled,
        resource_name: instance.name().to_string(),
        identity: instance.identity().into(),
        children: vec![],
        field: field.to_string(),
        field_index,
        click_type: Some(click_type),
        point_scope: crate::surface::PointScope::Lexical,
    }))
}

/// The typed load a read of a call's by-value aggregate parameter
/// resolves to, read in the state in scope.
pub(super) fn resolve_region_parameter_read(
    retained_states: Option<&RecordedStates>,
    region: &CodeRegionRef,
    name: &str,
    accesses: &[RegionParameterAccess<'_>],
) -> Result<ProgramExpression, String> {
    let spelled = || {
        format!(
            "{}.parameter({name})",
            diagnostics::describe_code_region_ref(region)
        )
    };
    let retained_states = retained_states.ok_or_else(|| {
        format!(
            "`{}` names a call of a function body being executed",
            spelled()
        )
    })?;
    let (object, layout) = retained_states.region_parameter(region, name)?;
    region_parameter_field_read(&object, &layout, region, name, accesses)
}

/// The typed load of the field `accesses` select in `object`, the copy the
/// call `region` receives as its by-value parameter `name`, laid out as
/// `layout`: what `resolve_region_parameter_read` reads, from the program
/// alone.
pub(super) fn region_parameter_field_read(
    object: &crate::kernel::BindingName,
    layout: &crate::kernel::AggregateLayout,
    region: &CodeRegionRef,
    name: &str,
    accesses: &[RegionParameterAccess<'_>],
) -> Result<ProgramExpression, String> {
    let spelled = || {
        format!(
            "{}.parameter({name})",
            diagnostics::describe_code_region_ref(region)
        )
    };
    let field_count = accesses
        .iter()
        .take_while(|access| matches!(access, RegionParameterAccess::Field(_)))
        .count();
    if field_count == 0 {
        return Err(format!("read a field of `{}`", spelled()));
    }
    // Aggregate layouts flatten embedded records into dotted field paths.
    // Keep that exact path when reading a copied parameter, just as a
    // returned aggregate field does; a span's size is such a nested field.
    let field_name = accesses[..field_count]
        .iter()
        .map(|access| match access {
            RegionParameterAccess::Field(name) => *name,
            _ => unreachable!(),
        })
        .collect::<Vec<_>>()
        .join(".");
    let rest = &accesses[field_count..];
    let field = layout
        .fields()
        .iter()
        .find(|field| {
            field.name() == field_name
                || field.name().strip_prefix('_') == Some(field_name.as_str())
        })
        .ok_or_else(|| format!("`{}` has no field `{field_name}`", spelled()))?;
    let (pointer, value_type) = match rest {
        [] => (
            crate::kernel::program_expression::pointer_offset_bytes(
                ProgramExpression::Variable(object.clone()),
                field.offset(),
            ),
            field.program_type(),
        ),
        [RegionParameterAccess::Index(index)] => {
            let (element, length) = field
                .program_type()
                .array_parts()
                .ok_or_else(|| format!("`{}.{field_name}` is not an array", spelled()))?;
            let position = literal_element_index(index).ok_or_else(|| {
                format!(
                    "an element of `{}.{field_name}` is selected by a literal index",
                    spelled()
                )
            })?;
            if position >= length {
                return Err(format!(
                    "`{}.{field_name}` has {length} elements",
                    spelled()
                ));
            }
            let base = crate::kernel::program_expression::pointer_offset_bytes(
                ProgramExpression::Variable(object.clone()),
                field.offset(),
            );
            (
                crate::kernel::program_expression::pointer_offset_bytes(
                    base,
                    position * element.byte_width(),
                ),
                element,
            )
        }
        _ => {
            return Err(format!(
                "`{}` is read one field, or one element of an array field, at a time",
                spelled()
            ));
        }
    };
    if value_type.array_parts().is_some() {
        return Err(format!("read an element of `{}.{field_name}`", spelled()));
    }
    Ok(ProgramExpression::TypedLoad {
        pointer: Box::new(pointer),
        value_type,
        volatile: false,
        pointee_constant: false,
        access_class: None,
        source: Default::default(),
    })
}

/// The error for a function entry the resource-derived loop frames could not
/// be built from: the contract's own refusal when the entry names one, such
/// as a constructor's contract that does not own a field, and otherwise an
/// internal failure.
fn resource_derived_loop_entry_error(refusal: Option<String>, function: &str) -> ClickError {
    match refusal {
        Some(message) => {
            ClickError::new(message).with_proof_refusal(crate::surface::ProofRefusal::Contract)
        }
        None => ClickError::new(format!(
            "could not construct the resource-derived loop entry for `{function}`"
        )),
    }
}

fn resource_derived_loop_frame_error(
    refusal: crate::kernel::LoopFrameRefusal,
    function: &str,
) -> ClickError {
    let error = ClickError::new(format!(
        "could not establish resource-derived loop frames for `{function}`: {}",
        refusal.message
    ));
    if refusal.contract {
        error.with_proof_refusal(crate::surface::ProofRefusal::Contract)
    } else {
        error
    }
}

/// Why a contract segment has no element width.
pub(super) enum SegmentWidthError {
    /// The base points to no integer, float or pointer cell, so the range
    /// names no cells: a type error in the clause.
    Untyped,
    /// The base itself did not lower.
    Lowering(String),
}
