use super::*;
use crate::kernel::MachineBinaryOp;
use crate::kernel::binary_term;
use crate::kernel::constant_u32;
use crate::kernel::{
    BooleanOperandView, CompareRelation, MachineIntegerType, MachineOperandView, OverflowOperation,
    StoredMachineTerm,
};
use crate::kernel::{OffsetTree as _, OffsetView};
use crate::surface::proof_diagnostics::render::{
    render_resource_diagnostic, render_resource_fact_diagnostic,
};

pub(in crate::surface) fn describe_proof_obligation_context(
    obligation: &ProofObligation,
) -> Option<String> {
    if let Some(context) = describe_live_view_write_context(obligation) {
        return Some(context);
    }
    if let Some(source) = obligation.call_requirement_site()
        && let Some(ordinal) = source.source_requirement_ordinal
    {
        return Some(format!(
            "precondition clause {} of `{}`",
            ordinal + 1,
            source.callee
        ));
    }
    obligation.context().map(str::to_owned)
}

fn describe_live_view_write_context(obligation: &ProofObligation) -> Option<String> {
    let overlap = obligation.live_view_write_overlap()?;
    let operation = obligation.call_requirement_site().map_or_else(
        || "this write".to_owned(),
        |source| format!("the write by `{}`", source.callee),
    );
    Some(if overlap {
        format!("{operation} overlaps a live view")
    } else {
        format!("prove {operation} is separate from the live views")
    })
}
use crate::kernel::ExecutionFactSource;
use crate::kernel::resource_tracker;
use crate::kernel::{
    ComparisonOperator as KernelComparisonOperator, FloatCondition, UpdateOperator,
};
use crate::surface::validation::describe_click_type;

mod cpp_model;
mod object_fields;
mod rust_spelling;
use cpp_model::describe_model_accessor;
pub(in crate::surface) use cpp_model::{CapturedModelAccessors, ModelAccessorScope};
pub(in crate::surface) use object_fields::CapturedObjectFields;
pub(crate) use object_fields::{clear_ambient_object_fields, enter_ambient_object_fields};
pub(in crate::surface) use rust_spelling::CapturedRustSpelling;
use rust_spelling::rust_scalar_spelling;
pub(crate) use rust_spelling::{
    LoopPhaseSpelling, citable_local_spelling, enter_rust_spelling, has_surface_iterator_binding,
    record_slice_result_function, rust_binding_spelling, rust_spelling, rust_variable_spelling,
    slice_call_spelling, slice_result_element, subslice_spelling,
};
pub(crate) use rust_spelling::{compares_owned_cells, direct_part_cast};

const MAX_DIAGNOSTIC_ITEMS: usize = 12;
const TRUNCATION_SUFFIX: &str =
    "\n… <diagnostic truncated; set CLICK_FULL_DIAGNOSTICS=1 for full internal state>";

thread_local! {
    /// Where each C statement being stepped was written, innermost last; see
    /// [`StatementSiteScope`].
    static C_STATEMENT_SITES: std::cell::RefCell<
        Vec<Option<std::sync::Arc<crate::languages::c::syntax::CStatementSite>>>,
    > = const { std::cell::RefCell::new(Vec::new()) };
}

/// While alive, names the C statement a step is checking, so a refusal that
/// prints its C operation also names the line it was written on and quotes
/// it. Diagnostics only: nothing a check decides reads it, and a refusal
/// built outside any scope (or for a statement with no recorded site) simply
/// prints no location.
#[must_use]
pub(in crate::surface) struct StatementSiteScope(());

impl StatementSiteScope {
    /// Enters the site the source layout records for `statement_index`.
    pub(in crate::surface) fn enter(
        layout: &crate::surface::lowering::SourceExecutionLayout,
        statement_index: usize,
        function: &crate::languages::interface::ImportedFunction,
    ) -> Self {
        let site = layout.site(statement_index).cloned();
        C_STATEMENT_SITES.with(|sites| sites.borrow_mut().push(site));
        let places = layout.diagnostic_places(|| StatementPlaces::of(function));
        REFERENCE_CARRIERS.with(|carriers| {
            carriers.borrow_mut().push(PlaceScope {
                carriers: places.carriers.clone(),
                structs: places.structs.clone(),
                ..PlaceScope::default()
            })
        });
        Self(())
    }
}

impl Drop for StatementSiteScope {
    fn drop(&mut self) {
        C_STATEMENT_SITES.with(|sites| {
            sites.borrow_mut().pop();
        });
        REFERENCE_CARRIERS.with(|carriers| {
            carriers.borrow_mut().pop();
        });
    }
}

/// What a parameter's pointer points at, for printing a read through it as
/// the sidecar writes it.
#[derive(Clone, Debug)]
enum PointeeShape {
    /// `int32& value`: a read of the carrier is `value`.
    ScalarReferent,
    /// A struct: a read at a scalar field's offset is that field, `c.field`
    /// through a reference and `p->field` through a pointer.
    Struct {
        fields: Vec<crate::surface::FieldPlace>,
    },
}

/// What one scope lets the printer name.
#[derive(Default)]
struct PlaceScope {
    // The selected function's input identity, independent of the order in
    // which other functions were verified.
    input_scope: Option<u64>,
    struct_pointer_parameters: Vec<Option<String>>,
    /// The parameters whose reads are printed as places, by the name each
    /// has in a kernel term.
    carriers: std::sync::Arc<BTreeMap<crate::kernel::BindingName, PointeeShape>>,
    /// The fields of each struct a pointer field reaches, by struct name, so
    /// a read through a loaded pointer is a place too.
    structs: std::sync::Arc<BTreeMap<String, Vec<crate::surface::FieldPlace>>>,
    /// An expansion scope's function: whether its signature is written in
    /// Rust syntax, and its slice parameters (`enter_rust_spelling`).
    rust_spelling: Option<Option<std::sync::Arc<[String]>>>,
    rust_loop_spelling: Option<rust_spelling::RustLoopSpelling>,
}

thread_local! {
    /// The printer of a kernel term has no parameter list; a step scope or
    /// an expansion scope supplies the innermost of these.
    static REFERENCE_CARRIERS: std::cell::RefCell<Vec<PlaceScope>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// The places a step's refusal names reads by: the function's reference
/// parameters, its struct pointer parameters and locals, and the fields of
/// each struct a pointer field reaches. Built once per function.
pub(in crate::surface) struct StatementPlaces {
    carriers: std::sync::Arc<BTreeMap<crate::kernel::BindingName, PointeeShape>>,
    structs: std::sync::Arc<BTreeMap<String, Vec<crate::surface::FieldPlace>>>,
}

impl StatementPlaces {
    fn of(function: &crate::languages::interface::ImportedFunction) -> Self {
        let layouts = function.structs();
        let fields_of = |struct_name: &str| {
            layouts
                .get(struct_name)
                .map(|layout| crate::surface::scalar_field_places(layout, layouts))
        };
        let mut carriers = reference_carriers(function);
        for parameter in function.parameters() {
            if let Some(struct_name) = parameter.struct_name()
                && parameter.interface_type().is_pointer()
                && !carriers.contains_key(parameter.binding_name())
                && let Some(fields) = parameter
                    .pointee_struct_layout()
                    .map(|layout| crate::surface::scalar_field_places(layout, layouts))
                    .or_else(|| fields_of(struct_name))
            {
                carriers.insert(
                    parameter.binding_name().clone(),
                    PointeeShape::Struct { fields },
                );
            }
        }
        for (local, struct_name) in function.local_struct_pointers() {
            if !carriers.contains_key(local)
                && let Some(fields) = fields_of(struct_name)
            {
                carriers.insert(local.clone(), PointeeShape::Struct { fields });
            }
        }
        let structs = layouts
            .keys()
            .filter_map(|name| Some((name.clone(), fields_of(name)?)))
            .collect();
        Self {
            carriers: std::sync::Arc::new(carriers),
            structs: std::sync::Arc::new(structs),
        }
    }
}

fn reference_carriers(
    function: &crate::languages::interface::ImportedFunction,
) -> BTreeMap<crate::kernel::BindingName, PointeeShape> {
    function
        .parameters()
        .iter()
        .filter(|parameter| parameter.is_reference())
        .map(|parameter| {
            let shape = match parameter.struct_name() {
                None => PointeeShape::ScalarReferent,
                Some(struct_name) => PointeeShape::Struct {
                    fields: parameter
                        .pointee_struct_layout()
                        .or_else(|| function.structs().get(struct_name))
                        .map(|layout| {
                            crate::surface::scalar_field_places(layout, function.structs())
                        })
                        .unwrap_or_default(),
                },
            };
            (parameter.binding_name().clone(), shape)
        })
        .collect()
}

/// While alive, names the reference and struct parameters of the function
/// whose proof text is being written, so `click expand` spells a read
/// through one as the sidecar does.
#[must_use]
pub(in crate::surface) struct ParameterPlaceScope(());

impl ParameterPlaceScope {
    /// Retain typed load spelling for a generated C branch guard. Its replay
    /// matches the guard against the C condition before field names are printed.
    pub(in crate::surface) fn without_places() -> Self {
        REFERENCE_CARRIERS.with(|scopes| scopes.borrow_mut().push(PlaceScope::default()));
        Self(())
    }

    pub(in crate::surface) fn enter(block: &crate::surface::FunctionBlock) -> Self {
        let parameters = block.signature().parameters();
        // The name a parameter or local has in a kernel term: a reference
        // is carried by a pointer named for its address.
        let variable = |name: &str| {
            let reference = parameters
                .iter()
                .any(|parameter| parameter.name() == name && parameter.is_reference());
            if reference {
                crate::kernel::BindingName::reference_carrier(name)
            } else {
                crate::kernel::BindingName::from(name)
            }
        };
        let mut shapes: BTreeMap<_, _> = parameters
            .iter()
            .filter(|parameter| parameter.is_reference() && parameter.struct_name().is_none())
            .map(|parameter| (variable(parameter.name()), PointeeShape::ScalarReferent))
            .collect();
        for (name, fields) in block.parameter_field_places() {
            shapes.insert(
                name.named().map(&variable).unwrap_or_else(|| name.clone()),
                PointeeShape::Struct {
                    fields: fields.clone(),
                },
            );
        }
        REFERENCE_CARRIERS.with(|scopes| {
            scopes.borrow_mut().push(PlaceScope {
                input_scope: Some(lowering::input_scope(block.signature().name())),
                struct_pointer_parameters: parameters.iter().map(|parameter| {
                    (parameter.struct_name().is_some()
                        && !parameter.is_reference()
                        && matches!(parameter.click_type(), ClickType::Program(interface_type) if interface_type.is_pointer()))
                        .then(|| parameter.name().to_string())
                }).collect(),
                carriers: std::sync::Arc::new(shapes),
                structs: std::sync::Arc::new(block.pointee_field_places().clone()),
                rust_spelling: Some(
                    block
                        .signature()
                        .rust_slice_parameters()
                        .map(std::sync::Arc::<[String]>::from),
                ),
                rust_loop_spelling: Some(rust_spelling::RustLoopSpelling::of(block.signature())),
            })
        });
        Self(())
    }
}

fn input_struct_pointer_place(base: &SyntaxTerm) -> Option<String> {
    let pointer = base.pointer_literal()?;
    REFERENCE_CARRIERS.with(|scopes| {
        let scopes = scopes.borrow();
        let scope = scopes.last()?;
        let index = lowering::input_pointer_parameter(scope.input_scope?, pointer)?;
        let name = scope.struct_pointer_parameters.get(index)?.as_ref()?;
        // This is the universal input, even if the parameter was reassigned.
        Some(format!("at(function.entry, {name})"))
    })
}

impl Drop for ParameterPlaceScope {
    fn drop(&mut self) {
        REFERENCE_CARRIERS.with(|scopes| {
            scopes.borrow_mut().pop();
        });
    }
}

/// A pointer expression with the constant byte offsets added to it
/// stripped: a field of a nested struct is one offset inside another.
/// A member's subobject narrowing moves no address, so it is stripped too.
fn strip_byte_offsets(mut pointer: &ProgramExpression) -> Option<(&ProgramExpression, u32)> {
    let mut offset_bytes = 0u32;
    loop {
        match pointer {
            ProgramExpression::PointerOffsetBytes {
                pointer: base,
                bytes,
            } => {
                offset_bytes = offset_bytes.checked_add(bytes.bytes()?)?;
                pointer = base;
            }
            ProgramExpression::Subobject { pointer: base, .. } => pointer = base,
            _ => return Some((pointer, offset_bytes)),
        }
    }
}

/// The field a typed read at `offset_bytes` into a struct with `fields`
/// finds.
fn field_at(
    fields: &[crate::surface::FieldPlace],
    offset_bytes: u32,
    value_type: ProgramType,
    pointee_constant: bool,
) -> Option<&crate::surface::FieldPlace> {
    fields.iter().find(|field| {
        field.array.is_none()
            && field.offset_bytes == offset_bytes
            && field.value_type == value_type
            && field.pointee_constant == pointee_constant
    })
}

/// The place a typed read at `offset_bytes` names: a scalar field, or an
/// element `field[k]` of an array field.
fn field_place_at(
    fields: &[crate::surface::FieldPlace],
    offset_bytes: u32,
    value_type: ProgramType,
    pointee_constant: bool,
) -> Option<String> {
    if let Some(field) = field_at(fields, offset_bytes, value_type, pointee_constant) {
        return Some(field.name.clone());
    }
    fields.iter().find_map(|field| {
        let (width, length) = field.array?;
        // The whole array, read as an array, is the field itself.
        let whole = match field.value_type {
            ProgramType::Int32 => ProgramType::Int32Array(length),
            ProgramType::UInt32 => ProgramType::UInt32Array(length),
            ProgramType::UInt8 => ProgramType::UInt8Array(length),
            _ => return None,
        };
        if offset_bytes == field.offset_bytes && value_type == whole {
            return Some(field.name.clone());
        }
        let within = offset_bytes.checked_sub(field.offset_bytes)?;
        (field.value_type == value_type
            && !pointee_constant
            && within % width == 0
            && within / width < length)
            .then(|| format!("{}[{}]", field.name, within / width))
    })
}

/// A pointer to a struct the scope can name the fields of, as the sidecar
/// writes it, with those fields: a struct parameter or local `p`, or a
/// pointer loaded from a field of one, `p->next`, to any depth.
fn struct_pointer_place<'a>(
    pointer: &ProgramExpression,
    scope: &'a PlaceScope,
) -> Option<(String, &'a [crate::surface::FieldPlace])> {
    match pointer {
        ProgramExpression::Variable(variable) => match scope.carriers.get(variable)? {
            PointeeShape::Struct { fields } => Some((variable.to_string(), fields)),
            PointeeShape::ScalarReferent => None,
        },
        ProgramExpression::TypedLoad {
            pointer,
            value_type,
            volatile: false,
            pointee_constant,
            ..
        } => {
            let (base, offset_bytes) = strip_byte_offsets(pointer)?;
            let (base, fields) = struct_pointer_place(base, scope)?;
            let field = field_at(fields, offset_bytes, *value_type, *pointee_constant)?;
            let fields = scope.structs.get(field.pointee_struct.as_ref()?)?;
            Some((describe_field_place(&base, &field.name), fields))
        }
        _ => None,
    }
}

/// A typed read through `pointer`, as a sidecar writes it, when `pointer`
/// is a parameter the innermost scope names, a field's offset from one, or
/// a field's offset from a struct pointer loaded through one.
fn describe_read_through_parameter(
    pointer: &ProgramExpression,
    value_type: ProgramType,
    pointee_constant: bool,
) -> Option<String> {
    let (base, offset_bytes) = strip_byte_offsets(pointer)?;
    REFERENCE_CARRIERS.with(|scopes| {
        let scopes = scopes.borrow();
        let scope = scopes.last()?;
        if let ProgramExpression::Variable(variable) = base
            && let Some(PointeeShape::ScalarReferent) = scope.carriers.get(variable)
        {
            return (offset_bytes == 0)
                .then(|| variable.reference_referent().map(ToString::to_string))
                .flatten();
        }
        let (base, fields) = struct_pointer_place(base, scope)?;
        let field = field_place_at(fields, offset_bytes, value_type, pointee_constant)?;
        // A standard-library model's field prints as its accessor.
        let (path, index) = field
            .split_once('[')
            .map_or((field.as_str(), ""), |(path, _)| {
                (path, &field[path.len()..])
            });
        let root = object_at_address(&base).map_or(base.clone(), str::to_string);
        if let Some(accessor) = cpp_model::describe_model_field_place(&root, path) {
            return Some(format!("{accessor}{index}"));
        }
        Some(describe_field_place(&base, &field))
    })
}

/// The line naming where the C statement being stepped was written, as
/// "\n  C statement at f.c:6:9: `items[i] = 7;`", or nothing when no step
/// scope records one. It follows a refusal's "C operation" line, which
/// spells the checked kernel operation; this line is the source a person
/// edits.
pub(in crate::surface) fn describe_execution_statement_site() -> String {
    C_STATEMENT_SITES.with(|sites| {
        sites
            .borrow()
            .last()
            .and_then(Option::as_ref)
            .map(|site| format!("\n  C statement at {}: `{}`", site.location(), site.text()))
            .unwrap_or_default()
    })
}

pub(super) fn bound_error_message(message: String) -> String {
    bound_error_message_for_mode(message, std::env::var_os(FULL_DIAGNOSTICS_ENV).is_some())
}

pub(super) fn bound_error_message_for_mode(message: String, full_internal_state: bool) -> String {
    if full_internal_state || message.len() <= DEFAULT_DIAGNOSTIC_BYTE_LIMIT {
        return message;
    }
    truncate_utf8_with_suffix(&message, DEFAULT_DIAGNOSTIC_BYTE_LIMIT, TRUNCATION_SUFFIX)
}

fn truncate_utf8_with_suffix(message: &str, limit: usize, suffix: &str) -> String {
    if message.len() <= limit {
        return message.to_string();
    }
    let content_limit = limit.saturating_sub(suffix.len());
    let mut boundary = content_limit.min(message.len());
    while !message.is_char_boundary(boundary) {
        boundary -= 1;
    }
    let mut bounded = String::with_capacity(boundary + suffix.len());
    bounded.push_str(&message[..boundary]);
    bounded.push_str(suffix);
    bounded
}

fn compact_unspelled_facts(entries: &mut Vec<String>) {
    let mut omitted = 0;
    entries.retain(|entry| {
        if entry == "fact has no exact Click spelling at this frontier" {
            omitted += 1;
            false
        } else {
            true
        }
    });
    if omitted > 0 {
        entries.push(format!(
            "{omitted} fact(s) have no exact Click spelling at this frontier"
        ));
    }
}

pub(in crate::surface) fn describe_bounded_list<T>(
    items: &[T],
    mut describe: impl FnMut(&T) -> String,
) -> String {
    if items.is_empty() {
        return "[]".to_string();
    }
    let item_limit = diagnostic_item_limit();
    let mut entries = items
        .iter()
        .take(item_limit)
        .map(&mut describe)
        .collect::<Vec<_>>();
    compact_unspelled_facts(&mut entries);
    if items.len() > item_limit {
        entries.push(format!("… {} more omitted", items.len() - item_limit));
    }
    format!("[{}]", entries.join(", "))
}

pub(super) fn diagnostic_item_limit() -> usize {
    if std::env::var_os(FULL_DIAGNOSTICS_ENV).is_some() {
        usize::MAX
    } else {
        MAX_DIAGNOSTIC_ITEMS
    }
}

fn describe_context_pure_and_execution_facts(
    pure_facts: &(impl crate::kernel::proof::PropositionSource + ?Sized),
    execution_pure_facts: &(impl ExecutionFactSource + ?Sized),
    parameter_binding: ParameterBinding<'_>,
) -> String {
    describe_context_facts_with_result(pure_facts, execution_pure_facts, parameter_binding, None)
}

fn describe_context_facts_with_result(
    pure_facts: &(impl crate::kernel::proof::PropositionSource + ?Sized),
    execution_pure_facts: &(impl ExecutionFactSource + ?Sized),
    parameter_binding: ParameterBinding<'_>,
    result: Option<&ProgramValue>,
) -> String {
    let mut labels =
        crate::surface::proof_diagnostics::render::MemoryStateLabels::naming(parameter_binding);
    if let Some(result) = result {
        labels.source_value_type(result);
    }
    let text = describe_context_facts_labeled(
        pure_facts,
        execution_pure_facts,
        &mut labels,
        &rendered_facts_only,
    );
    format!("{text}{}", labels.trace_legend())
}

/// How a refusal spells one fact of its proof context when the proof that
/// failed is at hand: the fact's Click text when it raises to a Surface form
/// that lowers back to it (`Proof::round_trip_source_text`), else `None`. It
/// is asked only for a fact the renderer cannot spell exactly.
pub(crate) type FactSpelling<'a> = &'a dyn Fn(&Proposition) -> Option<String>;

/// No proof at hand: every fact takes the renderer's spelling.
pub(crate) fn rendered_facts_only(_: &Proposition) -> Option<String> {
    None
}

fn describe_context_facts_labeled(
    pure_facts: &(impl crate::kernel::proof::PropositionSource + ?Sized),
    execution_pure_facts: &(impl ExecutionFactSource + ?Sized),
    labels: &mut crate::surface::proof_diagnostics::render::MemoryStateLabels,
    spelling: FactSpelling<'_>,
) -> String {
    let item_limit = diagnostic_item_limit();
    let mut total = 0;
    let mut entries = Vec::new();
    for fact in pure_facts.propositions().chain(
        execution_pure_facts
            .fact_iter()
            .map(ExecutionPureFact::proposition),
    ) {
        // Kernel authority, such as internal bounds evidence, has no
        // authored proof syntax. Keep the context's existing source facts
        // visible beside the actual refusal.
        if fact.is_kernel_authority() {
            continue;
        }
        total += 1;
        if entries.len() < item_limit {
            // The renderer's own spelling where it is exact; the fact's
            // round-tripping Surface form where the renderer would need a
            // placeholder; the placeholder spelling only when neither exists.
            use crate::surface::proof_diagnostics::render;
            let spelled = (!render::renders_exactly(fact, labels))
                .then(|| spelling(fact))
                .flatten();
            entries
                .push(spelled.unwrap_or_else(|| render::render_proposition_labeled(fact, labels)));
        }
    }
    compact_unspelled_facts(&mut entries);
    if total > item_limit {
        entries.push(format!("… {} more omitted", total - item_limit));
    }
    format!("[{}]", entries.join(", "))
}

/// The bounded spelling of a fact list against the current function's
/// parameters: a diagnostic that reports several fact lists (the condition
/// paths of an undecided C `if`, for one) must not print a kernel debug dump
/// of every memory state those facts read.
pub(super) fn describe_pure_facts_for_diagnostic(
    pure_facts: &[Proposition],
    parameter_binding: ParameterBinding<'_>,
) -> String {
    if pure_facts.is_empty() {
        return "[]".to_string();
    }
    let mut labels =
        crate::surface::proof_diagnostics::render::MemoryStateLabels::naming(parameter_binding);
    let text = describe_bounded_list(pure_facts, |fact| {
        crate::surface::proof_diagnostics::render::render_proposition_labeled(fact, &mut labels)
    });
    format!("{text}{}", labels.trace_legend())
}

/// [`describe_pure_facts_for_diagnostic`] with the proof's own spelling for
/// a fact the renderer cannot spell exactly, such as one that reads a local
/// the parameter binding does not name.
pub(super) fn describe_pure_facts_for_diagnostic_spelled(
    pure_facts: &[Proposition],
    parameter_binding: ParameterBinding<'_>,
    spelling: FactSpelling<'_>,
) -> String {
    if pure_facts.is_empty() {
        return "[]".to_string();
    }
    use crate::surface::proof_diagnostics::render;
    let mut labels = render::MemoryStateLabels::naming(parameter_binding);
    let text = describe_bounded_list(pure_facts, |fact| {
        (!render::renders_exactly(fact, &labels))
            .then(|| spelling(fact))
            .flatten()
            .unwrap_or_else(|| render::render_proposition_labeled(fact, &mut labels))
    });
    format!("{text}{}", labels.trace_legend())
}

#[cfg(test)]
pub(super) fn describe_pure_facts(pure_facts: &[Proposition]) -> String {
    if pure_facts.is_empty() {
        return "[]".to_string();
    }

    describe_pure_facts_for_diagnostic(pure_facts, ParameterBinding::default())
}

/// Describes one fact, and for a refused concrete named-contract formation
/// appends the explicit refinement theorem the user has to write.
///
/// The skeleton itself comes from the kernel, built from the two declarations
/// the formation check read.
pub(super) fn describe_pure_fact_with_environment(
    fact: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    environment: &crate::kernel::ExecutionEnvironment,
    predicate_environment: Option<&PredicateEnvironment>,
) -> String {
    let description = describe_pure_fact(fact, parameter_binding);
    let Some((contract, target)) = concrete_named_contract_fact(fact) else {
        return description;
    };
    let Some(skeleton) = crate::kernel::program_named_contract_refinement_theorem_skeleton(
        environment,
        contract,
        target,
        &declared_contract_parameter_spellings(predicate_environment, contract),
    ) else {
        return description;
    };
    // A Rust sidecar names a crate function as a value by its path, and the
    // theorem by the function's own name.
    let skeleton = match crate::languages::rust::names::rust_display_name(target) {
        Some(path) => {
            let own = path.rsplit("::").next().unwrap_or(&path).to_string();
            skeleton
                .replace(&format!("&{target}"), &path)
                .replace(&format!("{target}_is_"), &format!("{own}_is_"))
        }
        None => skeleton,
    };
    // A proved theorem is a fact only where it is applied: the caller cites
    // it before the step that needs the contract.
    let apply = skeleton
        .strip_prefix("theorem ")
        .and_then(|rest| rest.split_once('('))
        .map(|(name, _)| format!("\nthen apply it before the call: `apply({name}());`"))
        .unwrap_or_default();
    format!(
        "function `{target}` does not satisfy named contract `{contract}` automatically;\nprove it explicitly:\n{skeleton}{apply}"
    )
}

/// The C spelling each of a named contract's parameters has in its source
/// declaration, for the positions the kernel cannot spell on its own.
///
/// The kernel models an aggregate pointer as a layout and keeps no struct
/// tag, so it prints `struct node*` as the pointer type it is modeled by. The
/// declaration that names the struct is right here on the surface, and this
/// is where the skeleton is rendered, so recover the tag from it rather than
/// teaching the kernel about tags. Every other position is left empty and
/// keeps the kernel's spelling.
fn declared_contract_parameter_spellings(
    predicate_environment: Option<&PredicateEnvironment>,
    contract: &str,
) -> Vec<Option<String>> {
    let Some(definition) =
        predicate_environment.and_then(|environment| environment.contract_definition(contract))
    else {
        return Vec::new();
    };
    definition
        .function_block()
        .signature()
        .parameters()
        .iter()
        .map(|parameter| {
            let name = parameter.struct_name()?;
            // A struct-valued parameter is modeled as a byte array; every
            // other tagged parameter is a pointer to the struct.
            let base = if matches!(
                parameter.click_type(),
                ClickType::Program(InterfaceType::UInt8Array(_))
            ) {
                format!("struct {name}")
            } else {
                format!("struct {name}*")
            };
            Some(if parameter.pointee_is_constant() {
                format!("const {base}")
            } else {
                base
            })
        })
        .collect()
}

/// The contract and concrete target of a named-contract fact over an exact
/// function address, which is the shape automatic formation refuses and the
/// shape a missing-fact report has to explain rather than blame.
pub(super) fn concrete_named_contract_fact(fact: &Proposition) -> Option<(&str, &str)> {
    let Proposition::Predicate { name, arguments } = fact else {
        return None;
    };
    let contract = crate::kernel::FunctionContract::surface_name_from_predicate(name)?;
    let [_, Term::ProgramValue(argument)] = arguments.as_slice() else {
        return None;
    };
    let pointer = argument.pointer()?;
    let crate::kernel::AddressParts {
        base: AddressBase::Function(target),
        offset,
        ..
    } = &**pointer.address()
    else {
        return None;
    };
    if !matches!(offset.view(), OffsetView::Constant(0)) {
        return None;
    }
    Some((contract, target))
}

/// A lowering's value environment as the parameter/argument tables surface
/// reconstruction reads.
///
/// This is the only way a kernel variable becomes `hi` in a message, so every
/// diagnostic that holds a value environment and prints a lowered term goes
/// through it rather than showing `v2`. One definition, so a pure theorem and a
/// C proof name the same term the same way.
pub(in crate::surface) fn value_naming_tables(
    values: &ProgramValueBindings,
) -> (
    Vec<crate::languages::interface::ImportedParameter>,
    Vec<ProgramExpression>,
) {
    let mut parameters = Vec::with_capacity(values.len());
    let mut arguments = Vec::with_capacity(values.len());
    for (name, value) in values.iter_retained() {
        let parameter = crate::languages::interface::ImportedParameter::new(
            crate::surface::generics::interface_type_from_program_type(value.program_type()),
            name.clone(),
            None,
        );
        // A struct-pointer local spells its pointee's fields: `job->begin`.
        let parameter = match object_fields::ambient_local_struct_pointee(name) {
            Some((struct_name, layout)) if parameter.interface_type().is_pointer() => {
                parameter.with_pointee_struct_layout(struct_name, layout)
            }
            _ => parameter,
        };
        parameters.push(parameter);
        arguments.push(ProgramExpression::value(value.numeric_value()));
    }
    (parameters, arguments)
}

/// The kind of comparison or check a kernel condition makes, for a
/// diagnostic that has no source spelling of its operands.
pub(super) fn condition_kind(view: crate::kernel::BooleanOperandView<'_>) -> &'static str {
    if view.constant().is_some() {
        return "constant condition";
    }
    if view.variable().is_some() {
        return "condition variable";
    }
    if view.call_name().is_some() {
        return "Bool function application";
    }
    if view.conditional().is_some() {
        return "Bool conditional";
    }
    if view.equality().is_some() {
        return "Bool equality";
    }
    if let Some((operator, _)) =
        crate::kernel::machine_integer::comparison::written_integer_comparison(view)
    {
        use crate::kernel::IntegerComparisonOperator as Op;
        return match operator {
            Op::LessThan => "Integer less-than",
            Op::LessEqual => "Integer less-or-equal",
            Op::GreaterThan => "Integer greater-than",
            Op::GreaterEqual => "Integer greater-or-equal",
            Op::Equal => "Integer equality",
            Op::NotEqual => "Integer disequality",
        };
    }
    if let Some((format, operator, _)) = view.comparison() {
        use CompareRelation as R;
        use MachineIntegerType as Ty;
        return match (format, operator) {
            (Ty::Int32, R::LessThan) => "signed less-than",
            (Ty::Int32, R::LessEqual) => "signed less-or-equal",
            (Ty::Int32, R::GreaterThan) => "signed greater-than",
            (Ty::Int32, R::GreaterEqual) => "signed greater-or-equal",
            (Ty::Int32 | Ty::UInt32, R::Equal) => "int32 equality",
            (Ty::Int64, R::LessThan) => "int64 signed less-than",
            (Ty::Int64, R::LessEqual) => "int64 signed less-or-equal",
            (Ty::Int64, R::GreaterThan) => "int64 signed greater-than",
            (Ty::Int64, R::GreaterEqual) => "int64 signed greater-or-equal",
            (Ty::UInt64, R::LessThan) => "uint64 less-than",
            (Ty::UInt64, R::LessEqual) => "uint64 less-or-equal",
            (Ty::UInt64, R::GreaterThan) => "uint64 greater-than",
            (Ty::UInt64, R::GreaterEqual) => "uint64 greater-or-equal",
            (Ty::UInt32, R::LessThan) => "uint32 less-than",
            (Ty::UInt32, R::LessEqual) => "uint32 less-or-equal",
            (Ty::UInt32, R::GreaterThan) => "uint32 greater-than",
            (Ty::UInt32, R::GreaterEqual) => "uint32 greater-or-equal",
            (Ty::Int64, R::Equal) => "64-bit equality",
            _ => "machine comparison",
        };
    }
    if let Some((format, operator, _)) = view.overflow() {
        use MachineIntegerType as Ty;
        use OverflowOperation as Op;
        return match (format, operator) {
            (Ty::Int32, Op::Add) => "addition overflow",
            (Ty::Int32, Op::Subtract) => "subtraction overflow",
            (Ty::Int32, Op::Multiply) => "multiplication overflow",
            (Ty::Int32, Op::Divide) => "division overflow",
            (Ty::Int32, Op::ShiftLeft) => "left-shift overflow",
            (Ty::Int64, Op::Add) => "int64 addition overflow",
            (Ty::Int64, Op::Subtract) => "int64 subtraction overflow",
            (Ty::Int64, Op::Multiply) => "int64 multiplication overflow",
            (Ty::Int64, Op::Divide) => "int64 division overflow",
            (Ty::Int64, Op::ShiftLeft) => "int64 left-shift overflow",
            _ => "machine overflow test",
        };
    }
    use crate::kernel::KernelFloatType;
    if let Some((format, _, _)) = view.float_comparison() {
        return match format {
            KernelFloatType::Float32 => "float32 comparison",
            KernelFloatType::Float64 => "float64 comparison",
        };
    }
    if let Some((format, _, _)) = view.float_classification() {
        return match format {
            KernelFloatType::Float32 => "float32 classification",
            KernelFloatType::Float64 => "float64 classification",
        };
    }
    if view.algebraic_equality().is_some() {
        return "algebraic equality";
    }
    view.pointer_equality()
        .expect("pointer equality")
        .with_written(|pair| match pair {
            crate::kernel::WrittenPointerEquality::Pointer([_, _]) => "pointer value equality",
            crate::kernel::WrittenPointerEquality::Offset([_, _]) => "pointer-offset equality",
            crate::kernel::WrittenPointerEquality::Address([_, _]) => "pointer equality",
        })
}

/// A fact's shape with every memory label fresh: two facts that differ only
/// in which states their reads name compare equal.
pub(super) fn pure_fact_shape(
    fact: &Proposition,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    let _typed = crate::surface::proof_diagnostics::render::TypedNotationScope::enter();
    describe_pure_fact(fact, parameter_binding)
}

pub(super) fn describe_pure_fact(
    fact: &Proposition,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    let mut labels =
        crate::surface::proof_diagnostics::render::MemoryStateLabels::naming(parameter_binding);
    let mut text =
        crate::surface::proof_diagnostics::render::render_proposition_labeled(fact, &mut labels);
    text.push_str(&labels.trace_legend());
    text
}

pub(super) fn describe_execution_pure_facts(facts: &(impl ExecutionFactSource + ?Sized)) -> String {
    describe_context_pure_and_execution_facts(&[], facts, ParameterBinding::default())
}

pub(super) fn describe_available_facts(
    pure_facts: &(impl crate::kernel::proof::PropositionSource + ?Sized),
    resource_facts: &[ResourceFact],
    parameter_binding: ParameterBinding<'_>,
    execution_pure_facts: &(impl ExecutionFactSource + ?Sized),
) -> String {
    let mut labels =
        crate::surface::proof_diagnostics::render::MemoryStateLabels::naming(parameter_binding);
    let text = describe_available_facts_labeled(
        pure_facts,
        resource_facts,
        execution_pure_facts,
        &mut labels,
    );
    format!("{text}{}", labels.trace_legend())
}

/// The available facts spelled with the report's own label set and no
/// legend: a `<state A>` or `<unnamed A>` in the resource list is the one the
/// pure facts name, and the caller appends the one legend that defines each.
fn describe_available_facts_labeled(
    pure_facts: &(impl crate::kernel::proof::PropositionSource + ?Sized),
    resource_facts: &[ResourceFact],
    execution_pure_facts: &(impl ExecutionFactSource + ?Sized),
    labels: &mut crate::surface::proof_diagnostics::render::MemoryStateLabels,
) -> String {
    let pure = describe_context_facts_labeled(
        pure_facts,
        execution_pure_facts,
        labels,
        &rendered_facts_only,
    );
    let resources = crate::surface::proof_diagnostics::render::render_resource_facts_labeled(
        resource_facts,
        labels,
    );
    format!("available pure facts: {pure}\n  available resource facts: {resources}")
}

/// Describes a fact a proof needs and does not have.
///
/// For a missing named-contract fact, also name the routes that establish it.
pub(super) fn describe_required_pure_fact(
    required: &Proposition,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    match concrete_named_contract_fact(required) {
        Some((contract, target)) => format!(
            "no `{contract}(&{target})` fact is available; apply a refinement theorem or pass `&{target}` where `{contract}` is required"
        ),
        None => describe_pure_fact(required, parameter_binding),
    }
}

pub(super) fn describe_missing_pure_fact(
    required: &Proposition,
    pure_facts: &(impl crate::kernel::proof::PropositionSource + ?Sized),
    resource_facts: &[ResourceFact],
    parameter_binding: ParameterBinding<'_>,
    execution_pure_facts: &(impl ExecutionFactSource + ?Sized),
) -> String {
    let mut labels =
        crate::surface::proof_diagnostics::render::MemoryStateLabels::naming(parameter_binding);
    let requirement = if concrete_named_contract_fact(required).is_some() {
        describe_required_pure_fact(required, parameter_binding)
    } else {
        crate::surface::proof_diagnostics::render::render_proposition_labeled(required, &mut labels)
    };
    describe_missing_fact_context(
        &requirement,
        pure_facts,
        resource_facts,
        execution_pure_facts,
        &mut labels,
    )
}

fn describe_missing_fact_context(
    requirement: &str,
    pure_facts: &(impl crate::kernel::proof::PropositionSource + ?Sized),
    resource_facts: &[ResourceFact],
    execution_pure_facts: &(impl ExecutionFactSource + ?Sized),
    labels: &mut crate::surface::proof_diagnostics::render::MemoryStateLabels,
) -> String {
    let available = describe_context_facts_labeled(
        pure_facts,
        execution_pure_facts,
        labels,
        &rendered_facts_only,
    );
    let resources = crate::surface::proof_diagnostics::render::render_resource_facts_labeled(
        resource_facts,
        labels,
    );
    format!(
        "missing pure fact: {requirement}\n  available pure facts: {available}\n  available resource facts: {resources}{}",
        labels.trace_legend()
    )
}

pub(super) fn describe_missing_resource_fact(
    required: &ResourceFact,
    pure_facts: &(impl crate::kernel::proof::PropositionSource + ?Sized),
    resource_facts: &[ResourceFact],
    parameter_binding: ParameterBinding<'_>,
    execution_pure_facts: &(impl ExecutionFactSource + ?Sized),
) -> String {
    let mut note = String::new();
    if let Resource::Iterated(required_iterated) = required.resource()
        && let Some(held) = resource_facts
            .iter()
            .find_map(|fact| match fact.resource() {
                Resource::Iterated(held)
                    if held.owner() == required_iterated.owner() && !held.holes().is_empty() =>
                {
                    Some(held)
                }
                _ => None,
            })
    {
        note = format!(
            "\n  note: the held iterated ownership of `{}` has index {} taken out, and at a fold it must hold exactly the elements whose guard is true; fold each open slot, or store a guard value that makes its guard false, before folding",
            held.owner(),
            held.holes()
                .iter()
                .map(|hole| format!(
                    "`{}`",
                    describe_machine_word(
                        hole.operand_view(),
                        MachineIntegerType::Int32,
                        parameter_binding
                    )
                ))
                .collect::<Vec<_>>()
                .join(", ")
        );
    }
    // One label set for the whole report, so each `<state A>` names one
    // memory wherever it appears and the legend defines it once.
    let mut labels =
        crate::surface::proof_diagnostics::render::MemoryStateLabels::naming(parameter_binding);
    let required = crate::surface::proof_diagnostics::render::render_resource_fact_spelled(
        required,
        &mut labels,
    );
    let available = describe_available_facts_labeled(
        pure_facts,
        resource_facts,
        execution_pure_facts,
        &mut labels,
    );
    format!(
        "missing resource fact `{required}`{note}\n  {available}{}",
        labels.trace_legend()
    )
}

/// The conditions that tell several statement successors apart.
///
/// A refusal that only says "got 2" leaves the reader to guess which `if`
/// inside an inlined helper is undecided. Each successor's own path facts name
/// the branch it took, so reporting the facts that are *not* common to every
/// successor names the undecided condition and its polarity, bounded by the
/// same item limit as every other fact list.
pub(super) fn describe_undecided_statement_successors(
    transitions: &[crate::surface::CertifiedStatementTransition],
    describe_fact: impl Fn(&Proposition) -> String,
) -> String {
    let item_limit = diagnostic_item_limit();
    let mut lines = Vec::new();
    for (index, transition) in transitions.iter().take(item_limit).enumerate() {
        let distinguishing = transition
            .path_facts
            .iter()
            .filter(|fact| {
                !transitions
                    .iter()
                    .all(|other| other.path_facts.contains(fact))
            })
            .take(item_limit)
            .map(|fact| format!("`{}`", describe_fact(fact)))
            .collect::<Vec<_>>();
        if distinguishing.is_empty() {
            continue;
        }
        lines.push(format!(
            "  successor {}: {}",
            index + 1,
            distinguishing.join(", ")
        ));
    }
    if lines.is_empty() {
        return String::new();
    }
    format!("undecided condition:\n{}\n", lines.join("\n"))
}

/// `outcomes` splits a call into its returning and its throwing edge, so it
/// is offered only where the two successors are exactly those: `one_throws`
/// says one of them is a `Throw`. Two successors that both continue are an
/// undecided branch inside an inlined callee, which the case-split guidance
/// above already answers; `outcomes` has no arm for either of them.
pub(super) fn describe_multiple_statement_successors_guidance(
    statement: &ProgramStatement,
    successor_count: usize,
    one_throws: bool,
) -> String {
    if successor_count != 2
        || !one_throws
        || !matches!(
            statement,
            ProgramStatement::Call { .. }
                | ProgramStatement::CallConstruct { .. }
                | ProgramStatement::CallResult { .. }
        )
    {
        return String::new();
    }
    r#"
`step()` cannot choose between the two successors of this call. Use `outcomes` at this point:
outcomes {
    returned => { }
    threw => { }
}
`outcomes` advances the call along each edge. Continue each arm from its checked
successor and close its contract claims.
"#
    .to_string()
}

/// The pure facts relevant to `goal`: those sharing a variable or structural read with it,
/// directly or through a chain of facts that share these atoms (`i <= j` and
/// `j < 1000` both bear on a goal about `i`), in their original order. A
/// conjunction is listed as its conjuncts, each judged on its own, so a
/// `requires` that joins a relevant bound with an unrelated one lists the
/// bound alone and spells it as the condition it is.
///
/// A fact over none of the goal's atoms cannot have been the missing
/// premise of a closure that failed on it, so listing it only pushes the
/// relevant ones past the item limit. The walk is over an atom-to-fact
/// index, so it reads each fact's atoms once.
pub(super) fn pure_facts_relevant_to(
    goal: &Proposition,
    facts: &[Proposition],
) -> Vec<Proposition> {
    use std::collections::{BTreeMap, BTreeSet};
    #[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
    enum Atom {
        Variable(Variable),
        Read((crate::kernel::Load, crate::kernel::LoadKind)),
    }

    let atoms_of = |proposition: &Proposition| {
        let mut collector =
            crate::kernel::proof::term_rewrite::IntegerSubstitutionVariableCollector::uncharged();
        collector.collect_read_terms();
        collector.collect(proposition);
        let mut variables = BTreeSet::new();
        collector.extend_into(&mut variables);
        variables
            .into_iter()
            .map(Atom::Variable)
            .chain(
                collector
                    .take_read_inputs()
                    .map(|(read, kind)| Atom::Read(read.written_read(kind).identity())),
            )
            .collect::<BTreeSet<_>>()
    };
    let mut conjuncts = Vec::new();
    let mut pending_facts = facts.iter().rev().collect::<Vec<_>>();
    while let Some(fact) = pending_facts.pop() {
        match fact {
            Proposition::And(left, right) => {
                pending_facts.push(right);
                pending_facts.push(left);
            }
            other => conjuncts.push(other),
        }
    }
    let facts = conjuncts;
    let fact_atoms = facts.iter().map(|fact| atoms_of(fact)).collect::<Vec<_>>();
    let mut facts_by_atom = BTreeMap::<Atom, Vec<usize>>::new();
    for (index, variables) in fact_atoms.iter().enumerate() {
        for variable in variables {
            facts_by_atom
                .entry(variable.clone())
                .or_default()
                .push(index);
        }
    }
    let mut reached = atoms_of(goal);
    let mut pending = reached.iter().cloned().collect::<Vec<_>>();
    let mut included = BTreeSet::new();
    while let Some(variable) = pending.pop() {
        for index in facts_by_atom.get(&variable).into_iter().flatten() {
            if included.insert(*index) {
                for next in &fact_atoms[*index] {
                    if reached.insert(next.clone()) {
                        pending.push(next.clone());
                    }
                }
            }
        }
    }
    included
        .into_iter()
        .map(|index| facts[index].clone())
        .collect()
}

/// The header of the proof context an unclosed goal lists: the path's case
/// and the facts bearing on that goal (`pure_facts_relevant_to`). Unlike the whole-context
/// `proof context:` other refusals carry, the command line shows it.
pub(crate) const GOAL_PROOF_CONTEXT_HEADER: &str = "proof context for the goal:";

/// The proof context of an unclosed goal: the case this path is (`case_facts`,
/// the conditions its branches and case splits assumed), the pure facts
/// bearing on `goal` (every fact when the goal has no kernel form), and the
/// held resources, each list bounded by the diagnostic item limit.
pub(super) fn describe_goal_proof_context(
    goal: Option<&Proposition>,
    pure_facts: &[Proposition],
    case_facts: &[Proposition],
    resource_facts: &[ResourceFact],
    labels: &mut crate::surface::proof_diagnostics::render::MemoryStateLabels,
    spelling: FactSpelling<'_>,
) -> String {
    let mut relevant = match goal {
        Some(goal) => pure_facts_relevant_to(goal, pure_facts),
        None => pure_facts.to_vec(),
    };
    relevant.retain(|fact| !case_facts.contains(fact));
    // A case condition often shares no term with the goal -- `u == 0` false
    // after a split on whether a store wrote the cell a load reads -- yet it
    // says which case the claim fails in, so it gets its own line.
    let case = if case_facts.is_empty() {
        String::new()
    } else {
        format!(
            "\n  case: {}",
            describe_context_facts_labeled(case_facts, &[], labels, spelling)
        )
    };
    // One label set for the whole context, so a `<state A>` on the case
    // line is the same memory as one among the pure facts.
    let pure = describe_context_facts_labeled(&relevant, &[], labels, spelling);
    let resources = crate::surface::proof_diagnostics::render::render_resource_facts_labeled(
        resource_facts,
        labels,
    );
    format!(
        "{GOAL_PROOF_CONTEXT_HEADER}{case}\n  pure facts: {pure}\n  resource facts: {resources}{}",
        labels.trace_legend()
    )
}

pub(super) fn describe_proof_context(
    pure_facts: &(impl crate::kernel::proof::PropositionSource + ?Sized),
    resource_facts: &[ResourceFact],
    parameter_binding: ParameterBinding<'_>,
    execution_pure_facts: &(impl ExecutionFactSource + ?Sized),
) -> String {
    // One label set, so a placeholder in a resource's hidden record is the
    // value the pure facts give the same name.
    let mut labels =
        crate::surface::proof_diagnostics::render::MemoryStateLabels::naming(parameter_binding);
    let pure = describe_context_facts_labeled(
        pure_facts,
        execution_pure_facts,
        &mut labels,
        &rendered_facts_only,
    );
    let resources = crate::surface::proof_diagnostics::render::render_resource_facts_labeled(
        resource_facts,
        &mut labels,
    );
    format!(
        "proof context:\n  pure facts: {pure}\n  resource facts: {resources}{}",
        labels.trace_legend()
    )
}

/// A loop head the kernel could not build, spelled over the head state's
/// locals.
pub(super) fn describe_loop_head_refusal(refusal: &crate::kernel::LoopHeadRefusal) -> String {
    let (proposition, context, state) = match refusal {
        crate::kernel::LoopHeadRefusal::Message(message)
        | crate::kernel::LoopHeadRefusal::Contract(message)
        | crate::kernel::LoopHeadRefusal::Tactic(message)
        | crate::kernel::LoopHeadRefusal::ResourceEvaluation(message)
        | crate::kernel::LoopHeadRefusal::GuardEvaluation(message) => return message.clone(),
        crate::kernel::LoopHeadRefusal::UnheldResource { fact, state } => {
            let (parameters, arguments) = local_naming_tables(state);
            return format!(
                "loop declares a resource the enclosing function does not hold: `{}`",
                render_resource_fact_diagnostic(
                    fact,
                    ParameterBinding::new(&parameters, &arguments)
                )
            );
        }
        crate::kernel::LoopHeadRefusal::MissingPrerequisite {
            proposition,
            context,
            state,
        } => (proposition, context, state),
    };
    let fact = describe_stated_fact_over_locals(proposition, state);
    let context = context
        .as_ref()
        .map(|context| format!(" ({context})"))
        .unwrap_or_default();
    format!("missing loop-head prerequisite{context}: `{fact}`")
}

/// One contract claim clause as its source wrote it: the proposition of an
/// `ensures`, or the `owns`/`produces` resource clause, with its guard.
pub(super) fn describe_ensure_clause(clause: &EnsureClause) -> String {
    match clause.ensure() {
        Ensure::Proposition(proposition) => describe_click_proposition(proposition),
        Ensure::Resource(resource) => {
            let verb = if clause.borrowed() {
                "owns"
            } else {
                "produces"
            };
            // A memory resource's own spelling already starts with its
            // access verb; the clause's verb replaces it.
            let described = crate::surface::validation::describe_resource_clause(resource);
            let described = described
                .strip_prefix("owns ")
                .or_else(|| described.strip_prefix("views "))
                .unwrap_or(&described);
            let spelling = format!("{verb} {described}");
            clause.condition().map_or(spelling.clone(), |guard| {
                format!("if {} {{ {spelling}; }}", describe_click_proposition(guard))
            })
        }
    }
}

/// The contract claims certification did not establish, each named by its
/// claim label and spelled as the source clause wrote it, bounded by the
/// diagnostic item limit.
pub(super) fn describe_unverified_contract_claims(
    function_block: &FunctionBlock,
    keys: &[crate::kernel::FunctionContractClaimKey],
) -> String {
    use crate::kernel::FunctionContractClaimKey;
    let function_name = function_block.signature().name();
    let describe_clause = |label: crate::surface::ClaimId, clause: &EnsureClause| {
        format!("{label} `{}`", describe_ensure_clause(clause))
    };
    let item_limit = diagnostic_item_limit();
    let mut described = keys
        .iter()
        .take(item_limit)
        .map(|key| match key {
            FunctionContractClaimKey::BodySafety => format!("{function_name} body safety"),
            FunctionContractClaimKey::Effect(index) => {
                format!("{function_name} effect clause {index}")
            }
            FunctionContractClaimKey::Ensure(index) => {
                let label = function_block.ensure_claim_label(*index);
                match function_block.ensures().get(*index) {
                    Some(clause) => describe_clause(label, clause),
                    None => label.to_string(),
                }
            }
            FunctionContractClaimKey::ExceptionalEnsure(index) => {
                let label = function_block.exceptional_ensure_claim_label(*index);
                match function_block.exceptional_ensures().get(*index) {
                    Some(clause) => describe_clause(label, clause),
                    None => label.to_string(),
                }
            }
        })
        .collect::<Vec<_>>();
    if keys.len() > item_limit {
        described.push(format!("… {} more omitted", keys.len() - item_limit));
    }
    described.join(", ")
}

/// A fact as a proof would state it, spelled over `state`'s locals: the
/// kernel variables a step or a loop head minted for them read as the
/// locals' names.
pub(super) fn describe_stated_fact_over_locals(
    fact: &Proposition,
    state: &ExecutionState,
) -> String {
    let (parameters, arguments) = local_naming_tables(state);
    describe_stated_fact(fact, ParameterBinding::new(&parameters, &arguments))
}

/// The naming tables of `state`'s locals: the kernel variables a step or a
/// loop head minted for them read as the locals' names.
fn local_naming_entries(
    state: &ExecutionState,
) -> BTreeMap<String, (crate::kernel::BindingName, RetainedProgramValue)> {
    let mut entries = state
        .locals()
        .object_values()
        .filter(|(name, _)| {
            !name
                .local_id()
                .is_some_and(crate::kernel::LocalBindingId::is_temporary)
                && has_surface_iterator_binding(name)
                && !name.named().is_some_and(|name| name.starts_with("__rust_"))
        })
        .filter_map(|(name, value)| {
            let binding = crate::kernel::program_local_source_name(name);
            // A return place with no source name is not a name: what it
            // holds is spelled by where it came from.
            if binding
                .local_id()
                .is_some_and(crate::kernel::LocalBindingId::is_return_place)
            {
                return None;
            }
            let spelling = if binding
                .local_id()
                .is_some_and(crate::kernel::LocalBindingId::is_iterator_field)
            {
                rust_binding_spelling(&binding)?
            } else {
                binding.to_string()
            };
            Some((spelling, (binding, value.clone().into_value().into())))
        })
        .collect::<BTreeMap<_, _>>();
    if let Some(results) = &state.step_results {
        entries.extend(results.iter().filter_map(|(call, value)| {
            let spelling = describe_contract_expression(&step_result_expression(*call)?);
            Some((
                spelling.clone(),
                (spelling.into(), value.clone().into_value().into()),
            ))
        }));
    }
    entries
}

pub(super) fn local_naming_tables(
    state: &ExecutionState,
) -> (
    Vec<crate::languages::interface::ImportedParameter>,
    Vec<ProgramExpression>,
) {
    local_naming_tables_with_declarations(state, &[])
}

/// [`local_naming_tables`], naming each local that one of `declarations`
/// declares by that declaration: a struct-pointer parameter keeps its
/// pointee layout, so its fields still spell as `p->f`. Declarations match
/// by binding, never by printed name, and the value still comes from
/// `state`, so a reassigned parameter names what it holds here.
pub(super) fn local_naming_tables_with_declarations(
    state: &ExecutionState,
    declarations: &[crate::languages::interface::ImportedParameter],
) -> (
    Vec<crate::languages::interface::ImportedParameter>,
    Vec<ProgramExpression>,
) {
    let entries = local_naming_entries(state);
    let (mut parameters, arguments) = value_naming_tables(
        &entries
            .iter()
            .map(|(spelling, (_, value))| (spelling.clone(), value.clone()))
            .collect(),
    );
    if !declarations.is_empty() {
        let declared = declarations
            .iter()
            .map(|declaration| (declaration.binding_name(), declaration))
            .collect::<BTreeMap<_, _>>();
        for (parameter, (_, (binding, _))) in parameters.iter_mut().zip(&entries) {
            if let Some(declaration) = declared.get(binding) {
                *parameter = (*declaration).clone();
            }
        }
    }
    (parameters, arguments)
}

/// The result of step `step`, as the statements as written name it: a call
/// step's `<call>.result`, or `at(<assignment>.entry, x)` for the value an
/// assignment step replaced in `x`.
pub(in crate::surface) fn step_result_expression(step: u32) -> Option<SyntaxTerm> {
    let layout =
        spelling_layout().or_else(|| STEP_RESULT_LAYOUT.with(|slot| slot.borrow().clone()))?;
    let region = layout.step_region(step)?;
    match layout.prior_step_local(step) {
        Some(local) => {
            let steps = layout.source_path_spelling(region, ProgramPointKind::Entry)?;
            Some(SyntaxTerm::At {
                selector: crate::surface::ProgramPointSelector::ProgramPoint(
                    crate::surface::ProgramPointRef {
                        region: CodeRegionRef::Path(steps),
                        kind: ProgramPointKind::Entry,
                    },
                ),
                expression: Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    crate::kernel::program_local_source_name(local),
                ))),
            })
        }
        None => Some(SyntaxTerm::RegionResult(layout.result_code_region(region)?)),
    }
}

/// Name current locals with their source declarations, when available.
/// Layouts describe the local's type; its address still comes from `state`,
/// so reassigning a pointer never reuses its function-entry address.
/// A pointer without a source declaration is named in explicit byte units:
/// compatible kernel pointer types cannot establish a nominal struct type.
pub(super) fn local_naming_tables_with_source(
    state: &ExecutionState,
    function: Option<&crate::languages::interface::ImportedFunction>,
) -> (
    Vec<crate::languages::interface::ImportedParameter>,
    Vec<ProgramExpression>,
) {
    // Keep the declaration key until its source metadata has been selected.
    // The printed name is a presentation label, never a declaration lookup key.
    let source_parameters = function
        .into_iter()
        .flat_map(|function| function.parameters())
        .map(|parameter| (parameter.binding_name(), parameter))
        .collect::<BTreeMap<_, _>>();
    local_naming_entries(state)
        .into_iter()
        .map(|(spelling, (binding, value))| {
            let mut parameter = match source_parameters.get(&binding) {
                Some(source) => (**source).clone(),
                None => crate::languages::interface::ImportedParameter::new(
                    crate::surface::generics::interface_type_from_program_type(
                        value.program_type(),
                    ),
                    spelling,
                    None,
                ),
            };
            if !source_parameters.contains_key(&binding) {
                if let Some((name, layout)) = function.and_then(|function| {
                    let name = function.local_struct_pointers().get(&binding)?;
                    Some((name, function.structs().get(name)?))
                }) {
                    parameter = parameter.with_pointee_struct_layout(name.clone(), layout.clone());
                } else if parameter.interface_type().is_pointer() {
                    parameter = crate::languages::interface::ImportedParameter::new(
                        InterfaceType::CharPointer(syntax::PlainChar::Unsigned),
                        format!(
                            "((char *){})",
                            crate::surface::surface_parameter_binding(parameter.binding_name())
                        ),
                        None,
                    );
                }
            }
            (parameter, ProgramExpression::value(value.numeric_value()))
        })
        .unzip()
}

/// A runtime error spelled over `state`'s locals, so an address a loop head
/// minted a variable for reads as the index the source wrote.
pub(super) fn describe_runtime_error_over_locals(
    error: &crate::kernel::RuntimeError,
    state: &ExecutionState,
) -> String {
    let (parameters, arguments) = local_naming_tables(state);
    describe_runtime_error(error, ParameterBinding::new(&parameters, &arguments))
}

pub(super) fn describe_missing_proof_obligations(
    obligations: &[ProofObligation],
    pure_facts: &[Proposition],
    resource_facts: &[ResourceFact],
    parameter_binding: ParameterBinding<'_>,
    execution_pure_facts: &(impl ExecutionFactSource + ?Sized),
) -> String {
    let item_limit = diagnostic_item_limit();
    let mut required = obligations
        .iter()
        .take(item_limit)
        .map(|obligation| match obligation.context() {
            Some(context) => format!(
                "{context}: {}",
                describe_pure_fact(obligation.proposition(), parameter_binding)
            ),
            None => describe_pure_fact(obligation.proposition(), parameter_binding),
        })
        .collect::<Vec<_>>();
    if obligations.len() > item_limit {
        required.push(format!("… {} more omitted", obligations.len() - item_limit));
    }

    let label = if required.len() == 1 {
        "missing pure fact"
    } else {
        "missing pure facts"
    };
    format!(
        "{label}: [{}]\n  {}",
        required.join(", "),
        describe_available_facts(
            pure_facts,
            resource_facts,
            parameter_binding,
            execution_pure_facts
        )
    )
}

/// A required condition the available facts decide against. It is refuted,
/// not merely underived: no smaller step or listed premise supplies it. The
/// sentence names the condition and the condition facts about its
/// variables, the ones a reader compares it to: for the `uint8` upper bound
/// of a returned `int32` known to be `300`, "the facts refute `x <= 255`:
/// [x == 300]".
pub(super) fn describe_refuted_condition(
    required: &Proposition,
    pure_facts: &(impl crate::kernel::proof::PropositionSource + ?Sized),
    parameter_binding: ParameterBinding<'_>,
) -> String {
    let variables = crate::kernel::proposition_variables(required);
    let about = pure_facts
        .propositions()
        .filter(|fact| {
            matches!(fact, Proposition::ConditionIs(_, _))
                && (variables.is_empty()
                    || !crate::kernel::proposition_variables(fact).is_disjoint(&variables))
        })
        .cloned()
        .collect::<Vec<_>>();
    format!(
        "the facts refute `{}`: {}",
        describe_stated_fact(required, parameter_binding),
        describe_bounded_list(&about, |fact| describe_stated_fact(fact, parameter_binding)),
    )
}

/// [`describe_refuted_condition`] for an obligation a path owes, under the
/// obligation's own context when it has one: "uint8 narrowing upper bound:
/// the facts refute `x <= 255`: [x == 300]".
pub(super) fn describe_refuted_proof_obligation(
    obligation: &ProofObligation,
    pure_facts: &[Proposition],
    parameter_binding: ParameterBinding<'_>,
) -> String {
    let refutation =
        describe_refuted_condition(obligation.proposition(), pure_facts, parameter_binding);
    match obligation.context() {
        Some(context) => format!("{context}: {refutation}"),
        None => refutation,
    }
}

/// Where in `statement` its undefined behavior `kind` arises, as the line
/// "\n  operation: `a + b`" that precedes the C statement line, or nothing
/// when no single operation can be named.
pub(in crate::surface) fn describe_undefined_behavior_site(
    state: &ExecutionState,
    statement: &ProgramStatement,
    assumptions: &crate::kernel::PureFactContext,
    kind: &crate::kernel::UndefinedBehavior,
) -> String {
    describe_located_undefined_behavior(crate::kernel::locate_undefined_behavior(
        state,
        statement,
        assumptions,
        kind,
    ))
}

/// [`describe_undefined_behavior_site`] for a branch or loop condition.
pub(in crate::surface) fn describe_undefined_behavior_condition_site(
    state: &ExecutionState,
    condition: &ProgramExpression,
    assumptions: &crate::kernel::PureFactContext,
    kind: &crate::kernel::UndefinedBehavior,
) -> String {
    describe_located_undefined_behavior(crate::kernel::locate_undefined_behavior_in_condition(
        state,
        condition,
        assumptions,
        kind,
    ))
}

fn describe_located_undefined_behavior(
    site: Option<crate::kernel::UndefinedBehaviorSite>,
) -> String {
    let (prefix, expression) = match site {
        Some(crate::kernel::UndefinedBehaviorSite::Expression(expression)) => ("", expression),
        Some(crate::kernel::UndefinedBehaviorSite::Store(pointer)) => {
            ("the store through ", pointer)
        }
        None => return String::new(),
    };
    let spelling = describe_program_expression(&expression);
    // A read the printer can only spell as a kernel load (an aggregate field
    // at a byte offset) is not something the reader wrote; the C statement
    // line already names the source.
    if spelling.contains("load_") || spelling.contains("byte_offset(") {
        return String::new();
    }
    format!(
        "\n  operation: {prefix}`{}`",
        without_enclosing_parentheses(&spelling)
    )
}

/// `spelling` without one pair of parentheses around the whole of it:
/// `(a + b)` is `a + b`, while `(a) + (b)` is unchanged.
fn without_enclosing_parentheses(spelling: &str) -> &str {
    let Some(inner) = spelling
        .strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'))
    else {
        return spelling;
    };
    let mut depth = 0usize;
    for character in inner.chars() {
        match character {
            '(' => depth += 1,
            ')' if depth == 0 => return spelling,
            ')' => depth -= 1,
            _ => {}
        }
    }
    inner
}

pub(super) fn describe_function_outcome(
    outcome: &FunctionOutcome,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    match outcome {
        FunctionOutcome::Return { value, .. } => {
            format!(
                "returned {}",
                describe_execution_value(value, parameter_binding)
            )
        }
        FunctionOutcome::Throw { value, .. } => {
            format!(
                "threw {}",
                describe_execution_value(value, parameter_binding)
            )
        }
        FunctionOutcome::VerificationDiverges => "has no verified return frontier".to_string(),
        FunctionOutcome::UndefinedBehavior(kind) => describe_execution_safety_refusal(kind),
        FunctionOutcome::RuntimeError(error) => format!(
            "C operation could not be verified: {}",
            describe_runtime_error(error, parameter_binding)
        ),
    }
}

/// A call to a function that no verified source defines and no contract
/// describes, wherever verification first meets it.
pub(super) fn unknown_function_message(name: &str) -> String {
    format!(
        "unknown function `{name}`: no verified source defines it and the sidecar declares no contract for it; describe an implementation outside the verified sources with an `extern` contract in the sidecar (docs/reference/language/c.md#external-function-contracts)"
    )
}

/// Describe the obligations a call left pending. `spell_goal` writes each
/// obligation's goal line; a caller holding the execution's recorded states
/// spells it in its authored Surface form.
pub(super) fn describe_pending_call_obligations(
    pending: &[crate::kernel::ProofObligation],
    parameter_binding: ParameterBinding<'_>,
    mut spell_goal: impl FnMut(
        &crate::kernel::ProofObligation,
        &mut crate::surface::proof_diagnostics::render::MemoryStateLabels,
    ) -> String,
) -> String {
    use crate::surface::proof_diagnostics::render::MemoryStateLabels;
    let mut labels = MemoryStateLabels::naming(parameter_binding);
    let mut message = "call cannot finish with unresolved proof obligations:".to_string();
    for obligation in pending {
        if let Some(context) = describe_live_view_write_context(obligation)
            .or_else(|| obligation.context().map(str::to_owned))
        {
            message.push_str(&format!("\n  context: {context}"));
        }
        if let Some(source) = obligation.call_requirement_site() {
            message.push_str(&format!("\n  callee: {}", source.callee));
            if let Some(ordinal) = source.source_requirement_ordinal {
                message.push_str(&format!("; source contract input clause {}", ordinal + 1));
            }
        }
        message.push_str("\n  ");
        message.push_str(&spell_goal(obligation, &mut labels));
    }
    message.push_str(&labels.trace_legend());
    message
}

pub(super) fn describe_runtime_error(
    error: &crate::kernel::RuntimeError,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    match error {
        crate::kernel::RuntimeError::UnboundVariable(name) => {
            format!("unbound variable `{name}`")
        }
        crate::kernel::RuntimeError::UnknownFunction(name)
            if crate::languages::c::thread_runtime::is_publication_operation(name) =>
        {
            format!(
                "`{name}` is declared by Click's `<stdatomic.h>` projection, but only the modeled-pthread thread runtime models C11 atomic operations"
            )
        }
        crate::kernel::RuntimeError::UnknownFunction(name) => unknown_function_message(name),
        crate::kernel::RuntimeError::TypeMismatch => "type mismatch".to_string(),
        crate::kernel::RuntimeError::HeapAllocationSize => {
            crate::kernel::RuntimeError::HEAP_ALLOCATION_SIZE_MESSAGE.to_string()
        }
        crate::kernel::RuntimeError::HeapAllocationSizeAboveInt32 => {
            crate::kernel::RuntimeError::HEAP_ALLOCATION_SIZE_ABOVE_INT32_MESSAGE.to_string()
        }
        crate::kernel::RuntimeError::WideRangeRespellingMayWrap(no_wrap) => {
            describe_wide_range_no_wrap(no_wrap, parameter_binding)
        }
        crate::kernel::RuntimeError::LoadTypeMismatch {
            pointer,
            value_type,
            stored,
        } => {
            let found = match stored {
                Some(stored) => {
                    format!("found {}", describe_program_value(stored, parameter_binding))
                }
                None => "did not fit the cell's value".to_string(),
            };
            format!(
                "a {}-byte load at `{}` {found}",
                value_type.byte_width(),
                describe_pointer(pointer, parameter_binding)
            )
        }
        crate::kernel::RuntimeError::PointerConversion(message)
        | crate::kernel::RuntimeError::EnumVariant(message) => message.clone(),
        crate::kernel::RuntimeError::IndeterminatePointeeType => {
            "pointer operation has no known pointee type".to_string()
        }
        crate::kernel::RuntimeError::ThinPointerRequired { operation } => {
            crate::kernel::RuntimeError::thin_pointer_required_message(operation)
        }
        crate::kernel::RuntimeError::SliceTypeMismatch { operation } => {
            crate::kernel::RuntimeError::slice_type_mismatch_message(operation)
        }
        crate::kernel::RuntimeError::InternalRefusal { operation, reason } => format!(
            "internal error: {}",
            crate::kernel::RuntimeError::internal_refusal_detail(operation, reason)
        ),
        crate::kernel::RuntimeError::UnsupportedPointerSubtractionOffsets
        | crate::kernel::RuntimeError::UnsupportedPointerComparisonOffsets
        | crate::kernel::RuntimeError::UnsupportedFunctionPointerOffset => error.kernel_summary(),
        crate::kernel::RuntimeError::WrongArity { expected, actual } => {
            format!("wrong argument count: expected {expected}, got {actual}")
        }
        crate::kernel::RuntimeError::MissingReturn => "missing return".to_string(),
        crate::kernel::RuntimeError::MutexStorageScopeEnd { local, mutex, may_alias } => {
            let live = format!("mutex_live({})", describe_mutex_pointer(mutex, parameter_binding));
            if *may_alias {
                format!("Click cannot yet prove that {live} lies outside local storage `{local}`; its storage must outlive this scope")
            } else {
                format!("Cannot end local storage `{local}` while {live} remains initialized; call pthread_mutex_destroy before leaving its scope")
            }
        }
        crate::kernel::RuntimeError::MutexStorageInUse { mutex, .. } => {
            let subject = if matches!(mutex.base, crate::kernel::AddressBase::Heap(_)) {
                "a mutex in this allocation".to_string()
            } else {
                format!("mutex {}", describe_mutex_pointer(mutex, parameter_binding))
            };
            format!("Cannot release allocation storage while {subject} remains initialized; call pthread_mutex_destroy before releasing its storage")
        }
        crate::kernel::RuntimeError::MutexStorageSeparationRequired { allocation, storage } =>
            format!("Requires {}; initialized mutex storage must remain live",
                describe_pure_fact(&Proposition::ResourceSeparate {
                    left: Box::new(Resource::Memory(*allocation.clone())),
                    right: Box::new(Resource::Memory(*storage.clone())),
                }, parameter_binding)),
        crate::kernel::RuntimeError::MutexStorageWrite { write, storage } =>
            format!("Requires {}; initialized mutex storage is reserved until pthread_mutex_destroy",
                describe_pure_fact(&Proposition::ResourceSeparate {
                    left: Box::new(Resource::Memory(*write.clone())),
                    right: Box::new(Resource::Memory(*storage.clone())),
                }, parameter_binding)),
        crate::kernel::RuntimeError::MissingMutexStorageAlignment { mutex, alignment } =>
            format!("Requires aligned({}, {alignment})", describe_mutex_pointer(mutex, parameter_binding)),
        crate::kernel::RuntimeError::UnsupportedMutexStorageRetirement =>
            "Click does not yet support freeing or reallocating storage in a preserving guard contract; checked mutex lifetime authority is required".into(),
        crate::kernel::RuntimeError::MissingMutexGuard { mutex } => format!(
            "Requires owns mutex_guard({})",
            describe_mutex_pointer(mutex, parameter_binding)
        ),
        crate::kernel::RuntimeError::MissingMutexLive { mutex } => format!(
            "Requires owns mutex_live({})",
            describe_mutex_pointer(mutex, parameter_binding)
        ),
        crate::kernel::RuntimeError::MissingMutexUse { mutex } => format!(
            "Requires owns mutex_use({})",
            describe_mutex_pointer(mutex, parameter_binding)
        ),
        crate::kernel::RuntimeError::MissingMutexInvariant { resource, supplied } => {
            let spell = |fact: &ResourceFact| render_resource_fact_diagnostic(fact, parameter_binding);
            match supplied {
                Some(supplied) => format!(
                    "Requires {}; the selected state is {}",
                    spell(resource),
                    spell(supplied)
                ),
                None => format!("Requires {}", spell(resource)),
            }
        }
        crate::kernel::RuntimeError::MissingResource { resource } => {
            let fact = render_resource_fact_diagnostic(resource, parameter_binding);
            if matches!(resource.resource(), Resource::MutexGuard(_) | Resource::MutexLive(_) | Resource::MutexUse(_)) {
                format!("Requires {fact}")
            } else {
                format!("missing resource fact `{fact}`")
            }
        }
        crate::kernel::RuntimeError::UnestablishedAssemblyFact { assembled, fact, source } => {
            use crate::surface::proof_diagnostics::render::{MemoryStateLabels, render_proposition_labeled};
            let mut labels = MemoryStateLabels::naming(parameter_binding);
            let requirement = match source.as_deref() {
                Some(source) => describe_assembly_body_fact_source(source, &mut labels),
                None => render_proposition_labeled(fact, &mut labels),
            };
            format!(
                "assembling `{}` from the caller's bytes requires an exact body fact: missing pure fact: {}{}",
                render_resource_fact_diagnostic(assembled, parameter_binding),
                requirement,
                labels.trace_legend()
            )
        }
        crate::kernel::RuntimeError::UnbackedReturnedView { view } => format!(
            "{}: `{}`",
            crate::kernel::RuntimeError::UNBACKED_RETURNED_VIEW,
            render_resource_fact_diagnostic(view, parameter_binding)
        ),
        crate::kernel::RuntimeError::ReturnedBorrow(refusal) => {
            describe_returned_borrow(refusal, parameter_binding)
        }
        crate::kernel::RuntimeError::MissingVerifiedFunctionRule(name) => format!(
            "cannot execute call to `{name}`: the sidecar states no contract for it; state one, as a function this sidecar verifies or as an `extern` declaration"
        ),
        crate::kernel::RuntimeError::UnsupportedOpaqueFunctionContract(name) => format!(
            "cannot execute call to `{name}` opaquely: its contract refers to an internal program point that is unavailable at the call site"
        ),
        crate::kernel::RuntimeError::AbstractFunctionPointerCall(name) => {
            if let Some(source) = super::proof::callback_source_name(name) {
                format!("cannot verify call: no contract fact for the function pointer `{source}` with this call signature")
            } else {
                format!(
                    "cannot verify call through function pointer `{name}`: no matching named contract is available for this value"
                )
            }
        }
        crate::kernel::RuntimeError::ContractResourceDiagnostic { reason, held, required, memory } => {
            use crate::surface::proof_diagnostics::render::{MemoryStateLabels, render_resource_fact_labeled};
            let mut labels = MemoryStateLabels::naming(parameter_binding);
            let mut message = format!("function contract could not be applied: {reason}");
            if let Some(memory) = memory {
                message.push_str(&format!(
                    "\n  arguments read in: {}",
                    labels.state_phrase(memory)
                ));
            }
            if let Some(held) = held {
                message.push_str(&format!("\n  held: {}", render_resource_fact_labeled(held, &mut labels)));
            }
            message.push_str(&format!("\n  required: {}", render_resource_fact_labeled(required, &mut labels)));
            message.push_str(&labels.trace_legend());
            message
        }
        crate::kernel::RuntimeError::PendingCallObligations(pending) => {
            use crate::surface::proof_diagnostics::render::render_proposition_labeled;
            describe_pending_call_obligations(pending, parameter_binding, |obligation, labels| {
                format!("pending goal: {}", render_proposition_labeled(obligation.proposition(), labels))
            })
        }
        crate::kernel::RuntimeError::UnboundedWriteWithLiveView { callee, effect_source, protected } => {
            let callee = super::proof::callback_source_name(callee).unwrap_or_else(|| callee.clone());
            let effect = effect_source.as_deref().map_or_else(
                || "a write effect".to_owned(),
                |source| format!("a write effect through `{}`", render_resource_diagnostic(source.resource(), parameter_binding)),
            );
            let view = protected.as_deref().map_or_else(
                || "a memory view".to_owned(),
                |range| format!("the view `{}`", describe_memory_range(range, parameter_binding)),
            );
            format!("call to `{callee}` has no checked byte bound for {effect} while {view} is live")
        }
        crate::kernel::RuntimeError::FunctionContract(message)
        | crate::kernel::RuntimeError::InvalidContractResource(message)
        | crate::kernel::RuntimeError::UnsuppliedResourceValue(message) => {
            format!("function contract could not be applied: {message}")
        }
        crate::kernel::RuntimeError::ContractEntryInvariant(message)
        | crate::kernel::RuntimeError::UnsupportedContractEntry(message) => message.clone(),
        crate::kernel::RuntimeError::UninitializedMutex { mutex } => format!(
            "could not prove that mutex `{}` was initialized on this path",
            describe_pointer(mutex, parameter_binding)
        ),
        crate::kernel::RuntimeError::UnsupportedConcurrentMutex => {
            "Click cannot yet verify pthread workers sharing an initialized mutex".to_string()
        }
        crate::kernel::RuntimeError::InvalidFree(reason) => match reason {
            crate::kernel::InvalidFree::InteriorPointer => {
                "cannot free an interior pointer; free requires the allocation base".to_string()
            }
            crate::kernel::InvalidFree::NonHeapPointer => {
                "cannot free a pointer that is not a live heap allocation".to_string()
            }
            crate::kernel::InvalidFree::DoubleFree => {
                "cannot free an allocation whose lifetime has already ended".to_string()
            }
        },
        crate::kernel::RuntimeError::UnresolvedAllocationOutcome => {
            "malloc result was neither refined by a null check nor returned".to_string()
        }
        crate::kernel::RuntimeError::LiveAllocationLeak {
            allocation,
            resource,
        } => {
            let mut message = format!(
                "live allocation obligation was neither returned nor freed: `{}`",
                render_resource_fact_diagnostic(allocation, parameter_binding)
            );
            if let Some(resource) = resource {
                message.push_str("; held by ");
                message.push_str(&render_resource_fact_diagnostic(resource, parameter_binding));
            }
            message
        }
        crate::kernel::RuntimeError::StaleResourceAfterFree { resource } => format!(
            "resource would remain usable after its allocation is freed: `{}`",
            render_resource_fact_diagnostic(resource, parameter_binding)
        ),
        crate::kernel::RuntimeError::DuplicateResource { resource } => format!(
            "duplicate resource fact `{}`",
            render_resource_fact_diagnostic(resource, parameter_binding)
        ),
        crate::kernel::RuntimeError::OverlappingOwnedMemoryResources { left, right } => format!(
            "overlapping owned memory resource facts `owns {}` and `owns {}`",
            describe_memory_range(left, parameter_binding),
            describe_memory_range(right, parameter_binding)
        ),
        crate::kernel::RuntimeError::OverlappingContractInputView { owned, viewed } => format!(
            "the contract's `views` clause overlaps its own `owns` clause: `{}` overlaps `{}`",
            render_resource_fact_diagnostic(viewed, parameter_binding),
            render_resource_fact_diagnostic(owned, parameter_binding),
        ),
        crate::kernel::RuntimeError::ProducedCompositeOverlapsHeldResource {
            produced,
            piece,
            held,
        } => format!(
            "produced composite `{}` overlaps a resource the caller already holds: \
             its body `{}` overlaps `{}`",
            render_resource_diagnostic(produced.resource(), parameter_binding),
            render_resource_fact_diagnostic(piece, parameter_binding),
            render_resource_fact_diagnostic(held, parameter_binding)
        ),
        crate::kernel::RuntimeError::BorrowRefusal(diagnostic) => {
            describe_borrow_refusal(diagnostic, parameter_binding)
        }
    }
}

/// The kernel uses the safety-refusal type for one documented modeling limit.
pub(super) fn undefined_behavior_refusal_kind(
    kind: &crate::kernel::UndefinedBehavior,
) -> ClickErrorKind {
    match kind {
        crate::kernel::UndefinedBehavior::OnePastEndComparison => ClickErrorKind::Unsupported,
        _ => ClickErrorKind::Proof,
    }
}

/// Describes a refused safety check using the language's actual semantics.
pub(super) fn describe_execution_safety_refusal(kind: &crate::kernel::UndefinedBehavior) -> String {
    match kind {
        crate::kernel::UndefinedBehavior::OnePastEndComparison => {
            format!("unsupported C operation: {}", kind.description())
        }
        _ => format!("undefined behavior: {}", kind.description()),
    }
}

/// Distinguish a modeled operation's refusal from known Click limitations
/// and inconsistent checking state.
pub(super) fn runtime_refusal_kind(error: &crate::kernel::RuntimeError) -> ClickErrorKind {
    match error {
        crate::kernel::RuntimeError::UnsupportedConcurrentMutex
        | crate::kernel::RuntimeError::UnsupportedMutexStorageRetirement
        | crate::kernel::RuntimeError::MutexStorageScopeEnd {
            may_alias: true, ..
        } => ClickErrorKind::Internal,
        crate::kernel::RuntimeError::ContractEntryInvariant(_)
        | crate::kernel::RuntimeError::InternalRefusal { .. } => ClickErrorKind::Internal,
        crate::kernel::RuntimeError::UnsupportedOpaqueFunctionContract(_)
        | crate::kernel::RuntimeError::UnsupportedContractEntry(_) => ClickErrorKind::Unsupported,
        _ => ClickErrorKind::Proof,
    }
}

pub(super) fn runtime_proof_refusal(error: &crate::kernel::RuntimeError) -> super::ProofRefusal {
    match error {
        crate::kernel::RuntimeError::InvalidContractResource(_)
        | crate::kernel::RuntimeError::OverlappingContractInputView { .. } => {
            super::ProofRefusal::Contract
        }
        _ => super::ProofRefusal::Tactic,
    }
}

fn describe_returned_borrow(
    refusal: &crate::kernel::ReturnedBorrowRefusal,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    use crate::kernel::ReturnedBorrowReason;

    let render = |fact: &ResourceFact| render_resource_fact_diagnostic(fact, parameter_binding);
    let output = render_resource_diagnostic(refusal.output.resource(), parameter_binding);
    let output = if refusal.output.is_view() {
        format!("view({output})")
    } else {
        output
    };
    let prefix = format!("cannot produce `{output}` as a borrow");
    match &refusal.reason {
        ReturnedBorrowReason::ExplicitSourceRequired => format!(
            "the produced borrowing composite `{output}` needs an explicit borrow source declared with `from`"
        ),
        ReturnedBorrowReason::UnevaluableSource => {
            format!("{prefix}. The input view named by `from` could not be evaluated at entry.")
        }
        ReturnedBorrowReason::InactiveSource => {
            format!("{prefix}. The selected input supplies no live borrow at this call.")
        }
        ReturnedBorrowReason::UnrecoverableSource(source) => format!(
            "{prefix} from `{}`. The source must have backing that can be recovered directly when the borrow ends.",
            render(source)
        ),
        ReturnedBorrowReason::UncoveredView { source, viewed } => {
            let mut message = format!(
                "{prefix}. The selected input `{}` does not establish coverage of `{}`.",
                render(source),
                render(viewed)
            );
            if source.memory_view_range().is_some() && viewed.memory_view_range().is_some() {
                message.push_str(
                    " Use an input that covers the view or prove coverage with `contains(memory(...), memory(...))`.",
                );
            } else {
                message.push_str(" Use an input view covering the same resource.");
            }
            message
        }
        ReturnedBorrowReason::MissingOutput => {
            format!("{prefix}. The proof must establish one folded output resource.")
        }
        ReturnedBorrowReason::MissingHold(source) => format!(
            "{prefix} from `{}`. The proof must fold the output with a live borrow from that input.",
            render(source)
        ),
    }
}

/// The D13 shape for a refusal that is a conflict between two named things:
/// where the borrow came from, what it protects, and what
/// the refused operation attempted. Both halves are bounded facts from the
/// refusal subject; nothing here reads the ledger or the resource frame.
fn describe_borrow_conflict(
    diagnostic: &crate::kernel::BorrowRefusalDiagnostic,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    let subject = diagnostic.subject();
    let conflicting = subject.conflicting_resource_fact()?;
    let conflicting = render_resource_fact_diagnostic(conflicting, parameter_binding);
    if diagnostic.operation() == crate::kernel::BorrowRefusalOperation::Entry {
        let viewed = subject.resource_fact()?;
        // This message follows the proof's own sentence about the contract
        // input, so it names the two clauses directly and adds no prefix.
        return Some(format!(
            "the contract's `views` clause overlaps its own `owns` clause: `{}` is already supported by `{conflicting}`; \
             use `owns` when the contract already holds write permission",
            render_resource_fact_diagnostic(viewed, parameter_binding)
        ));
    }
    let attempted = subject.memory_range()?;
    if subject.origin().is_none() {
        let attempted = describe_memory_range(attempted, parameter_binding);
        return match diagnostic.category() {
            crate::kernel::BorrowRefusalCategory::ProvenOverlap => Some(format!(
                "the call's write range `{attempted}` overlaps the live view `{conflicting}`"
            )),
            crate::kernel::BorrowRefusalCategory::SeparationUnproved => Some(format!(
                "the call's write range `{attempted}` must be proved separate from the live view `{conflicting}`"
            )),
            _ => None,
        };
    }
    let origin = match subject.origin()? {
        crate::kernel::BorrowOriginKind::LocalStorage => "a borrow of local storage",
        crate::kernel::BorrowOriginKind::ContractInputView => "an input `views` clause",
        crate::kernel::BorrowOriginKind::LentOwner => "ownership lent at an earlier call",
        crate::kernel::BorrowOriginKind::Reborrow => "a borrow of an existing view",
    };
    Some(format!(
        "the attempted access to `{}` overlaps the live borrow of `{conflicting}` from {origin}",
        describe_memory_range(attempted, parameter_binding)
    ))
}

pub(in crate::surface) fn describe_borrow_refusal(
    diagnostic: &crate::kernel::BorrowRefusalDiagnostic,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    if let Some(conflict) = describe_borrow_conflict(diagnostic, parameter_binding) {
        return conflict;
    }
    use crate::kernel::{BorrowRefusalCategory, BorrowRefusalOperation};

    let subject = diagnostic.subject();
    if diagnostic.category() == BorrowRefusalCategory::Missing
        && diagnostic.operation() == BorrowRefusalOperation::Plan
        && let Some(view) = subject
            .resource_fact()
            .filter(|resource| resource.is_view())
    {
        return format!(
            "cannot supply `{}` at this call. The caller needs an owner or a live view that covers it.",
            render_resource_fact_diagnostic(view, parameter_binding)
        );
    }
    let operation = match diagnostic.operation() {
        BorrowRefusalOperation::Validate => "cannot use this borrow",
        BorrowRefusalOperation::Plan => "cannot prepare the call's borrow",
        BorrowRefusalOperation::Entry => "cannot establish the input borrow",
        BorrowRefusalOperation::Recovery => "cannot recover the borrowed resource",
        BorrowRefusalOperation::Transition => "cannot change this borrow",
        BorrowRefusalOperation::MemoryAccess => "cannot access the borrowed resource",
    };
    let reason = match diagnostic.category() {
        BorrowRefusalCategory::ProvenOverlap => "A required resource overlaps a live borrow",
        BorrowRefusalCategory::SeparationUnproved => "The requested ranges must be proved separate",
        BorrowRefusalCategory::WrongHolder => "This path does not hold the required borrow",
        BorrowRefusalCategory::WrongArena => "The borrow belongs to another proof",
        BorrowRefusalCategory::WrongScope => "The borrow belongs to a different scope",
        BorrowRefusalCategory::ActiveDependency => "A live borrow still depends on this resource",
        BorrowRefusalCategory::StalePredecessor => "The borrow evidence is from an earlier state",
        BorrowRefusalCategory::Recovery => "The borrow cannot be recovered from this state",
        BorrowRefusalCategory::Lifetime => "The required borrow is outside its lifetime",
        BorrowRefusalCategory::Unsupported => "Borrowing this resource shape is unsupported",
        BorrowRefusalCategory::Missing => {
            "The required view or its backing resource is unavailable"
        }
        BorrowRefusalCategory::InvalidEvidence => "The borrow evidence is invalid",
    };
    let selected = subject
        .resource_fact()
        .map(|resource| render_resource_fact_diagnostic(resource, parameter_binding))
        .or_else(|| {
            subject
                .memory_range()
                .map(|range| describe_memory_range(range, parameter_binding))
        });
    let selected = selected.map_or_else(String::new, |selected| format!(" for `{selected}`"));
    format!("{operation}{selected}. {reason}.")
}

/// One iterated guarded-ownership fact, spelled as the clause it came from:
/// the bounded index, the guard, and the element range at that index, plus
/// the indices currently taken out.
pub(in crate::surface) fn describe_iterated_memory(
    iterated: &crate::kernel::IteratedMemory,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    let index = OldMachineTerm::var(crate::kernel::Variable(u64::MAX - 7));
    // Iterated ownership's element_range constructs signed int32 bounds.
    let word = |term| describe_machine_word(term, MachineIntegerType::Int32, parameter_binding);
    let (lower, upper) = iterated.retained_bounds();
    let element = iterated.element_range(&index);
    let (start, end) = element.retained_bounds();
    let spelled_index = describe_bitvector_with_context(&index, parameter_binding);
    let element = format!(
        "{}[{}..{}]",
        describe_pointer(element.base(), parameter_binding),
        word(start.operand_view()),
        word(end.operand_view())
    )
    .replace(&spelled_index, "k");
    let guard_base = describe_pointer(iterated.guard().base(), parameter_binding);
    let mut text = format!(
        "forall k in {}..{} where {}[k] {} {}: {} (the iterated clause of `{}`)",
        word(lower.operand_view()),
        word(upper.operand_view()),
        guard_base,
        if iterated.guard().holds_when_equal() {
            "=="
        } else {
            "!="
        },
        word(iterated.guard().value_operand()),
        element,
        iterated.owner()
    );
    if !iterated.holes().is_empty() {
        text.push_str(&format!(
            ", with index {} taken out",
            iterated
                .holes()
                .iter()
                .map(|hole| word(hole.operand_view()))
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    text
}

pub(super) fn describe_resource_subject(resource: &ResourceSubject) -> String {
    match resource {
        ResourceSubject::At { selector, resource } => format!(
            "at({}, {})",
            describe_program_point_selector(selector),
            describe_resource_subject(resource)
        ),
        ResourceSubject::Emp => "separation::emp".into(),
        ResourceSubject::Star(a, b) => format!(
            "({} * {})",
            describe_resource_subject(a),
            describe_resource_subject(b)
        ),
        ResourceSubject::Footprint(region) => {
            format!("{}.footprint", describe_code_region_ref(region))
        }
        ResourceSubject::ParameterObject { region, name } => {
            format!(
                "memory({}.parameter({name}))",
                describe_code_region_ref(region)
            )
        }
        ResourceSubject::Instance {
            name,
            at: Some(selector),
            ..
        } => format!("at({}, {name})", describe_program_point_selector(selector)),
        ResourceSubject::Parameter { name, .. } | ResourceSubject::Instance { name, .. } => {
            name.clone()
        }
        ResourceSubject::Shadowed { depth, name } => format!("shadowed({depth}, {name})"),
        ResourceSubject::Captured { source, .. } => describe_resource_subject(source),
        ResourceSubject::Memory(segment) => {
            format!("memory({})", describe_contract_segment(segment))
        }
        ResourceSubject::SavedMemory { base, start, end } => {
            if end.is_none()
                && let Some(referent) = reference_referent_place(base)
                && match start {
                    SyntaxTerm::IntegerLiteral(zero) => zero == "0",
                    SyntaxTerm::ProgramExpression(ProgramExpression::Value(zero)) => {
                        *zero == int32(0)
                    }
                    _ => false,
                }
            {
                return format!("memory({referent})");
            }
            let rendered_base = describe_contract_expression(base);
            let start = describe_contract_expression(start);
            match end {
                Some(end) => {
                    let bounds = format!("{start}..{}", describe_contract_expression(end));
                    format!(
                        "memory({})",
                        describe_indexed_pointer(&rendered_base, &bounds)
                    )
                }
                None => format!(
                    "memory({})",
                    describe_indexed_pointer(&rendered_base, &start)
                ),
            }
        }
        ResourceSubject::Declared {
            name,
            arguments,
            whole_iterated,
            ..
        } => format!(
            "{name}({}){}",
            arguments
                .iter()
                .map(describe_contract_expression)
                .collect::<Vec<_>>()
                .join(", "),
            if *whole_iterated { "[..]" } else { "" }
        ),
        ResourceSubject::Authority(protected) => match protected.as_ref() {
            crate::surface::ResourceClause::Declared { name, .. } => format!(
                "authority({name}({}))",
                crate::surface::authority_subject_arguments(protected)
                    .iter()
                    .map(|argument| match argument {
                        SyntaxTerm::ResourceWildcard => "_".to_string(),
                        argument => describe_contract_expression(argument),
                    })
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            _ => "authority(...)".to_string(),
        },
    }
}

/// Recover whole structs or contiguous field slots from byte coordinates.
fn describe_layout_place_range(
    layout: &crate::languages::interface::RecordLayout,
    name: &str,
    low: u64,
    high: u64,
) -> Option<String> {
    let size = u64::from(layout.size().bytes()?);
    if size == 0 || low >= high {
        return None;
    }
    if low.is_multiple_of(size) && high.is_multiple_of(size) {
        return Some(if low == 0 && high == size {
            describe_pointee_place(name)
        } else if high - low == size {
            format!("{name}[{}]", low / size)
        } else {
            format!("{name}[{}..{}]", low / size, high / size)
        });
    }
    let index = low / size;
    if (high - 1) / size != index {
        return None;
    }
    let (low, high) = (low % size, high - index * size);
    let member = |field: &str| {
        if index == 0 {
            describe_field_place(name, field)
        } else {
            format!("{name}[{index}].{field}")
        }
    };
    // A symbolic layout's fields have no byte places.
    layout.size().bytes()?;
    let mut fields = layout.fields().iter().collect::<Vec<_>>();
    fields.sort_by_key(|(_, field)| field.offset_bytes());
    for (position, (field_name, field)) in fields.iter().enumerate() {
        let field_low = u64::from(field.offset_bytes());
        let slot_high = fields
            .get(position + 1)
            .map_or(size, |(_, next)| u64::from(next.offset_bytes()));
        if low == field_low
            && (high == slot_high
                || high == field_low + u64::from(field.byte_width())
                || (field.interface_type().is_pointer() && low < high && high <= slot_high))
        {
            return Some(member(field_name));
        }
        // A single scalar array element keeps its field/index spelling even
        // when the range base has folded the index into a byte offset.
        if !field.interface_type().is_pointer()
            && field.struct_name().is_none()
            && field.array_shape().is_none_or(|shape| shape.len() == 1)
            && let Some(width) =
                scalar_element_width(field.interface_type()).map(|width| width as u64)
            && low >= field_low
            && high <= field_low + u64::from(field.byte_width())
            && high - low == width
            && (low - field_low).is_multiple_of(width)
        {
            return Some(format!(
                "{}[{}]",
                member(field_name),
                (low - field_low) / width
            ));
        }
    }
    // Leaf slots preserve dotted names for a partial embedded aggregate.
    let mut leaves = layout.leaf_field_offsets().collect::<Vec<_>>();
    leaves.sort_by_key(|(_, offset)| *offset);
    let mut places = Vec::new();
    let mut cursor = low;
    for (position, (field, offset)) in leaves.iter().enumerate() {
        let start = u64::from(*offset);
        let end = leaves
            .get(position + 1)
            .map_or(size, |(_, next)| u64::from(*next));
        if start == cursor && end <= high {
            places.push(member(field));
            cursor = end;
        }
    }
    if cursor != high || places.is_empty() {
        return None;
    }
    Some(if places.len() == 1 {
        places.remove(0)
    } else {
        let limit = diagnostic_item_limit();
        let mut shown = places.iter().take(limit).cloned().collect::<Vec<_>>();
        if places.len() > limit {
            shown.push(format!("… {} more omitted", places.len() - limit));
        }
        format!("{{{}}}", shown.join(", "))
    })
}

fn describe_struct_place_range(
    range: &MemoryRange,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    let start = u64::from(range.constant_start()?);
    let end = u64::from(range.constant_end()?);
    let width = u64::from(range.element_width());
    for (parameter, argument) in parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
    {
        let Some(base) = argument.pointer_literal() else {
            continue;
        };
        if parameter.is_struct_value()
            || parameter
                .interface_type()
                .pointee_type()
                .is_some_and(|ty| ty.is_pointer())
        {
            continue;
        }
        let Some(layout) = parameter
            .pointee_struct_layout()
            .or_else(|| parameter.struct_layout())
        else {
            continue;
        };
        if let Some(offset) = diagnostic_pointer_element_index_from_base(range.base(), base, 1)
            .and_then(|offset| offset.as_const())
            && let Some(place) = describe_layout_place_range(
                layout,
                &crate::surface::surface_parameter_binding(parameter.binding_name()).to_string(),
                u64::from(offset) + start * width,
                u64::from(offset) + end * width,
            )
        {
            return Some(place);
        }
        // A recursive struct pointer field has the same known layout as its
        // parent. Do not infer that layout for pointers to another type.
        if let Some(field_name) =
            describe_parameter_struct_field_pointer(range.base(), parameter, base.address())
            && let Some((_, field)) = layout.fields().iter().find(|(name, _)| {
                field_name
                    == describe_field_place(
                        &crate::surface::surface_parameter_binding(parameter.binding_name())
                            .to_string(),
                        name,
                    )
            })
            && field.struct_name().is_some()
            && field.struct_name() == parameter.struct_name()
            && let Some(place) =
                describe_layout_place_range(layout, &field_name, start * width, end * width)
        {
            return Some(place);
        }
    }
    None
}

/// A range inside one scalar array field of a struct, spelled from the
/// field: `p->a[i]`, `p->a[0..4]` or `h->in->a[i]`, for bounds the lowering
/// wrote as byte offsets from the struct. Display only.
fn describe_struct_array_field_range(
    range: &MemoryRange,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    let (base, layout, start, end) = struct_byte_bounds(range, parameter_binding)?;
    let (field, start, end) = scalar_array_field_indices(&layout, &start, &end)?;
    let place = describe_field_place(&base, field);
    if is_one_element(&start, &end) {
        return Some(format!(
            "{place}[{}]",
            describe_bitvector_with_context(&start, parameter_binding)
        ));
    }
    Some(format!(
        "{place}[{}..{}]",
        describe_bitvector_with_context(&start, parameter_binding),
        describe_bitvector_with_context(&end, parameter_binding)
    ))
}

/// The spelling of the pointer whose struct `range` lies in, that struct's
/// layout, and the range's bounds as byte offsets from the pointer: a
/// pointer parameter, or a pointer field some load read.
fn struct_byte_bounds(
    range: &MemoryRange,
    parameter_binding: ParameterBinding<'_>,
) -> Option<(
    String,
    crate::languages::interface::RecordLayout,
    OldMachineTerm,
    OldMachineTerm,
)> {
    if range.kind() != crate::kernel::RangeIndexKind::Int32 {
        return None;
    }
    let bounds = |offset: OldMachineTerm| {
        let bytes = |index: &OldMachineTerm| {
            Some(bitvector32_add(
                offset.clone(),
                rescale_range_index(index, range.element_width(), 1)?,
            ))
        };
        Some((bytes(range.start())?, bytes(range.end())?))
    };
    if let Some((parameter, layout, offset)) = parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
        .find_map(|(parameter, argument)| {
            let base = argument.pointer_literal()?;
            if parameter.is_struct_value()
                || parameter
                    .interface_type()
                    .pointee_type()
                    .is_some_and(|ty| ty.is_pointer())
            {
                return None;
            }
            let layout = parameter
                .pointee_struct_layout()
                .or_else(|| parameter.struct_layout())?;
            let offset = pointer_offset_bytes(&range.base().offset_from_base(base.address())?)?;
            Some((parameter, layout, offset))
        })
    {
        let (start, end) = bounds(offset)?;
        return Some((
            crate::surface::surface_parameter_binding(parameter.binding_name()).to_string(),
            layout.clone(),
            start,
            end,
        ));
    }
    let (address, offset) = loaded_pointer_split(range.base())?;
    let layout =
        object_fields::ambient_struct_layout(&pointee_struct_at(&address, parameter_binding)?)?;
    let base = describe_load_at(&address, parameter_binding);
    if !is_place_spelling(&base) {
        return None;
    }
    let (start, end) = bounds(offset)?;
    Some((base, layout, start, end))
}

/// A pointer offset as a byte count: `i * 4 + 8` for `Int32Scaled(i, 4) +
/// 8`. Display only; a 64-bit scaled index is not narrowed.
fn pointer_offset_bytes(offset: &AddressOffset) -> Option<OldMachineTerm> {
    match offset.view() {
        OffsetView::Constant(bytes) => {
            Some(OldMachineTerm::constant(i32::try_from(bytes).ok()? as u32))
        }
        OffsetView::Int32Scaled {
            index: value,
            byte_width,
        } => Some(match byte_width {
            1 => value.structural_value().clone(),
            width => super::lowering::bitvector32_multiply(
                value.structural_value().clone(),
                OldMachineTerm::constant(i32::try_from(width).ok()? as u32),
            ),
        }),
        OffsetView::Add(left, right) => Some(bitvector32_add(
            pointer_offset_bytes(left)?,
            pointer_offset_bytes(right)?,
        )),
        OffsetView::Int64Scaled { .. } | OffsetView::Variable(_) => None,
    }
}

/// The scalar array field of `layout` holding the byte range `start..end`,
/// with the range as element indices of that field. The field is the one
/// the constant part of `start` falls in; constant bounds must also lie
/// inside it. `None` when the bounds are not whole elements of the field.
fn scalar_array_field_indices<'a>(
    layout: &'a crate::languages::interface::RecordLayout,
    start: &OldMachineTerm,
    end: &OldMachineTerm,
) -> Option<(&'a str, OldMachineTerm, OldMachineTerm)> {
    let anchor = constant_addend(start)?;
    layout.size().bytes()?;
    let (name, field) = layout.fields().iter().find(|(_, field)| {
        let low = i64::from(field.offset_bytes());
        !field.interface_type().is_pointer()
            && field.struct_name().is_none()
            && field.array_shape().is_none_or(|shape| shape.len() == 1)
            && scalar_element_width(field.interface_type()).is_some()
            && low <= anchor
            && anchor < low + i64::from(field.byte_width())
    })?;
    let width = u32::try_from(scalar_element_width(field.interface_type())?).ok()?;
    let offset = field.offset_bytes();
    let index = |bytes: &OldMachineTerm| {
        if offset.is_multiple_of(width) {
            subtract_constant(&exact_quotient(bytes, width)?, offset / width)
        } else {
            exact_quotient(&subtract_constant(bytes, offset)?, width)
        }
    };
    let (start, end) = (index(start)?, index(end)?);
    let length = field.byte_width() / width;
    if let (Some(low), Some(high)) = (start.as_const(), end.as_const())
        && !(low as i32 >= 0 && low < high && high <= length)
    {
        return None;
    }
    Some((name.as_str(), start, end))
}

/// The constant summand of a byte offset: `8` in `8 + i * 4`, `0` in
/// `i * 4`. Display only; it picks the field a symbolic offset starts in.
fn constant_addend(term: &OldMachineTerm) -> Option<i64> {
    if let Some(value) = term.as_const() {
        return Some(i64::from(value as i32));
    }
    match term {
        literal_word if let Some(value) = &literal_word.written_word32_bits() => {
            Some(i64::from(constant_u32(*value) as i32))
        }
        binary_term!(Int32, Add, left, right) => {
            Some(constant_addend(left)? + constant_addend(right)?)
        }
        binary_term!(Int32, Subtract, left, right) => {
            Some(constant_addend(left)? - constant_addend(right)?)
        }
        binary_term!(Int32, Multiply, left, right) => match (left.as_const(), right.as_const()) {
            (_, Some(factor)) => Some(constant_addend(left)? * i64::from(factor as i32)),
            (Some(factor), _) => Some(i64::from(factor as i32) * constant_addend(right)?),
            _ => Some(0),
        },
        OldMachineTerm::RetainedVariable(_) => Some(0),
        _ => None,
    }
}

/// `term - amount`, folding the constant into a constant summand.
fn subtract_constant(term: &OldMachineTerm, amount: u32) -> Option<OldMachineTerm> {
    if amount == 0 {
        return Some(term.clone());
    }
    match term {
        literal_word if let Some(value) = &literal_word.written_word32_bits() => Some(
            OldMachineTerm::constant(constant_u32(*value).wrapping_sub(amount)),
        ),
        binary_term!(Int32, Add, left, right) => {
            if let Some(left) = left.as_const() {
                return Some(bitvector32_add(
                    OldMachineTerm::constant(left.wrapping_sub(amount)),
                    right.as_ref().clone(),
                ));
            }
            if let Some(right) = right.as_const() {
                return Some(bitvector32_add(
                    left.as_ref().clone(),
                    OldMachineTerm::constant(right.wrapping_sub(amount)),
                ));
            }
            None
        }
        _ => None,
    }
}

/// `term / width` when the term is visibly a multiple of `width`: a
/// constant multiple, a product by such a constant, or a sum or difference
/// of those. Display only.
fn exact_quotient(term: &OldMachineTerm, width: u32) -> Option<OldMachineTerm> {
    if width == 1 {
        return Some(term.clone());
    }
    match term {
        literal_word if let Some(value) = &literal_word.written_word32_bits() => {
            let value = constant_u32(*value) as i32;
            (value % width as i32 == 0)
                .then(|| OldMachineTerm::constant((value / width as i32) as u32))
        }
        binary_term!(Int32, Multiply, left, right) => {
            let (factor, constant) = match (left.as_const(), right.as_const()) {
                (_, Some(constant)) => (left.as_ref(), constant),
                (Some(constant), _) => (right.as_ref(), constant),
                _ => return None,
            };
            if !constant.is_multiple_of(width) {
                return None;
            }
            Some(match constant / width {
                1 => factor.clone(),
                multiple => super::lowering::bitvector32_multiply(
                    factor.clone(),
                    OldMachineTerm::constant(multiple),
                ),
            })
        }
        binary_term!(Int32, Add, left, right) => Some(bitvector32_add(
            exact_quotient(left, width)?,
            exact_quotient(right, width)?,
        )),
        _ => None,
    }
}

pub(super) fn describe_memory_range(
    range: &MemoryRange,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    // A wide range is spelled from its base and its own 64-bit bounds.
    let (start, end) = range.retained_bounds();
    if range.kind() == crate::kernel::RangeIndexKind::UInt64 {
        let describe_bound = |bound: &StoredMachineTerm| {
            let operand = bound.operand_view();
            // A written range bound names its field in this diagnostic.
            // Retaining the read descriptor also makes its point available
            // to the proof printer, which has a separate spelling policy.
            if bound.root().is_none()
                && matches!(operand, MachineOperandView::Shared(_))
                && operand.read_kind().is_some()
            {
                return describe_machine_operand(operand, parameter_binding);
            }
            describe_machine_word(operand, MachineIntegerType::UInt64, parameter_binding)
        };
        return format!(
            "{}[{}..{}]",
            describe_pointer(range.base(), parameter_binding),
            describe_bound(start),
            describe_bound(end)
        );
    }
    if let Some(place) = describe_struct_place_range(range, parameter_binding) {
        return place;
    }
    if let Some(place) = describe_struct_array_field_range(range, parameter_binding) {
        return place;
    }
    if let Some(place) = object_fields::object_range_spelling(range) {
        return place;
    }
    // Elements behind a pointer field are spelled from the field:
    // `a->data[0..n]`.
    for (parameter, argument) in parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
    {
        let Some(base) = argument.pointer_literal() else {
            continue;
        };
        if let Some(field) =
            describe_parameter_struct_field_pointer(range.base(), parameter, base.address())
        {
            let layout = parameter
                .pointee_struct_layout()
                .or_else(|| parameter.struct_layout());
            let slot = layout.and_then(|layout| {
                layout.fields().iter().find_map(|(name, slot)| {
                    (field
                        == describe_field_place(
                            &crate::surface::surface_parameter_binding(parameter.binding_name())
                                .to_string(),
                            name,
                        ))
                    .then_some(slot)
                })
            });
            let width = slot
                .filter(|slot| slot.struct_name().is_none())
                .and_then(|slot| {
                    slot.interface_type()
                        .pointee_type()
                        .map(|pointee| diagnostic_c_type_byte_width(pointee, slot.byte_width()))
                })
                .and_then(|width| u32::try_from(width).ok())
                .unwrap_or(1);
            let start = rescale_range_index(range.start(), range.element_width(), width);
            let end = rescale_range_index(range.end(), range.element_width(), width);
            let (field, start, end) = match (start, end) {
                (Some(start), Some(end))
                    if slot.is_some_and(|slot| slot.struct_name().is_none()) =>
                {
                    (field, start, end)
                }
                _ => (
                    format!("((char *){field})"),
                    rescale_range_index(range.start(), range.element_width(), 1)
                        .expect("byte scale"),
                    rescale_range_index(range.end(), range.element_width(), 1).expect("byte scale"),
                ),
            };
            return format!(
                "{field}[{}..{}]",
                describe_bitvector_with_context(&start, parameter_binding),
                describe_bitvector_with_context(&end, parameter_binding)
            );
        }
    }
    if let Some(description) = describe_loaded_pointer_range(range, parameter_binding) {
        return description;
    }
    if let Some(description) = describe_parameter_relative_range(range, parameter_binding) {
        return description;
    }
    if let Some(description) = describe_indexed_base_range(range, parameter_binding) {
        return description;
    }
    // A range over a named object starts at the object itself (`g[0..4]`),
    // not at a pointer to it.
    let base = match named_object_block(&range.base().base, parameter_binding) {
        Some(name) if matches!(range.base().offset.view(), OffsetView::Constant(0)) => name,
        _ => {
            let cell = describe_pointer(range.base(), parameter_binding);
            // One element at an address spelled as a member or a byte offset
            // is that cell; `p->data[2][0..1]` would read as a second index.
            // A bare name or an elided address keeps its range.
            let compound = cell.starts_with("(char *)")
                || cell.contains("->")
                || cell.contains("].")
                || cell.ends_with(']');
            let one_element = range.constant_start() == Some(0) && range.constant_end() == Some(1);
            if compound && one_element {
                return cell;
            }
            // One element at a named object's address is that object, as a
            // clause writes it: `second`, not `&second[0..1]`.
            if one_element
                && let Some(name) = cell.strip_prefix('&')
                && name
                    .chars()
                    .all(|character| character.is_alphanumeric() || "_:".contains(character))
            {
                return name.to_string();
            }
            cell
        }
    };
    format!(
        "{}[{}..{}]",
        base,
        describe_machine_word(
            start.operand_view(),
            MachineIntegerType::Int32,
            parameter_binding
        ),
        describe_machine_word(
            end.operand_view(),
            MachineIntegerType::Int32,
            parameter_binding
        )
    )
}

/// A range whose base is another pointer advanced by a scaled index, the
/// address of `p[i]` for an index `i` of the range's element width, spelled
/// from that pointer: `s->data[s->len]` for the one element at the address a
/// read through a loaded pointer forms, rather than an unnamed base. Only a
/// base the describer can name takes part.
fn describe_indexed_base_range(
    range: &MemoryRange,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    let width = i64::from(range.element_width());
    let OffsetView::Add(rest, last) = range.base().offset.view() else {
        return None;
    };
    let index = match last.view() {
        OffsetView::Int64Scaled {
            index, byte_width, ..
        }
        | OffsetView::Int32Scaled { index, byte_width }
            if byte_width == width =>
        {
            index
        }
        _ => return None,
    };
    let root = range.base().with_offset(rest.clone());
    let base = describe_pointer(&root, parameter_binding);
    if base.contains("the pointer value at this program point") || base.contains('…') {
        return None;
    }
    let index = describe_machine_operand(index.operand_view_preserving_casts(), parameter_binding);
    match (range.constant_start(), range.constant_end()) {
        (Some(0), Some(1)) => Some(format!("{base}[{index}]")),
        (Some(start), Some(end)) => Some(format!("{base}[({index} + {start})..({index} + {end})]")),
        _ => None,
    }
}

/// The source name of the object a block holds: a local, global or static
/// by its declared name, and the null block as `NULL`. `None` for blocks the
/// verifier introduced (heap allocations, temporaries, symbolic pointers),
/// which no source text names.
fn named_object_block(
    block: &AddressBase,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    if matches!(block, AddressBase::Concrete(name) if name == "null") {
        return Some("NULL".to_string());
    }
    describe_memory_block(block, parameter_binding)
}

pub(super) fn describe_parameter_relative_range(
    range: &MemoryRange,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    let (parameter, base_index) = parameter_relative_base(range, parameter_binding)?;
    let (start, end) = parameter_relative_endpoints(&base_index, range);
    let from = range.element_width();
    let to = u32::try_from(diagnostic_parameter_element_width(parameter)).ok()?;
    let (name, start, end) = match (
        rescale_range_index(&start, from, to),
        rescale_range_index(&end, from, to),
    ) {
        (Some(start), Some(end)) => (
            crate::surface::surface_parameter_binding(parameter.binding_name()).to_string(),
            start,
            end,
        ),
        _ => (
            format!(
                "((char *){})",
                crate::surface::surface_parameter_binding(parameter.binding_name())
            ),
            rescale_range_index(&start, from, 1)?,
            rescale_range_index(&end, from, 1)?,
        ),
    };
    if let (Some(low), Some(high)) = (start.as_const(), end.as_const())
        && low.checked_add(1) == Some(high)
    {
        // A whole element behind a reference parameter is its referent.
        // An explicit byte slice keeps its exact span and cast spelling.
        if low == 0
            && name
                == crate::surface::surface_parameter_binding(parameter.binding_name()).to_string()
            && parameter.is_reference()
        {
            return Some(parameter.name().to_string());
        }
        return Some(format!("{}[{low}]", name));
    }
    // One element at a symbolic index is that element: `bytes[index]`.
    if range_end_is_next_element(&start, &end) {
        return Some(format!(
            "{}[{}]",
            name,
            describe_bitvector_with_context(&start, parameter_binding)
        ));
    }
    Some(format!(
        "{}[{}..{}]",
        name,
        describe_bitvector_with_context(&start, parameter_binding),
        describe_bitvector_with_context(&end, parameter_binding)
    ))
}

/// Whether `start..end` is one element: constants one apart, or `end`
/// written as `start + 1`.
fn is_one_element(start: &OldMachineTerm, end: &OldMachineTerm) -> bool {
    match (start.as_const(), end.as_const()) {
        (Some(start), Some(end)) => start.checked_add(1) == Some(end),
        _ => range_end_is_next_element(start, end),
    }
}

/// Whether `end` is written as `start + 1`, so the range is one element.
fn range_end_is_next_element(start: &OldMachineTerm, end: &OldMachineTerm) -> bool {
    let one =
        |term: &OldMachineTerm| term.as_const() == Some(1) || term.uint64_as_const() == Some(1);
    match end {
        binary_term!(Int32, Add, left, right)
        | OldMachineTerm::RetainedBinary {
            format: MachineIntegerType::Int64 | MachineIntegerType::UInt64,
            op: MachineBinaryOp::Add,
            left,
            right,
        } => (left.as_ref() == start && one(right)) || (right.as_ref() == start && one(left)),
        _ => false,
    }
}

/// The parameter a range is spelled against, with the element index of the
/// range's base from that parameter's base.
///
/// Every external pointer parameter shares one block, so the block alone does
/// not say which parameter an address was formed from. The address's offset
/// does: `src + k * 4` retains `src`'s offset summand and not `dst`'s. The
/// range is spelled against the parameter whose base it retains; an address
/// that retains no parameter's base is not spelled as a difference from one.
fn parameter_relative_base<'a>(
    range: &MemoryRange,
    parameter_binding: ParameterBinding<'a>,
) -> Option<(
    &'a crate::languages::interface::ImportedParameter,
    OldMachineTerm,
)> {
    // A pointer a load read is no offset from a parameter.
    if loaded_pointer_split(range.base()).is_some() {
        return None;
    }
    parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
        .find_map(|(parameter, argument)| {
            let base = argument.pointer_literal()?;
            range.base().offset_from_base(base)?;
            let base_index = diagnostic_pointer_element_index_from_base(
                range.base(),
                base,
                i64::from(range.element_width()),
            )?;
            Some((parameter, base_index))
        })
}

fn rescale_range_index(index: &OldMachineTerm, from: u32, to: u32) -> Option<OldMachineTerm> {
    if to == 0 {
        return None;
    }
    if from.is_multiple_of(to) {
        return Some(super::lowering::bitvector32_multiply(
            index.clone(),
            OldMachineTerm::constant(from / to),
        ));
    }
    let bytes = i64::from(index.as_const()? as i32) * i64::from(from);
    (bytes % i64::from(to) == 0).then(|| OldMachineTerm::constant((bytes / i64::from(to)) as u32))
}

fn parameter_relative_endpoints(
    base_index: &OldMachineTerm,
    range: &MemoryRange,
) -> (OldMachineTerm, OldMachineTerm) {
    // A wide range is shown by its own bounds: they are 64-bit terms, and
    // a 32-bit parameter offset is not added to them. Display only.
    if let Some((start, end)) = range.wide_bounds() {
        return (start.clone(), end.clone());
    }
    (
        bitvector32_add(base_index.clone(), range.start().clone()),
        bitvector32_add(base_index.clone(), range.end().clone()),
    )
}

/// A call refused because assembling a viewed composite from the caller's
/// owned pieces is a fold whose body fact is unproved: the instance, the
/// missing fact and the available facts, as a refused `fold` reports them.
/// `None` for every other runtime error.
pub(super) fn describe_unestablished_assembly_fact(
    error: &crate::kernel::RuntimeError,
    pure_facts: &[Proposition],
    resource_facts: &[ResourceFact],
    parameter_binding: ParameterBinding<'_>,
    execution_pure_facts: &(impl ExecutionFactSource + ?Sized),
) -> Option<String> {
    let crate::kernel::RuntimeError::UnestablishedAssemblyFact {
        assembled,
        fact,
        source,
    } = error
    else {
        return None;
    };
    let missing = match source.as_deref() {
        Some(source) => {
            let mut labels = crate::surface::proof_diagnostics::render::MemoryStateLabels::naming(
                parameter_binding,
            );
            let requirement = describe_assembly_body_fact_source(source, &mut labels);
            describe_missing_fact_context(
                &requirement,
                pure_facts,
                resource_facts,
                execution_pure_facts,
                &mut labels,
            )
        }
        None => describe_missing_pure_fact(
            fact,
            pure_facts,
            resource_facts,
            parameter_binding,
            execution_pure_facts,
        ),
    };
    Some(format!(
        "assembling `{}` from the caller's bytes requires an exact body fact: {}",
        render_resource_fact_diagnostic(assembled, parameter_binding),
        missing,
    ))
}

fn describe_assembly_body_fact_source(
    source: &crate::kernel::ResourceBodyFactSource,
    labels: &mut crate::surface::proof_diagnostics::render::MemoryStateLabels,
) -> String {
    let bindings = source
        .bindings
        .iter()
        .filter_map(|(name, value)| {
            let value =
                crate::surface::proof_diagnostics::render::source_stored_value(value, labels);
            (value != *name).then(|| format!("{name} = {value}"))
        })
        .collect::<Vec<_>>();
    if bindings.is_empty() {
        format!("`{}`", source.spelling)
    } else {
        format!("`{}` (with {})", source.spelling, bindings.join(", "))
    }
}

/// A note for a missing memory range that a held range over the same base
/// would cover if its bounds reached. The verdict compared the endpoints;
/// say which comparisons were not established, so `owns b[0..n]` against
/// `b[0..1]` reads as `1 <= n` (the held range may be empty) and against
/// `b[1..2]` as `2 <= n`, rather than as a resource the proof never held.
/// Both ranges are spelled against the parameter they index when one names
/// them, so a range whose base pointer already carries an offset is compared
/// with the held range at the same scale.
pub(super) fn describe_missing_range_end_note(
    error: &crate::kernel::RuntimeError,
    resource_facts: &[ResourceFact],
    state: Option<&ExecutionState>,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    let crate::kernel::RuntimeError::MissingResource { resource } = error else {
        return String::new();
    };
    let Some(required) = resource
        .memory_own_range()
        .or_else(|| resource.memory_view_range())
    else {
        return String::new();
    };
    // When earlier requirements of the same call were reserved before this
    // one found no owner, what was compared is the caller's context after
    // those reservations, not before them: two requirements naming one cell
    // are refused although the caller's whole range covers each of them.
    let reservation = crate::kernel::owned_reservation_miss_for(resource);
    let (resource_facts, reserved_prefix) = match &reservation {
        Some(miss) => (
            miss.remaining.as_slice(),
            format!(
                "after reserving {} for an earlier requirement of this call, ",
                describe_bounded_list(&miss.reserved, |fact| format!(
                    "`{}`",
                    render_resource_fact_diagnostic(fact, parameter_binding)
                ))
            ),
        ),
        None => (resource_facts, String::new()),
    };
    let required_parameter = parameter_relative_base(required, parameter_binding);
    let byte_coordinates = required_parameter.as_ref().is_some_and(|(parameter, _)| {
        parameter.pointee_struct_layout().is_some()
            || parameter.struct_layout().is_some()
            || diagnostic_parameter_element_width(parameter) != i64::from(required.element_width())
    });
    // The scalar array field of the parameter's struct the required range
    // lies in, when it lies in one.
    let array_field = byte_coordinates
        .then(|| struct_byte_bounds(required, parameter_binding))
        .flatten()
        .and_then(|(_, layout, start, end)| {
            let field = scalar_array_field_indices(&layout, &start, &end)?
                .0
                .to_string();
            Some((layout, field))
        });
    // Endpoints of the held range and of the required one, on one scale.
    let comparable = |held: &MemoryRange| {
        // This repair describes signed arithmetic; native bounds need their own rule.
        if held.kind() != crate::kernel::RangeIndexKind::Int32
            || required.kind() != crate::kernel::RangeIndexKind::Int32
        {
            return None;
        }
        let held_index = if held.base() == required.base() {
            match &required_parameter {
                Some(_) => parameter_relative_base(held, parameter_binding)?.1,
                None => {
                    return Some((
                        held.start().clone(),
                        held.end().clone(),
                        required.start().clone(),
                        required.end().clone(),
                    ));
                }
            }
        } else {
            let (required_parameter, _) = required_parameter.as_ref()?;
            let (held_parameter, index) = parameter_relative_base(held, parameter_binding)?;
            if !std::ptr::eq(held_parameter, *required_parameter) {
                return None;
            }
            index
        };
        let (_, required_index) = required_parameter.as_ref()?;
        let (held_start, held_end) = parameter_relative_endpoints(&held_index, held);
        let (required_start, required_end) = parameter_relative_endpoints(required_index, required);
        let unit = if byte_coordinates {
            1
        } else {
            required.element_width()
        };
        let bounds = (
            rescale_range_index(&held_start, held.element_width(), unit)?,
            rescale_range_index(&held_end, held.element_width(), unit)?,
            rescale_range_index(&required_start, required.element_width(), unit)?,
            rescale_range_index(&required_end, required.element_width(), unit)?,
        );
        // Inside one array field the bounds compare as indices of that field,
        // as the clauses are written.
        let Some((layout, field)) = &array_field else {
            return Some(bounds);
        };
        let (held_field, held_start, held_end) =
            scalar_array_field_indices(layout, &bounds.0, &bounds.1)?;
        let (_, required_start, required_end) =
            scalar_array_field_indices(layout, &bounds.2, &bounds.3)?;
        (held_field == *field).then_some((held_start, held_end, required_start, required_end))
    };
    let coordinate_note = required_parameter
        .as_ref()
        .filter(|_| byte_coordinates && array_field.is_none())
        .map_or(String::new(), |(parameter, _)| {
            format!(" (byte offsets from `{}`)", parameter.name())
        });
    // A read-only range is not an ownership supplier even when its byte
    // footprint covers the store. Explain that concrete mode mismatch without
    // searching for a new proof or treating it as successful authorization.
    let access_note = if resource.is_own()
        && let Some(view) = resource_facts.iter().find(|fact| {
            let Some(held) = fact.memory_view_range() else {
                return false;
            };
            if held == required {
                return true;
            }
            comparable(held).is_some_and(|(hs, he, rs, re)| {
                match (hs.as_const(), he.as_const(), rs.as_const(), re.as_const()) {
                    (Some(hs), Some(he), Some(rs), Some(re)) => {
                        (hs as i32) <= rs as i32 && (re as i32) <= he as i32
                    }
                    _ => false,
                }
            })
        }) {
        let mut note = format!(
            "\n  access check: {reserved_prefix}write ownership required; available `{}` covers the requested range but permits reading only",
            render_resource_fact_diagnostic(view, parameter_binding)
        );
        if reservation.is_none()
            && let Some(state) = state
            && let Some(occurrence) = state.resources().exact_diagnostic_view(view)
        {
            let resources = state.resources();
            if let Some((owner, fact)) = resources.owned_projection_support(occurrence)
                && resources
                    .borrow_dependency(owner)
                    .is_some_and(|binding| binding.hold.is_some())
            {
                note.push_str(&format!(
                    "\n  borrow: `{}` keeps this view live. Consume the borrowing resource before writing through the owner.",
                    render_resource_diagnostic(fact.resource(), parameter_binding)
                ));
            } else if resources.view_occurrence_is_principal(occurrence)
                && resources
                    .borrow_dependency(occurrence)
                    .is_some_and(|binding| binding.hold.is_some())
            {
                note.push_str("\n  borrow: use `release_view` to give up this view when it is no longer needed.");
            }
        }
        note
    } else {
        String::new()
    };
    let candidates = resource_facts
        .iter()
        .filter_map(|fact| {
            let held = if resource.is_own() {
                fact.memory_own_range()
            } else {
                fact.memory_own_range().or_else(|| fact.memory_view_range())
            }?;
            let (held_start, held_end, required_start, required_end) = comparable(held)?;
            let mut sides = Vec::new();
            if held_start != required_start {
                sides.push((held_start, required_start));
            }
            if held_end != required_end {
                sides.push((required_end, held_end));
            }
            (!sides.is_empty()).then_some((fact, sides))
        })
        .collect::<Vec<_>>();
    // A held range that shares the needed start differs only in its end, the
    // closest miss; prefer it over one that differs on both sides.
    let Some((held_fact, sides)) = candidates
        .iter()
        .min_by_key(|(_, sides)| sides.len())
        .cloned()
    else {
        let range_note = match &reservation {
            Some(miss) => format!(
                "\n  note: {reserved_prefix}no remaining owner covers `{}`; remaining: {}",
                describe_memory_range(required, parameter_binding),
                describe_bounded_list(&miss.remaining, |fact| format!(
                    "`{}`",
                    render_resource_fact_diagnostic(fact, parameter_binding)
                ))
            ),
            None => String::new(),
        };
        return access_note + &range_note;
    };
    let decided = |lower: &OldMachineTerm, upper: &OldMachineTerm| {
        Some(lower.as_const()? as i32 <= upper.as_const()? as i32)
    };
    if sides
        .iter()
        .any(|(lower, upper)| decided(lower, upper) == Some(false))
    {
        let (lower, upper) = sides
            .iter()
            .find(|(lower, upper)| decided(lower, upper) == Some(false))
            .expect("found a refuted side above");
        return format!(
            "{access_note}\n  note: {reserved_prefix}held `{}` does not cover `{}`: `{} <= {}` is false{coordinate_note}",
            render_resource_fact_diagnostic(held_fact, parameter_binding),
            describe_memory_range(required, parameter_binding),
            describe_bitvector_with_context(lower, parameter_binding),
            describe_bitvector_with_context(upper, parameter_binding),
        );
    }
    let conditions = sides
        .iter()
        .filter(|(lower, upper)| decided(lower, upper).is_none())
        .map(|(lower, upper)| {
            format!(
                "`{} <= {}`",
                describe_bitvector_with_context(lower, parameter_binding),
                describe_bitvector_with_context(upper, parameter_binding),
            )
        })
        .collect::<Vec<_>>();
    if conditions.is_empty() {
        return access_note;
    }
    format!(
        "{access_note}\n  note: {reserved_prefix}held `{}` covers `{}` only when {}{coordinate_note}",
        render_resource_fact_diagnostic(held_fact, parameter_binding),
        describe_memory_range(required, parameter_binding),
        conditions.join(" and "),
    )
}

/// The state and pointer a still-unresolved comparison side loads from, if
/// that side is exactly one load. A resolved side is a value and reads
/// nothing.
/// The explanation for two evaluated sides that are reads of one address of
/// different kinds: a byte and a word, or a signed and an unsigned byte. They
/// are two values at any program point, so no step of the history explains
/// them apart, and a sentence about what changed in between would send the
/// reader after a store that is not the cause.
///
/// The two addresses are compared through `assumptions`, the proof context's
/// equality graph, when the caller has one: `(char *)q + i * 4` and `q[i]` are
/// spelled differently and are one address where `i * 4` does not wrap.
pub(in crate::surface) fn describe_load_kind_mismatch(
    left: &StoredProgramValue,
    right: &StoredProgramValue,
    parameter_binding: ParameterBinding<'_>,
    assumptions: Option<&crate::kernel::PureFactContext>,
) -> Option<String> {
    let (left, left_kind) = unresolved_load(left)?;
    let (right, right_kind) = unresolved_load(right)?;
    let (left_load, left_kind) = (left.pointer, left_kind?);
    let (right_load, right_kind) = (right.pointer, right_kind?);
    let same_address = left_load == right_load
        || assumptions.is_some_and(|facts| facts.addresses_known_equal(&left_load, &right_load));
    if !same_address || left_kind == right_kind {
        return None;
    }
    // Two spellings of one address may name it with different precision:
    // the byte offset `(char *)q + i * 4` names no element of `q`, while
    // `q[i]` does. Name it by the first spelling that names a whole cell.
    let cells = [&left_load, &right_load]
        .map(|load| describe_source_cell(load, parameter_binding).map(|cell| cell.text()));
    let named = match cells
        .iter()
        .flatten()
        .find(|text| !text.contains('…'))
        .or(cells[0].as_ref())
    {
        Some(text) => format!("`{text}`"),
        None => "one address".to_string(),
    };
    use crate::kernel::LoadKind;
    if matches!(
        (left_kind, right_kind),
        (LoadKind::Int8, LoadKind::UInt8) | (LoadKind::UInt8, LoadKind::Int8)
    ) {
        // One byte, one name: the signed read is the unsigned read's
        // two's-complement value, so the two agree exactly below 0x80.
        return Some(format!(
            "the two sides read {named} as different kinds of value, the left as {} and the right \
             as {}. They read the same byte, and its signed value is its unsigned value only \
             when the byte is below 0x80, so the two differ for every byte of 0x80 or more.",
            describe_load_kind(left_kind),
            describe_load_kind(right_kind),
        ));
    }
    Some(format!(
        "the two sides read {named} as different kinds of value, the left as {} and the right \
         as {}. A read's width and signedness are part of the value it names, so these are two \
         values at any point of the program.",
        describe_load_kind(left_kind),
        describe_load_kind(right_kind),
    ))
}

/// A read's kind in the reader's words.
fn describe_load_kind(kind: crate::kernel::LoadKind) -> &'static str {
    use crate::kernel::LoadKind;
    match kind {
        LoadKind::Int8 => "a signed byte",
        LoadKind::UInt8 => "an unsigned byte",
        LoadKind::Int16 => "a signed two-byte integer",
        LoadKind::UInt16 => "an unsigned two-byte integer",
        LoadKind::Int32 | LoadKind::UInt32 => "a four-byte word",
        LoadKind::Bits64 => "an eight-byte word",
        LoadKind::Algebraic(parameter) if parameter.has_abstract_size() => {
            "a value of an abstract type"
        }
        LoadKind::Algebraic(_) => "a value of an algebraic type",
        LoadKind::Int128 => "a signed sixteen-byte integer",
        LoadKind::UInt128 => "an unsigned sixteen-byte integer",
        LoadKind::Float32 => "a `float32`",
        LoadKind::Float64 => "a `float64`",
        LoadKind::SliceCount => "a slice's length",
    }
}

/// Recover the written read across the narrow promotions used by diagnostics.
fn unresolved_load(
    value: &StoredProgramValue,
) -> Option<(
    crate::kernel::ScalarReadObservation,
    Option<crate::kernel::LoadKind>,
)> {
    use crate::kernel::{MachineCastSpelling, MachineIntegerType as T};
    let numeric = value.retained().numeric_value();
    let mut word = match numeric.value().written_machine() {
        Some((format, word)) if format.format().bits() <= 64 => word.written_input_view(),
        _ => written_program_bool(numeric.value())?,
    };
    let signed_byte = if numeric.program_type() == ProgramType::Int8
        && let Some((MachineCastSpelling::Generic, T::UInt8, T::Int8, child)) = word.cast()
    {
        word = child;
        true
    } else {
        false
    };
    if let Some((_, child)) = word.narrow_widening32_operand() {
        word = child;
    }
    let read = crate::kernel::scalar_read_observation(word)?;
    let kind = if signed_byte {
        (read.kind == crate::kernel::LoadKind::UInt8).then_some(crate::kernel::LoadKind::Int8)
    } else {
        Some(read.kind)
    };
    Some((read, kind))
}

fn same_read_version(
    left: &crate::kernel::ScalarReadObservation,
    right: &crate::kernel::ScalarReadObservation,
) -> bool {
    if left.point.read_version_id().is_some() && right.point.read_version_id().is_some() {
        left.point == right.point
    } else {
        left.origin
            .as_ref()
            .unwrap_or(&left.point)
            .seen_memory()
            .read_identity()
            == right
                .origin
                .as_ref()
                .unwrap_or(&right.point)
                .seen_memory()
                .read_identity()
    }
}

pub(super) fn same_cell_at_different_points(
    left: &StoredProgramValue,
    right: &StoredProgramValue,
) -> bool {
    if left.program_type().is_pointer() || right.program_type().is_pointer() {
        if left.program_type() != right.program_type() {
            return false;
        }
        let (Some(left), Some(right)) = (
            left.value().pointer_read_cell(),
            right.value().pointer_read_cell(),
        ) else {
            return false;
        };
        let (left_point, left_cell) = left.parts();
        let (right_point, right_cell) = right.parts();
        return left_cell == right_cell && left_point != right_point;
    }
    let (Some((left, left_kind)), Some((right, right_kind))) =
        (unresolved_load(left), unresolved_load(right))
    else {
        return false;
    };
    left_kind.is_some()
        && left_kind == right_kind
        && left.pointer == right.pointer
        && !same_read_version(&left, &right)
}

/// The model field a comparison side stands for, if that side is exactly one
/// model-field variable. A side that resolved to a value stands for nothing.
///
/// The registry the mint filled is the only route: the field value is stored
/// inside the instance fact, so the term carries no projection to read.
pub(super) fn unresolved_model_field(
    value: &StoredProgramValue,
    state: &ExecutionState,
) -> Option<crate::kernel::model_fields::ModelFieldOrigin> {
    let numeric = value.retained().numeric_value();
    let variable = if let Some((_, word)) = numeric.value().written_machine() {
        *word.written_input_view().variable()?
    } else if let Some(float) = numeric.value().float() {
        float.variable()?
    } else {
        *written_program_bool(numeric.value())?.variable()?
    };
    state.model_field_origin(variable).cloned()
}

/// The explanation for one comparison side that is a model field: it reads the
/// outcome state's model, and the question is whether that is still the model
/// the earlier state held.
///
/// The two points are whole saved states, because a model field's version is
/// the value stored in the instance rather than a point on the memory history.
pub(super) fn describe_model_field_mismatch(
    value: &StoredProgramValue,
    here: &ExecutionState,
    there: &ExecutionState,
    since: &str,
    parameter_binding: ParameterBinding<'_>,
    scope: &crate::surface::ProofScopeNames,
) -> Option<String> {
    // The value is the one `here` reads, so its path minted it.
    let origin = unresolved_model_field(value, here)?;
    let explanation = resource_tracker::explain_at_states(
        resource_tracker::TrackedResource::ModelField {
            identity: origin.identity,
            children: &[],
            field_index: origin.field_index,
        },
        resource_tracker::StatePoint::at(here),
        resource_tracker::StatePoint::at(there),
    );
    describe_resource_version_mismatch(
        &explanation,
        since,
        &[],
        &[here, there],
        parameter_binding,
        scope,
    )
}

/// Names the write that stopped a comparison side from being carried across
/// the body: the step the resource tracker's walk stopped at, in the source
/// spelling, with what would settle it.
///
/// A parameter's memory and a file-scope array are separated by a resource
/// the contract holds or by a stated `separate`, never by their names, so a
/// contract that reads a range it declares no resource for is told which
/// write it has to rule out and how.
pub(super) fn describe_unseparated_write(
    value: &StoredProgramValue,
    stated: &[&Proposition],
    parameter_binding: ParameterBinding<'_>,
    scope: &crate::surface::ProofScopeNames,
) -> Option<String> {
    let (read, _) = unresolved_load(value)?;
    let origin = read.origin.as_ref().unwrap_or(&read.point);
    let explanation = resource_tracker::explain_last_same(
        resource_tracker::TrackedResource::Cell {
            pointer: &read.pointer,
            bytes: crate::kernel::AccessExtent::from(read.bytes),
        },
        origin,
    );
    describe_resource_version_mismatch(
        &explanation,
        "earlier in this function",
        stated,
        &[],
        parameter_binding,
        scope,
    )
    .map(|mismatch| format!("; {mismatch}"))
}

/// Explain an unavailable field only when the initializer cannot read
/// it. An opened or retired instance may still supply a proof value.
pub(super) fn describe_unheld_model_field_initializer(
    initializer: &SyntaxTerm,
    state: &ExecutionState,
    entry_state: &ExecutionState,
    parameter_binding: ParameterBinding<'_>,
    scope: &crate::surface::ProofScopeNames,
) -> Option<String> {
    let access = unheld_model_field_access(initializer, state, false)?;
    if state
        .projected_resource_field(
            access.identity,
            &access.children,
            access.field_index,
            access.projected_name().as_deref(),
        )
        .is_some()
        || (access.children.is_empty()
            && state.retired_resource_instance(access.identity).is_some())
    {
        return None;
    }
    // The instance identity a fold writes is the reader's binder, so the
    // access spells it even where the scope does not yet name it.
    let identity = access.identity.instance()?;
    let mut scope = scope.clone();
    scope.insert(
        access.owner.clone(),
        (identity, access.resource_name.clone()),
    );
    let scope = &scope;
    let explanation = resource_tracker::explain_at_states(
        resource_tracker::TrackedResource::ModelField {
            identity,
            children: &access.children,
            field_index: access.field_index,
        },
        resource_tracker::StatePoint::at(state),
        resource_tracker::StatePoint::at(entry_state),
    );
    describe_resource_version_mismatch(
        &explanation,
        "function entry",
        &[],
        &[state, entry_state],
        parameter_binding,
        scope,
    )
}

/// The first model field in `expression` that `state` cannot resolve, skipping
/// the subtrees that resolve somewhere else: `old(..)` and `at(..)` read their
/// own state, so a field they name is not this state's to hold. A shape
/// this bounded walk does not enter contributes nothing, and then the caller
/// falls back to the kernel's own sentence rather than guessing.
fn unheld_model_field_access<'a>(
    expression: &'a SyntaxTerm,
    state: &ExecutionState,
    through_old: bool,
) -> Option<&'a ResourceFieldAccess> {
    let mut pending = vec![expression];
    while let Some(expression) = pending.pop() {
        match expression {
            // `shadowed(k, X).f` reads a value the proof's scope keeps.
            SyntaxTerm::ResourceField(access)
                if matches!(access.point_scope, crate::surface::PointScope::Shadowed(_)) => {}
            SyntaxTerm::ResourceField(access) => {
                if state
                    .resource_instance_at_path(access.identity, &access.children)
                    .and_then(|instance| instance.fields().get(access.field_index))
                    .is_none()
                {
                    return Some(access);
                }
            }
            // A loop invariant reads `old(..)` at the loop's entry, which is
            // the state it is checked against, so there it is not a state
            // of its own.
            SyntaxTerm::Old(inner) if through_old => pending.push(inner),
            SyntaxTerm::Old(_) | SyntaxTerm::At { .. } => {}
            SyntaxTerm::Negate(inner)
            | SyntaxTerm::BitwiseNot(inner)
            | SyntaxTerm::Field { base: inner, .. }
            | SyntaxTerm::ArrayIndex { base: inner, .. } => pending.push(inner),
            SyntaxTerm::Add(left, right)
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
            | SyntaxTerm::Index(left, right)
            | SyntaxTerm::SequenceConcat(left, right) => {
                pending.push(left);
                pending.push(right);
            }
            SyntaxTerm::AlgebraicConstructor { arguments, .. }
            | SyntaxTerm::Call { arguments, .. } => pending.extend(arguments),
            SyntaxTerm::SequenceLiteral(elements) => pending.extend(elements),
            // Every other shape either names no model field or reaches one
            // only through a form this bounded walk does not enter.
            _ => {}
        }
    }
    None
}

/// The refusal for a proposition that reads a field of a resource instance
/// `state` does not hold. Advice follows the checked consumption and field
/// type: an unfold pattern can bind only C fields, while an algebraic match
/// can retain constructor payloads before an instance is consumed.
///
/// `through_old` also reads fields under `old(..)`, for a loop invariant,
/// whose `old(..)` names the loop's entry state rather than the function's.
pub(in crate::surface) fn describe_consumed_instance_field_read(
    proposition: &SyntaxProposition,
    state: &ExecutionState,
    through_old: bool,
    scope: &crate::surface::ProofScopeNames,
) -> Option<String> {
    let mut pending = vec![proposition];
    let mut expressions = Vec::new();
    while let Some(proposition) = pending.pop() {
        match proposition {
            SyntaxProposition::Value(expression) => expressions.push(expression),
            SyntaxProposition::Comparison { left, right, .. } => {
                expressions.push(left);
                expressions.push(right);
            }
            SyntaxProposition::FloatClassification { expression, .. }
            | SyntaxProposition::Defined { expression }
            | SyntaxProposition::IsA {
                pointer: expression,
                ..
            } => expressions.push(expression),
            SyntaxProposition::Not(inner)
            | SyntaxProposition::ForAll { body: inner, .. }
            | SyntaxProposition::Exists { body: inner, .. } => pending.push(inner),
            SyntaxProposition::And(left, right)
            | SyntaxProposition::Or(left, right)
            | SyntaxProposition::Implies(left, right) => {
                pending.push(left);
                pending.push(right);
            }
            SyntaxProposition::RangeAll {
                start, end, body, ..
            }
            | SyntaxProposition::RangeAny {
                start, end, body, ..
            } => {
                expressions.push(start);
                expressions.push(end);
                pending.push(body);
            }
            SyntaxProposition::PredicateCall { arguments, .. } => expressions.extend(arguments),
            // A state proposition reads its own state.
            SyntaxProposition::At { .. }
            | SyntaxProposition::Separate { .. }
            | SyntaxProposition::ResourceViewable { .. }
            | SyntaxProposition::Contains { .. }
            | SyntaxProposition::Loadable { .. } => {}
        }
    }
    let access = expressions
        .into_iter()
        .find_map(|expression| unheld_model_field_access(expression, state, through_old))?;
    if !access.children.is_empty() {
        return None;
    }
    let owner = &access.owner;
    let field = &access.field;
    let cause = state
        .resources()
        .instance_consumption(access.identity.instance()?);
    let advice = match cause {
        Some(crate::kernel::InstanceConsumption::Opened { .. }) => match &access.click_type {
            Some(ClickType::Program(_)) => format!(
                "`unfold({owner})` consumed it; name the field's folded value where the instance is \
                 unfolded with `let {{ {field}: name }} = unfold({owner});` and write `name` instead"
            ),
            Some(ClickType::Algebraic(_)) => format!(
                "`unfold({owner})` consumed it; an unfold pattern cannot bind an algebraic field. \
                 Match `{owner}.{field}` before the unfold and retain its constructor payloads \
                 in proof bindings; there is no unfold-pattern binding for the whole model"
            ),
            _ => format!(
                "`unfold({owner})` consumed it; no unfold-pattern binding exists for this field's \
                 logical type"
            ),
        },
        Some(crate::kernel::InstanceConsumption::FoldChild { parent, slot }) => {
            let parent = scope.name_of(*parent);
            match parent {
                Some(parent) if matches!(access.click_type, Some(ClickType::Algebraic(_))) => {
                    format!(
                        "it was consumed as child `{slot}` when `{parent}` was folded. \
                     Where the held parent's model carries the child's model, match it before \
                     the loop and retain that payload in a proof binding; use that binding \
                     in the invariant. Otherwise retain the value before folding the parent"
                    )
                }
                Some(parent) => format!(
                    "it was consumed as child `{slot}` when `{parent}` was folded. \
                     Retain the field value before folding the parent; an unfold pattern at \
                     this point cannot bind a consumed child's field"
                ),
                None => format!(
                    "it was consumed as child `{slot}` of a folded parent. \
                     Retain the field value before that fold; no unfold-pattern binding can \
                     recover it at this point"
                ),
            }
        }
        None => "no checked fold or unfold of this instance is recorded here; \
                 no held field value is available to bind"
            .to_string(),
    };
    Some(format!(
        "`{owner}.{field}` reads a field of `{owner}`, which is not held here; {advice}"
    ))
}

/// Reads at different addresses in one state need an address or value
/// equality, not a framing condition. Materialization may expose this directly
/// by giving both reads their original memory identity.
pub(super) fn describe_read_address_mismatch(
    left: &StoredProgramValue,
    right: &StoredProgramValue,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    let (left, _) = unresolved_load(left)?;
    let (right, _) = unresolved_load(right)?;
    if left.pointer == right.pointer || !same_read_version(&left, &right) {
        return None;
    }
    let left = describe_source_cell(&left.pointer, parameter_binding)?;
    let right = describe_source_cell(&right.pointer, parameter_binding)?;
    Some(format!(
        "`{}` and `{}` read the same recorded memory using different address expressions. \
         Establish the index/address relation or the equality of those values.",
        left.text(),
        right.text(),
    ))
}

/// The memory one side of a failed comparison reads, named by the point its
/// read is recorded at: as a noun phrase (`memory`) and as the place a
/// value may have changed *since* (`since`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ReadMemoryName {
    pub(super) memory: String,
    pub(super) since: String,
}

/// Which memory `value`, a read still standing as a load, reads: the point
/// its read names, looked up in what the path retained. `entry` and
/// `outcome` are the points of the function-entry and outcome states;
/// `recorded` is the path's recorded-point index. `None` when the value is
/// not a load or its point has no retained name.
///
/// Called only while a failure is printed: one point lookup per side.
pub(super) fn describe_read_memory(
    value: &StoredProgramValue,
    entry: Option<crate::kernel::program_point::ProgramPointId>,
    outcome: Option<crate::kernel::program_point::ProgramPointId>,
    recorded: Option<&crate::surface::RecordedStates>,
) -> Option<ReadMemoryName> {
    let (read, _) = unresolved_load(value)?;
    describe_point_memory(&read.point, entry, outcome, recorded)
}

/// The memory a read at `point` reads, named as [`describe_read_memory`]
/// names it.
fn describe_point_memory(
    point: &crate::kernel::ProgramPoint,
    entry: Option<crate::kernel::program_point::ProgramPointId>,
    outcome: Option<crate::kernel::program_point::ProgramPointId>,
    recorded: Option<&crate::surface::RecordedStates>,
) -> Option<ReadMemoryName> {
    let named = |id: Option<crate::kernel::program_point::ProgramPointId>| {
        if id.is_some() && id == entry {
            Some(ReadMemoryName {
                memory: "the function-entry memory".into(),
                since: "function entry".into(),
            })
        } else if id.is_some() && id == outcome {
            Some(ReadMemoryName {
                memory: "the outcome memory".into(),
                since: "the outcome state".into(),
            })
        } else {
            None
        }
    };
    // A read names its version point.
    if let Some(name) = named(point.read_version_id()) {
        return Some(name);
    }
    let (selector, state) = recorded.and_then(|recorded| recorded.point_naming_read(point))?;
    if let Some(name) = named(state.observation_point_id()) {
        return Some(name);
    }
    let spelled = describe_program_point_selector(selector);
    let memory = match call_exit_function(selector) {
        Some(function) => {
            format!("the memory recorded at the exit of the call to `{function}` (`{spelled}`)")
        }
        None => format!("the memory recorded at `{spelled}`"),
    };
    Some(ReadMemoryName {
        memory,
        since: format!("`{spelled}`"),
    })
}

/// Two pointers at one address that differ only in provenance print alike,
/// so say where each side's provenance comes from. A pointer converted from
/// an integer keeps the provenance of the word it was read from; a preserve
/// of that word as an integer carries its value but not that provenance.
pub(super) fn describe_pointer_provenance_mismatch(
    left: &StoredProgramValue,
    right: &StoredProgramValue,
    entry: Option<crate::kernel::program_point::ProgramPointId>,
    outcome: Option<crate::kernel::program_point::ProgramPointId>,
    recorded: Option<&crate::surface::RecordedStates>,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    let (left, right) = (left.pointer()?, right.pointer()?);
    if left.address() != right.address() || left.provenance() == right.provenance() {
        return None;
    }
    let source = |pointer: &crate::kernel::Pointer| {
        let origin = pointer.provenance().as_loaded_value()?;
        let cell = describe_source_cell(&origin.defining_address, parameter_binding)?.text();
        let memory = describe_point_memory(&origin.point, entry, outcome, recorded)?;
        Some((cell, memory.memory))
    };
    let ((left_cell, left_memory), (right_cell, right_memory)) = (source(left)?, source(right)?);
    Some(format!(
        "the two sides are the same address with different provenance: the left side's \
         pointer takes its provenance from `{left_cell}` in {left_memory}, the right side's \
         from `{right_cell}` in {right_memory}. A pointer keeps the provenance of the word it \
         was converted from, and preserving that word as an integer does not carry it; \
         preserve the word as a complete pointer read, such as `load<uint64 *>(...)`, as well"
    ))
}

/// The function a recorded call-exit point (`statement(0).call(f, 0).exit`)
/// leaves, as the path spelling names it.
fn call_exit_function(selector: &ProgramPointSelector) -> Option<String> {
    let ProgramPointSelector::ProgramPoint(point) = selector;
    if point.kind != ProgramPointKind::Exit {
        return None;
    }
    let steps = match &point.region {
        CodeRegionRef::Path(steps) => steps.clone(),
        CodeRegionRef::Region(index) => SPELLING_LAYOUT.with(|slot| {
            slot.borrow()
                .as_ref()?
                .source_path_spelling(*index, point.kind)
        })?,
        _ => return None,
    };
    match steps.last()? {
        SourcePathStep::Call(function, _) => Some(function.clone()),
        _ => None,
    }
}

/// The explanation for two evaluated sides that read one address at two
/// program points.
pub(super) fn describe_two_sided_version_mismatch(
    left: &StoredProgramValue,
    right: &StoredProgramValue,
    left_point: &str,
    right_point: &str,
    parameter_binding: ParameterBinding<'_>,
    scope: &crate::surface::ProofScopeNames,
) -> Option<String> {
    let (left_read, _) = unresolved_load(left)?;
    let (right_read, _) = unresolved_load(right)?;
    if left_read.pointer != right_read.pointer {
        return None;
    }
    if let Some(mismatch) = describe_load_kind_mismatch(left, right, parameter_binding, None) {
        return Some(mismatch);
    }
    let left_origin = left_read.origin.as_ref().unwrap_or(&left_read.point);
    let right_origin = right_read.origin.as_ref().unwrap_or(&right_read.point);
    let explanation = resource_tracker::explain(
        resource_tracker::TrackedResource::Cell {
            pointer: &left_read.pointer,
            bytes: crate::kernel::AccessExtent::from(left_read.bytes),
        },
        left_origin,
        right_origin,
    );
    // The tracker shows the cell unchanged from one read to the other, so
    // the values differ only by how the two reads are named.
    if explanation.outcome == resource_tracker::Sameness::Same {
        return Some(
            "the cell is unchanged between the two reads, but they carry different read names"
                .into(),
        );
    }
    // Both labels name real program points, so the sentence is written
    // against the earlier of the two: that is the one the value may have
    // changed *since*.
    let since = if explanation.there_is_earlier() {
        right_point
    } else {
        left_point
    };
    describe_resource_version_mismatch(&explanation, since, &[], &[], parameter_binding, scope)
}

/// The explanation for a goal and an available fact that spell alike and
/// differ only in which version they read, or for one proposition that reads
/// one resource at two program points.
/// `premise_point` names, as the reader would, the place the matching fact was
/// stated; the text says the resource may have changed since then.
pub(super) fn describe_proposition_version_mismatch(
    goal: &Proposition,
    premises: &[&Proposition],
    premise_point: &str,
    parameter_binding: ParameterBinding<'_>,
    scope: &crate::surface::ProofScopeNames,
) -> Option<String> {
    describe_proposition_version_mismatch_explained(
        goal,
        premises,
        premise_point,
        parameter_binding,
        scope,
    )
    .map(|(message, _)| message)
}

/// [`describe_proposition_version_mismatch`] with the explanation it
/// describes, so a caller can add what its own path recorded about the
/// blocking step without walking the history again.
pub(super) fn describe_proposition_version_mismatch_explained(
    goal: &Proposition,
    premises: &[&Proposition],
    premise_point: &str,
    parameter_binding: ParameterBinding<'_>,
    scope: &crate::surface::ProofScopeNames,
) -> Option<(String, resource_tracker::Explanation)> {
    let (explanation, internal) =
        proposition_version_explanation(goal, premises, parameter_binding)?;
    let message = describe_resource_version_mismatch(
        &explanation,
        if internal {
            "the retained_state the other side reads"
        } else {
            premise_point
        },
        premises,
        &[],
        parameter_binding,
        scope,
    )?;
    Some((message, explanation))
}

/// The statement whose store dropped `cell`, and the index disequality the
/// implicit tail's store search spelled and could not prove before it.
/// `fact` is that search's own spelling; the cell is spelled as the history
/// explanation spells it, and is left unnamed where that has no spelling.
/// `known_here` says the refusal's facts already hold `fact`: it was learned
/// after the statement, by a later case split, so the repair is to have it
/// before the statement, not to state it again.
pub(in crate::surface) fn describe_store_separation_miss(
    statement: &str,
    cell: Option<&str>,
    fact: &str,
    known_here: bool,
) -> String {
    let overwritten = cell
        .map(|cell| format!("`{cell}`"))
        .unwrap_or_else(|| "the cell this goal reads".to_string());
    if known_here {
        return format!(
            "{statement} may have overwritten {overwritten}; `{fact}` holds here but was not \
             known before {statement}; split on it before {statement}, or prove the cell \
             unchanged across {statement} with `preserve`"
        );
    }
    format!(
        "{statement} may have overwritten {overwritten}; it is kept if you state \
         `have {fact} by {{ ... }};` before {statement}"
    )
}

/// `pointer`'s cell as the C locals of `state` spell it (`q[0]` through a
/// pointer local `q`), the way a memory-history explanation spells a cell
/// through the function's parameters.
pub(in crate::surface) fn describe_source_cell_at_state(
    pointer: &Address,
    state: &ExecutionState,
) -> Option<String> {
    let (parameters, arguments) = local_naming_tables(state);
    describe_source_cell(pointer, ParameterBinding::new(&parameters, &arguments))
        .map(|cell| cell.text())
}

/// Recover the bounded history comparison without discarding its exact addresses.
/// The terminal report can then use the same label map as its goal and facts.
pub(crate) fn proposition_version_explanation(
    goal: &Proposition,
    premises: &[&Proposition],
    parameter_binding: ParameterBinding<'_>,
) -> Option<(resource_tracker::Explanation, bool)> {
    // A goal that reads no resource has no version to differ about. Deciding
    // that first keeps this diagnostic, and the tracker's walk, off the
    // failure path of every proof that never touches memory.
    if !resource_tracker::reads_any_resource(goal) {
        return None;
    }
    if let Some((resource, here, there)) = resource_tracker::internal_version_mismatch(goal) {
        let explanation = resource_tracker::explain(resource.as_resource(), &here, &there);
        return Some((explanation, true));
    }
    // The structural question — do these two read the same resources at
    // different points — is asked first, so only a premise that answers it
    // is rendered and compared as text.
    let (resource, here, there) = premises
        .iter()
        .filter(|premise| **premise != goal)
        .find_map(|premise| {
            let mismatch = resource_tracker::version_mismatch(goal, premise)?;
            // Compare shapes without their construction legends. Each side
            // gets fresh local labels; differing state derivations belong
            // to the explanation, not this diagnostic shape comparison.
            let shape = |fact: &Proposition| {
                // The typed notation with fresh labels spells two reads of
                // one place alike whatever memory each reads, which is the
                // shape this compares.
                let _typed = crate::surface::proof_diagnostics::render::TypedNotationScope::enter();
                let mut labels =
                    crate::surface::proof_diagnostics::render::MemoryStateLabels::naming(
                        parameter_binding,
                    );
                crate::surface::proof_diagnostics::render::render_proposition_labeled(
                    fact,
                    &mut labels,
                )
            };
            (shape(premise) == shape(goal)).then_some(mismatch)
        })?;
    let explanation = resource_tracker::explain(resource.as_resource(), &here, &there);
    Some((explanation, false))
}

/// One user-grade explanation of "these two same-looking terms read different
/// versions of a resource", used by every refusal whose real cause is that,
/// so the wording is identical wherever it is met.
///
/// `since` names, in the reader's own terms, the earlier of the two points
/// the question was about: "function entry", "the start of this iteration", a
/// program point, or the place a fact was stated. The text picks the case that
/// applies, spells the resource and the blocking step with the caller's names,
/// and prints the concrete clause that would settle *that* case — an index
/// inequality for two indexes into one array, a filled-in `separate(..)` for
/// two objects nothing separates. A repair is printed only where it is known
/// to work; where none does, the text says what is missing instead. It prints
/// no memory contents: the structured report labels the blocking state and
/// both addresses separately. Later steps are recorded memory transitions.
pub(super) fn describe_resource_version_mismatch(
    explanation: &resource_tracker::Explanation,
    since: &str,
    stated: &[&Proposition],
    holding: &[&ExecutionState],
    parameter_binding: ParameterBinding<'_>,
    scope: &crate::surface::ProofScopeNames,
) -> Option<String> {
    let (at, stop) = explanation.outcome.blocking_step()?;
    if stop.reason == resource_tracker::StopReason::HistoryEnds {
        return Some(format!(
            "the recorded execution does not connect {since} to here."
        ));
    }
    let mut message = match &explanation.resource {
        resource_tracker::OwnedResource::Block(block) => {
            describe_block_fact_stop(block, &stop.change, parameter_binding)
        }
        resource_tracker::OwnedResource::Cell { pointer, .. }
            if !stop_may_write_cell(pointer, at) =>
        {
            return None;
        }
        resource_tracker::OwnedResource::Cell { pointer, bytes } => describe_cell_version_stop(
            pointer,
            AccessWidths {
                read: *bytes,
                store: recorded_store_byte_width(at),
            },
            stop,
            since,
            stated,
            parameter_binding,
        ),
        // No term names a memory footprint, so no goal or premise a refusal
        // compares reads one. There is nothing to say rather than something
        // vague to say.
        resource_tracker::OwnedResource::Ranges(_) | resource_tracker::OwnedResource::AnyMemory => {
            return None;
        }
        resource_tracker::OwnedResource::ModelField {
            identity,
            children,
            field_index,
        } => describe_model_field_version_stop(
            *identity,
            children,
            *field_index,
            holding,
            stop,
            since,
            scope,
        )?,
    };
    if explanation.crossed_after > 0 {
        message.push_str(" The subsequent recorded memory transitions preserve this resource.");
    }
    if !matches!(
        explanation.resource,
        resource_tracker::OwnedResource::ModelField { .. }
    ) {
        message.push_str("\n  supplemental history explanation: This diagnostic checks recorded memory history without using the proof context's equality and ownership facts.");
    }
    Some(message)
}

/// One model field, and the step that replaced the model it belongs to.
///
/// The field is spelled from the instance spelling and the schema of a state
/// that holds it, so this says `c.rank`; where either half of that name is
/// unknown there is nothing to say, because a half-spelled field would read like source the reader could search
/// for.
fn describe_model_field_version_stop(
    identity: InstanceId,
    children: &[String],
    field_index: usize,
    holding: &[&ExecutionState],
    stop: &resource_tracker::Stop,
    since: &str,
    scope: &crate::surface::ProofScopeNames,
) -> Option<String> {
    // A parent-qualified path is not what the registry names, so it has no
    // spelling of its own and this says nothing rather than the parent's.
    if !children.is_empty() {
        return None;
    }
    let owner = scope.name_of(identity)?;
    // The field's name is its schema's, read from a compared state that
    // holds the instance: one lookup per state.
    let field_name = holding.iter().find_map(|state| {
        let instance = state.resource_instance_at_path(identity, &[])?;
        Some(instance.schema().fields().get(field_index)?.0.clone())
    })?;
    let field = format!("{owner}.{field_name}");
    let promise = format!("`ensures {field} == old({field})`");
    Some(match &stop.change {
        // A value only this state has lost can still be named where it was
        // held. One neither point holds can be named nowhere, and then the
        // text says what is missing instead of a repair that would not work.
        resource_tracker::Change::NotHeld {
            missing_there: false,
            ..
        } => format!(
            "`{field}` names no model here: `{owner}` was consumed since {since}, so this state \
             holds no field to read. Name the value it had there, `old({field})`."
        ),
        resource_tracker::Change::NotHeld { .. } => format!(
            "`{field}` names no model here, and none at {since} either: nothing holds `{owner}` at \
             either point, so `old({field})` names nothing to fall back on."
        ),
        resource_tracker::Change::ModelReplaced { by } => {
            let cause = match by {
                Some(crate::kernel::model_fields::ModelMint::CallReturn { callee, .. }) => format!(
                    "the call to `{callee}` returned ownership of `{owner}` with a new model, and \
                     `{callee}` promises nothing about this field. If it keeps the field, state \
                     {promise} on `{callee}`."
                ),
                Some(crate::kernel::model_fields::ModelMint::Produced { callee, .. }) => format!(
                    "the call to `{callee}` produced `{owner}`, so its model is fresh here. Only \
                     an {promise} on `{callee}` relates it to an earlier one."
                ),
                Some(crate::kernel::model_fields::ModelMint::LoopHead) => format!(
                    "the loop owns `{owner}`, and a loop head is an arbitrary visit, so it gives \
                     `{owner}` a fresh model. If the body keeps the field, carry it through as \
                     `invariant {field} == old({field});`."
                ),
                Some(crate::kernel::model_fields::ModelMint::LoopRebind) => format!(
                    "the loop rebound `{owner}` to a different instance with its own model."
                ),
                Some(crate::kernel::model_fields::ModelMint::Join) => format!(
                    "a join's `ensuring` names `{owner}`, and its arms may leave it with \
                     different models, so the join gives `{owner}` a fresh one. State what the \
                     arms agree on as a `fact` in that `ensuring`."
                ),
                Some(crate::kernel::model_fields::ModelMint::Refinement) => format!(
                    "contract/implementation refinement gave `{owner}` an arbitrary model, so only \
                     what both sides state relates the two."
                ),
                // The entry model is the old version, never the replacement,
                // so it is not a cause; `replacing_change` skips it.
                Some(crate::kernel::model_fields::ModelMint::ContractEntry { .. }) | None => {
                    format!(
                        "the two states store different models for `{owner}`, and no step here says \
                     which replaced which. State {promise} wherever the model is replaced."
                    )
                }
            };
            format!("`{field}` may have changed since {since}: {cause}")
        }
        // A model field's answer is never a memory step: `same_at_states` is
        // the only route to one, and it produces the two arms above.
        _ => return None,
    })
}

/// A fact about a whole array. The block walk crosses only a step the kernel
/// proves leaves the object alone, and it reads no stated separation at all,
/// so this case has no `separate(..)` to offer and says so rather than
/// sending the reader to write one.
fn describe_block_fact_stop(
    block: &AddressBase,
    change: &resource_tracker::Change,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    let named = describe_memory_block(block, parameter_binding)
        .map(|name| format!("`{name}`"))
        .unwrap_or_else(|| "this array".to_string());
    format!(
        "a fact about {named} as a whole does not carry across {}. Only a step the kernel proves \
         leaves the whole object alone carries one, and a stated `separate(...)` is not read here.",
        describe_step(change, parameter_binding)
    )
}

/// The two access widths a separation question is really about, carried to
/// the renderer beside the two addresses.
///
/// Separation is a question about bytes, not addresses
/// (`docs/internals/resource-tracker.md`, "The byte question, which is not one
/// of them"), so a refusal that names only the addresses names half of what
/// was compared. `read` is the width the resource was asked about with, and
/// may be the widest scalar where the load recorded none — over-stating it can
/// only withhold a repair, never invent one. `store` is exact where it is
/// present: it is read off the recorded edge, which carries the value.
#[derive(Clone, Copy)]
struct AccessWidths {
    /// The read's bytes: a count, or `sizeof(T)` for a value of abstract type.
    read: crate::kernel::AccessExtent,
    store: Option<u32>,
}

/// How many bytes the blocking step wrote.
///
/// `Change::Store` keeps the address and drops the width, and the width is
/// the whole byte question, so it is read back off the recorded edge the walk
/// stopped below — the same edge the tracker classified. `None` for every
/// other step, and for a point that records no edge at all.
fn recorded_store_byte_width(at: Option<&resource_tracker::ProgramPoint>) -> Option<u32> {
    match at?.seen_memory().derivation()?.as_ref() {
        crate::kernel::MemoryDerivation::Store { value, .. } => {
            Some(value.program_type().byte_width())
        }
        _ => None,
    }
}

/// Whether the step that ended a cell's known stretch can have written it.
///
/// A read-only block (a `const` object) is never written by the program: a
/// store the history records into it is its initializer. A step that only
/// records initialized bytes, with no call output, writes nothing. Either
/// way "may have changed" would be false, so the refusal says nothing about
/// the cell's history. Both are read from the step's own retained memory:
/// one block lookup and the step's derivation.
fn stop_may_write_cell(pointer: &Address, at: Option<&resource_tracker::ProgramPoint>) -> bool {
    let Some(at) = at else {
        return true;
    };
    let memory = at.seen_memory();
    if memory.is_read_only_block(&pointer.base) {
        return false;
    }
    !matches!(
        memory.derivation().as_deref(),
        Some(
            crate::kernel::MemoryDerivation::ObjectInitializationRecorded {
                call_output: None,
                ..
            }
        )
    )
}

/// One cell, and the step that ended the stretch its version was known over.
fn describe_cell_version_stop(
    pointer: &Address,
    widths: AccessWidths,
    stop: &resource_tracker::Stop,
    since: &str,
    stated: &[&Proposition],
    parameter_binding: ParameterBinding<'_>,
) -> String {
    let cell = describe_source_cell_of_width(pointer, widths.read.bytes(), parameter_binding);
    // Without the C names — a pure theorem has none — the address has no
    // source spelling, so the sentence says "this read" rather than repeating
    // a verifier-owned one.
    let named = match &cell {
        Some(cell) => format!("`{}`", cell.text()),
        None => "this read".to_string(),
    };
    if let resource_tracker::Change::CellsSeeded { pointer: recorded } = &stop.change {
        let recorded = describe_source_cell(recorded, parameter_binding)
            .map(|cell| format!("`{}`", cell.text()))
            .unwrap_or_else(|| "another cell".to_string());
        return format!(
            "{named} is not yet related to {recorded}, whose range contents were recorded. \
             The recording alone does not identify a source write. Establish the index/address \
             relation or preservation needed to compare these reads."
        );
    }
    let certain = stop.reason == resource_tracker::StopReason::Affected;
    let changed = if certain {
        "changed"
    } else {
        "may have changed"
    };
    format!(
        "{named} {changed} since {since}: {}",
        describe_cell_cause(
            cell.as_ref(),
            widths,
            stop,
            certain,
            stated,
            parameter_binding
        )
    )
}

/// Why this cell's chain broke, and the clause that would mend it.
fn describe_cell_cause(
    cell: Option<&SourceCell>,
    widths: AccessWidths,
    stop: &resource_tracker::Stop,
    certain: bool,
    stated: &[&Proposition],
    parameter_binding: ParameterBinding<'_>,
) -> String {
    match &stop.change {
        resource_tracker::Change::Store { pointer } => {
            describe_store_cause(cell, pointer, widths, certain, stated, parameter_binding)
        }
        resource_tracker::Change::CellsSeeded { .. } => {
            "range contents were recorded; establish the index/address relation or preservation needed \
             to compare these reads."
                .to_string()
        }
        resource_tracker::Change::Call { ranges } => {
            describe_havoc_cause("the call in between", cell, ranges, stated, parameter_binding)
        }
        resource_tracker::Change::Loop {
            ranges: Some(ranges),
        } => describe_havoc_cause(
            "the loop in between",
            cell,
            ranges,
            stated,
            parameter_binding,
        ),
        resource_tracker::Change::Loop { ranges: None } => {
            "the loop in between may have written it. The loop declares no write set, so nothing \
             can be shown separate from it: carry the fact through it as an invariant instead."
                .to_string()
        }
        resource_tracker::Change::Free { allocation } => {
            match describe_memory_block(&allocation.base, parameter_binding) {
                Some(freed) => format!(
                    "the allocation at `{freed}` was released in between, and nothing shows it \
                     separate from this cell."
                ),
                None => {
                    "an allocation was released in between, and nothing shows it separate from \
                     this cell."
                        .to_string()
                }
            }
        }
        resource_tracker::Change::ContractRetirement { allocation } => {
            match describe_memory_block(&allocation.base, parameter_binding) {
                Some(retired) => format!(
                    "the contract in between may have released the allocation at `{retired}`."
                ),
                None => "the contract in between may have released this allocation.".to_string(),
            }
        }
        resource_tracker::Change::Allocation { .. } => {
            "an allocation in between made this storage live.".to_string()
        }
        resource_tracker::Change::AllocationPending => {
            "an allocation in between has no resolved address yet.".to_string()
        }
        resource_tracker::Change::ContractAllocationClaims => {
            "a contract's allocation claims moved in between.".to_string()
        }
        resource_tracker::Change::Declaration { .. } => {
            "a declaration in between added storage to the state.".to_string()
        }
        resource_tracker::Change::LifetimeEnd { .. } => {
            "a local's lifetime ended in between.".to_string()
        }
        resource_tracker::Change::ObjectInitializationRecorded => {
            "a step in between recorded initialized bytes.".to_string()
        }
        resource_tracker::Change::BranchJoin => "branch memory join".into(),
        resource_tracker::Change::CellObserved => {
            "a step in between cached a read observation.".to_string()
        }
        resource_tracker::Change::CellsForgotten => {
            "a step in between dropped the cell values it had cached.".to_string()
        }
        resource_tracker::Change::BeginningOfHistory => {
            "the recorded execution reaches no further back.".to_string()
        }
        // A cell's change is always a recorded memory step, so the two
        // saved-state changes are unreachable for this resource; saying that
        // plainly beats inventing a cause.
        resource_tracker::Change::ModelReplaced { .. } | resource_tracker::Change::NotHeld { .. } => {
            "no recorded step in between names this cell.".to_string()
        }
    }
}

/// A store, and the fact that would tell it apart from this cell: an index
/// inequality when both address one array, a filled-in `separate(..)` when
/// they address two objects. Both are printed with the reader's own terms,
/// and only when the terms are the reader's — an index the lowering owns is
/// spelled `a[…]`, and no inequality is proposed over a name nobody wrote.
///
/// An index inequality is offered only where the indexes really are the
/// undecided part. A store wider than the array's element reaches past the
/// element it names, so differing indexes do not separate it from the
/// neighbour it covers, and asking for `i != j` there sends the reader to
/// state a premise that will not close the goal. That case is answered by
/// [`describe_wide_store_byte_reach`] instead.
fn describe_store_cause(
    cell: Option<&SourceCell>,
    written: &Address,
    widths: AccessWidths,
    certain: bool,
    stated: &[&Proposition],
    parameter_binding: ParameterBinding<'_>,
) -> String {
    let store = describe_source_cell_of_width(written, widths.store, parameter_binding);
    if certain {
        return match &store {
            Some(store) => format!("the store to `{}` wrote it.", store.text()),
            None => "a store in between wrote it.".to_string(),
        };
    }
    let (Some(cell), Some(store)) = (cell, &store) else {
        // A read through a pointer the function received rather than an object
        // it names has no source spelling, so only one side can be printed.
        // Printing the store is still the whole content of the answer: it is
        // the step the reader has to separate their read from.
        return match &store {
            Some(store) => format!(
                "the memory-history check could not establish that the store to `{}` is separate \
                 from this read.",
                store.text()
            ),
            None => "the memory-history check could not establish that an intervening store is separate \
                     from this read."
                .to_string(),
        };
    };
    if matches!(cell.index, CellIndex::StructMember)
        || matches!(store.index, CellIndex::StructMember)
    {
        // A field is a cell place, not a pointer base with an unknown array
        // index. In particular, two members of one struct array must not be
        // described as unrelated pointer parameters that need separating.
        return format!(
            "the store to `{}` may have written `{}`. Establish that the two accesses touch separate bytes.",
            store.text(),
            cell.text(),
        );
    }
    if cell.object == store.object {
        return describe_same_object_store_cause(cell, store, widths, stated);
    }
    let repair = match (cell.element_range(), store.element_range()) {
        (Some(read), Some(written)) => format!(
            " {}",
            spelled_separation_repair(
                &read,
                Some(&cell.text()),
                &written,
                stated,
                parameter_binding
            )
        ),
        _ => format!(
            " If they are separate, require a `separate(memory({}[…]), memory({}[…]))` between \
             them.",
            cell.object, store.object
        ),
    };
    format!(
        "the store to `{}` may have written it, because `{}` may point into `{}`.{repair}",
        store.text(),
        cell.object,
        store.object
    )
}

/// A read and a store that address one object, where the only thing that can
/// tell them apart is where they sit inside it.
///
/// The byte question is asked before the address one: a store the reader
/// cannot separate by index at all must not be answered with an index
/// inequality. Where the store fits inside the element it names, the indexes
/// really are the undecided part and the inequality is the answer.
fn describe_same_object_store_cause(
    cell: &SourceCell,
    store: &SourceCell,
    widths: AccessWidths,
    stated: &[&Proposition],
) -> String {
    match (cell.named_index(), store.named_index()) {
        (Some(read), Some(written)) if read != written => {
            if let Some(byte_reach) =
                describe_wide_store_byte_reach(cell, store, read, written, widths)
            {
                return byte_reach;
            }
            if let (Some(read_term), Some(written_term)) = (&cell.index_term, &store.index_term)
                && states_terms_differ(stated, read_term, written_term)
            {
                return format!(
                    "the store to `{}` may have written it. `{read} != {written}` is already \
                     available, so stating it again will not help.",
                    store.text()
                );
            }
            format!(
                "the store to `{}` may have written it. If `{read}` and `{written}` differ, state \
                 `{read} != {written}`.",
                store.text()
            )
        }
        (Some(read), _) => format!(
            "the store to `{}` may have written it. The memory-history check did not establish that its index differs from \
             `{read}`.",
            store.text()
        ),
        _ => format!(
            "the store to `{}` may have written it, and the memory-history check did not establish that the indexes differ.",
            store.text()
        ),
    }
}

/// Whether a fact states that two index terms differ, as `i != j` lowers:
/// their equality is false. Operand order is not significant.
fn states_terms_differ(
    stated: &[&Proposition],
    left: &StoredMachineTerm,
    right: &StoredMachineTerm,
) -> bool {
    stated.iter().any(|fact| {
        let Proposition::ConditionIs(condition, false) = fact else {
            return false;
        };
        let Some((_, crate::kernel::CompareRelation::Equal, sides)) =
            condition.producer_view().comparison()
        else {
            return false;
        };
        let [a, b] = sides;
        let [left, right] = [left, right].map(StoredMachineTerm::operand_view);
        (a.same_predicate_operand(left) && b.same_predicate_operand(right))
            || (a.same_predicate_operand(right) && b.same_predicate_operand(left))
    })
}

/// Exact named cell for a diagnostic. Never offer a verifier-owned index as
/// a source expression.
pub(in crate::surface) fn diagnostic_source_cell(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    let cell = describe_source_cell(pointer, parameter_binding)?;
    (!cell.object.starts_with("__rust_") && !matches!(cell.index, CellIndex::Unnamed))
        .then(|| cell.text())
}

pub(in crate::surface) fn diagnostic_model_load_cell(
    pointer: &Address,
    kind: crate::kernel::LoadKind,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    if let Some((cell, value_type)) = cpp_model::describe_model_field_at(pointer, parameter_binding)
        && crate::kernel::LoadKind::of_type(value_type).is_some_and(|read| read.reads_word_of(kind))
    {
        return Some(cell);
    }
    None
}

/// A scalar read from a by-value parameter's input object. Its carrier is
/// byte-typed, so its field layout, rather than its pointee type, determines
/// which source place the read names.
pub(in crate::surface) fn diagnostic_aggregate_parameter_load_cell(
    pointer: &Address,
    kind: crate::kernel::LoadKind,
    parameter_binding: ParameterBinding<'_>,
) -> Option<(String, crate::kernel::ProgramType)> {
    for (parameter, argument) in parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
    {
        // A struct value's field is `s.f`; a field through a struct pointer
        // is `p->f`, its first field included: `*p` would read the struct.
        let (layout, select) = if parameter.is_struct_value() {
            (parameter.struct_layout(), ".")
        } else if parameter.is_reference() {
            continue;
        } else {
            (
                parameter
                    .pointee_struct_layout()
                    .or_else(|| parameter.struct_layout()),
                "->",
            )
        };
        let Some(layout) = layout else {
            continue;
        };
        let Some(base) = argument.pointer_literal() else {
            continue;
        };
        let Some(offset) = diagnostic_pointer_element_index_from_base(pointer, base.address(), 1)
            .and_then(|offset| offset.as_const())
        else {
            continue;
        };
        let mut fields = layout.typed_leaf_fields().filter(|(_, at, ty)| {
            *at == offset
                && crate::kernel::LoadKind::of_type(ty.to_kernel_type())
                    .is_some_and(|read| read.reads_word_of(kind))
        });
        if let (Some((field, _, ty)), None) = (fields.next(), fields.next()) {
            return Some((
                format!("{}{select}{field}", parameter.name()),
                ty.to_kernel_type(),
            ));
        }
    }
    None
}

pub(in crate::surface) fn diagnostic_source_load_cell(
    pointer: &Address,
    kind: crate::kernel::LoadKind,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    // A read of exactly one scalar field of a struct-typed global or local
    // is that field, `g.b`.
    if let OffsetView::Constant(offset) = pointer.offset.view()
        && let Ok(offset) = u32::try_from(offset)
        && let Some(field) =
            object_fields::object_field_surface(&pointer.base, offset, kind.byte_width())
    {
        return Some(field);
    }
    let cell = describe_source_cell(pointer, parameter_binding)?;
    (cell.element_bytes == Some(kind.byte_width()) && !matches!(cell.index, CellIndex::Unnamed))
        .then(|| cell.text())
}

/// A pointer-valued field at exactly this address. Keep the field's type
/// check here: the internal pointer-read registry uses a scalar carrier whose
/// load kind alone does not describe the source C type.
pub(in crate::surface) fn diagnostic_source_pointer_cell(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    base_point: Option<&str>,
) -> Option<String> {
    if let Some((cell, value_type)) = cpp_model::describe_model_field_at(pointer, parameter_binding)
        && value_type.is_pointer()
    {
        return Some(base_point.map_or(cell.clone(), |point| format!("at({point}, {cell})")));
    }
    // A pointer field of a struct-typed global or local, `first.p`.
    if let OffsetView::Constant(offset) = pointer.offset.view()
        && let Ok(offset) = u32::try_from(offset)
        && let Some(field) = object_fields::object_pointer_field_surface(&pointer.base, offset)
    {
        return Some(base_point.map_or(field.clone(), |point| format!("at({point}, {field})")));
    }
    for (parameter, argument) in parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
    {
        let Some(base) = argument.pointer_literal() else {
            continue;
        };
        let Some(layout) = parameter
            .pointee_struct_layout()
            .or_else(|| parameter.struct_layout())
        else {
            continue;
        };
        let mut fields = layout.fields().iter().filter(|(_, field)| {
            let expected = base.address().offset_by_layout(field.offset());
            expected.base == pointer.base
                && crate::kernel::offsets_have_same_canonical_form(
                    &expected.offset,
                    &pointer.offset,
                )
        });
        if let (Some((name, field)), None) = (fields.next(), fields.next())
            && field.interface_type().is_pointer()
        {
            let base = base_point.map_or_else(
                || parameter.name().to_string(),
                |point| format!("at({point}, {})", parameter.name()),
            );
            return Some(describe_field_place(&base, name));
        }
    }
    None
}

/// Whether the one struct field a named pointer parameter declares at exactly
/// this address has a non-pointer type. A pointer read there, such as
/// `load<uint64 *>(p)` of an `unsigned long` word, is not the field: the
/// field's own spelling reads the integer.
pub(in crate::surface) fn diagnostic_source_field_is_not_pointer(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
) -> bool {
    parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
        .any(|(parameter, argument)| {
            let (Some(base), Some(layout)) = (
                argument.pointer_literal(),
                parameter
                    .pointee_struct_layout()
                    .or_else(|| parameter.struct_layout()),
            ) else {
                return false;
            };
            let mut fields = layout.fields().iter().filter(|(_, field)| {
                let expected = base.address().offset_by_layout(field.offset());
                expected.base == pointer.base
                    && crate::kernel::offsets_have_same_canonical_form(
                        &expected.offset,
                        &pointer.offset,
                    )
            });
            matches!(
                (fields.next(), fields.next()),
                (Some((_, field)), None) if !field.interface_type().is_pointer()
            )
        })
}

/// The source spelling [`describe_source_cell`] gives an address, for the
/// surface tests.
#[cfg(test)]
pub(in crate::surface) fn source_cell_text_for_tests(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    describe_source_cell(pointer, parameter_binding).map(|cell| cell.text())
}

/// [`describe_same_object_store_cause`] driven from the surface tests with
/// the plain data the byte question is asked with: one object, the two
/// element spellings, and the three widths. The renderer's own types stay
/// private; this is the shape a test can state a case in.
#[cfg(test)]
pub(in crate::surface) fn store_cause_between_indexes_for_tests(
    object: &str,
    read_index: &str,
    written_index: &str,
    element_bytes: Option<u32>,
    read_bytes: u32,
    store_bytes: Option<u32>,
) -> String {
    store_cause_between_indexes_with_facts_for_tests(
        object,
        (read_index, None),
        (written_index, None),
        element_bytes,
        read_bytes,
        store_bytes,
        &[],
    )
}

/// [`store_cause_between_indexes_for_tests`] with each index's kernel term
/// and the facts the refusal may consult.
#[cfg(test)]
pub(in crate::surface) fn store_cause_between_indexes_with_facts_for_tests(
    object: &str,
    read_index: (&str, Option<OldMachineTerm>),
    written_index: (&str, Option<OldMachineTerm>),
    element_bytes: Option<u32>,
    read_bytes: u32,
    store_bytes: Option<u32>,
    stated: &[&Proposition],
) -> String {
    let spelled = |(index, index_term): (&str, Option<OldMachineTerm>)| SourceCell {
        object: object.to_string(),
        index: CellIndex::Named(index.to_string()),
        element_bytes,
        index_term: index_term.map(StoredMachineTerm::from),
    };
    describe_same_object_store_cause(
        &spelled(read_index),
        &spelled(written_index),
        AccessWidths {
            read: read_bytes.into(),
            store: store_bytes,
        },
        stated,
    )
}

/// The refusal for a store whose *bytes* reach this cell, as opposed to one
/// whose *address* is merely undecided. `None` where the store fits inside
/// the element it names, which is the case the index inequality answers.
///
/// A store wider than the array's element covers the element it names and the
/// ones above it, so `i != j` leaves `i == j + 1` open and states a premise
/// that does not close the goal. What does separate them is the rule
/// `one_element_gap_separates_bytes` runs
/// (`src/kernel/reasoning/memory_resolution.rs`): an address ladder
/// establishes a gap of one element, a bare disequality leaves the direction
/// open so both accesses must fit in it, and a strict order fixes the
/// direction so only the *lower* access must — the upper one extends away
/// from the gap. So the repair is the strict order that puts the read below
/// the store, and it is printed only where the read fits in one element,
/// because that is the only case the rule clears. Where the read is wider
/// than an element too — including where its width is the widest-scalar
/// fallback rather than a recorded one — no order is offered and the text
/// says what an order would have to establish.
fn describe_wide_store_byte_reach(
    cell: &SourceCell,
    store: &SourceCell,
    read_index: &str,
    written_index: &str,
    widths: AccessWidths,
) -> Option<String> {
    let element = cell.element_bytes.filter(|bytes| *bytes > 0)?;
    // One object is one element width; comparing the two spellings is cheap
    // insurance against a pair that reached here through different bases.
    if store.element_bytes != cell.element_bytes {
        return None;
    }
    let store_bytes = widths.store?;
    if store_bytes <= element {
        return None;
    }
    let spanned = store_bytes.div_ceil(element);
    let cause = format!(
        "the store to `{}` writes {store_bytes} bytes where `{}` has {element}-byte elements, so \
         it covers the {spanned} elements from `{}` up and `{read_index} != {written_index}` \
         rules out only the first of them.",
        store.text(),
        store.object,
        store.text()
    );
    Some(if widths.read.bytes().is_some_and(|read| read <= element) {
        format!(
            "{cause} State `{read_index} < {written_index}`, which puts `{}` below every byte the \
             store writes.",
            cell.text()
        )
    } else {
        format!(
            "{cause} Only a stated order between the indexes can separate them, and it has to put \
             an access of at most {element} bytes below the other."
        )
    })
}

/// A call or a loop, which declares the ranges it may write. The repair is a
/// separation from that write set, and it is spelled out when the step
/// declares exactly one range and the cell has a source spelling.
fn describe_havoc_cause(
    step: &str,
    cell: Option<&SourceCell>,
    ranges: &[MemoryRange],
    stated: &[&Proposition],
    parameter_binding: ParameterBinding<'_>,
) -> String {
    let spelled = ranges
        .iter()
        .map(|range| describe_source_range(range, parameter_binding))
        .collect::<Option<Vec<_>>>()
        .filter(|spelled| !spelled.is_empty());
    let Some(spelled) = spelled else {
        return format!(
            "{step} may have written it, and the ranges it may write are not shown separate from \
             it."
        );
    };
    let cell_range = cell.and_then(SourceCell::element_range);
    if let ([written], Some(read)) = (spelled.as_slice(), cell_range.as_ref()) {
        return format!(
            "{step} may write `{written}`, which is not shown separate from it. {}",
            spelled_separation_repair(
                read,
                cell.map(SourceCell::text).as_deref(),
                written,
                stated,
                parameter_binding
            )
        );
    }
    format!(
        "{step} may write {}, and none of them is shown separate from it.",
        bounded_range_list(&spelled)
    )
}

/// The repair for two objects nothing separates, when both ranges have a
/// source spelling: the `separate(..)` to state, and the `views` clause that
/// says the same thing without one.
///
/// A contract's transferred clauses and its borrowed `views` clauses denote
/// disjoint memory at entry
/// (`kernel::contract_entry_partition_facts`,
/// `docs/internals/resource-tracker.md`, "The entry partition"), so a
/// function that already transfers the written range separates it from every
/// range it lends by declaring the read as a `views` clause. Both halves are
/// printed only where they verify the situation they are printed for, which
/// is why the second one names its condition rather than asserting it: this
/// renderer sees two addresses, not the contract's clause list, and the
/// entry partition does not reach a range transferred only inside a folded
/// composite. Every range that reaches here is spelled through a parameter
/// or a file-scope declaration — `SourceCell::element_range` yields nothing
/// for a local — so both clauses are ones the reader can write.
///
/// Where a stated fact already separates the two ranges, requiring it again
/// is no repair: this history walk does not read stated facts, so the read
/// is carried across the step with `preserve` instead.
fn spelled_separation_repair(
    read: &str,
    read_cell: Option<&str>,
    written: &str,
    stated: &[&Proposition],
    parameter_binding: ParameterBinding<'_>,
) -> String {
    if separation_is_stated(read, read_cell, written, stated, parameter_binding) {
        return format!(
            "`separate(memory({read}), memory({written}))` is already stated, and this check \
             does not read stated facts; prove the read unchanged across the step with \
             `preserve(memory({read}), ...)`."
        );
    }
    format!(
        "If they are separate, require `separate(memory({read}), memory({written}))`; where the \
         contract already transfers `{written}` with `owns` or `consumes`, declaring \
         `views {read}` says the same."
    )
}

/// Whether a stated `separate` relates the two ranges, compared as their
/// source spellings, in either order. A one-element range is spelled as its
/// cell (`out[0]` for `out[0..1]`), so the read matches either spelling.
/// Only stated memory separations are read; nothing is derived.
fn separation_is_stated(
    read: &str,
    read_cell: Option<&str>,
    written: &str,
    stated: &[&Proposition],
    parameter_binding: ParameterBinding<'_>,
) -> bool {
    let spelled = |resource: &Resource| match resource {
        Resource::Memory(range) => describe_source_range(range, parameter_binding),
        _ => None,
    };
    stated.iter().any(|proposition| {
        crate::instrumentation::record_deterministic_work(1);
        let Proposition::ResourceSeparate { left, right } = proposition else {
            return false;
        };
        let (Some(left), Some(right)) = (spelled(left), spelled(right)) else {
            return false;
        };
        let is_read = |side: &str| side == read || Some(side) == read_cell;
        (is_read(&left) && right == written) || (left == written && is_read(&right))
    })
}

/// At most three written ranges, so a wide write set stays one short clause.
fn bounded_range_list(ranges: &[String]) -> String {
    const SHOWN: usize = 3;
    let listed = ranges
        .iter()
        .take(SHOWN)
        .map(|range| format!("`{range}`"))
        .collect::<Vec<_>>()
        .join(", ");
    match ranges.len().checked_sub(SHOWN) {
        Some(rest) if rest > 0 => format!("{listed} and {rest} more"),
        _ => listed,
    }
}

/// The recorded step the walk stopped at, as a noun phrase a sentence can be
/// built around. No recorded step carries a source span today, so it is
/// described rather than quoted; `docs/internals/resource-tracker.md` says
/// what a line number would take.
fn describe_step(
    change: &resource_tracker::Change,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    match change {
        resource_tracker::Change::Store { pointer } => {
            match describe_source_cell(pointer, parameter_binding) {
                Some(store) => format!("the store to `{}`", store.text()),
                None => "a store".to_string(),
            }
        }
        resource_tracker::Change::CellsSeeded { .. } => {
            "the recording of range contents".to_string()
        }
        resource_tracker::Change::Call { .. } => "the call".to_string(),
        resource_tracker::Change::Loop { .. } => "the loop".to_string(),
        resource_tracker::Change::Free { allocation } => {
            match describe_memory_block(&allocation.base, parameter_binding) {
                Some(freed) => format!("the release of `{freed}`"),
                None => "a released allocation".to_string(),
            }
        }
        resource_tracker::Change::ContractRetirement { allocation } => {
            match describe_memory_block(&allocation.base, parameter_binding) {
                Some(retired) => format!("the contract possibly releasing `{retired}`"),
                None => "a contract possibly releasing an allocation".to_string(),
            }
        }
        resource_tracker::Change::Allocation { .. } => "an allocation".to_string(),
        resource_tracker::Change::AllocationPending => {
            "an allocation with no resolved address".to_string()
        }
        resource_tracker::Change::ContractAllocationClaims => {
            "a contract's allocation claims moving".to_string()
        }
        resource_tracker::Change::Declaration { .. } => "a declaration".to_string(),
        resource_tracker::Change::LifetimeEnd { .. } => "a local's lifetime ending".to_string(),
        resource_tracker::Change::ObjectInitializationRecorded => {
            "a step recording initialized bytes".to_string()
        }
        resource_tracker::Change::BranchJoin => "branch memory join".into(),
        resource_tracker::Change::CellObserved => "a cached read observation".to_string(),
        resource_tracker::Change::CellsForgotten => {
            "a step that dropped its cached cell values".to_string()
        }
        resource_tracker::Change::BeginningOfHistory => {
            "the start of the recorded execution".to_string()
        }
        resource_tracker::Change::ModelReplaced { .. } => "a replaced model".to_string(),
        resource_tracker::Change::NotHeld { .. } => {
            "a resource this state does not hold".to_string()
        }
    }
}

/// Where an address sits inside the object that holds it.
enum CellIndex {
    /// The element index, spelled with the caller's own names.
    Named(String),
    /// The address is the object itself: a struct field, a declaration.
    Whole,
    /// A selected field of a struct or struct array.
    StructMember,
    /// The address is inside the object, at an index only the lowering has a
    /// name for. The reader is shown `a[…]` rather than a kernel variable.
    Unnamed,
}

/// An address as the source writes it, split into the object it names and the
/// element index inside it, so a repair can name either part: `a` and `m` for
/// `a[m]`, `g` and `0` for `g[0]`.
struct SourceCell {
    object: String,
    index: CellIndex,
    /// The width of one element of the object the index counts in, where the
    /// spelling came from a declared pointer or array type. `None` where the
    /// address was spelled through a block name rather than a typed base, and
    /// then no byte question is asked of it: a width nobody declared is not
    /// one a refusal may reason from.
    element_bytes: Option<u32>,
    /// The kernel term the index was spelled from, where it came from a
    /// typed base, so a refusal can ask whether the facts already relate it.
    index_term: Option<StoredMachineTerm>,
}

impl SourceCell {
    fn text(&self) -> String {
        match &self.index {
            CellIndex::Named(index) => format!("{}[{index}]", self.object),
            CellIndex::Whole | CellIndex::StructMember => self.object.clone(),
            CellIndex::Unnamed => format!("{}[…]", self.object),
        }
    }

    fn named_index(&self) -> Option<&str> {
        match &self.index {
            CellIndex::Named(index) => Some(index),
            CellIndex::Whole | CellIndex::StructMember | CellIndex::Unnamed => None,
        }
    }

    /// The one-element range holding exactly this cell, as `memory(..)` takes
    /// it: `a[0]` is `a[0..1]` and `a[m]` is `a[m..m + 1]`. Only a literal or
    /// a plain name is pasted in; a compound index would need a parenthesised
    /// form this has not been shown to get right, and a repair that has not
    /// been shown to work is not offered.
    fn element_range(&self) -> Option<String> {
        let CellIndex::Named(index) = &self.index else {
            return None;
        };
        if let Ok(start) = index.parse::<i64>() {
            // A negative element index is not a range `separate` would take,
            // and a clause that would not parse is not a repair.
            return start
                .checked_add(1)
                .filter(|_| start >= 0)
                .map(|end| format!("{}[{start}..{end}]", self.object));
        }
        let plain = !index.is_empty()
            && index.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
            && !index.starts_with(|c: char| c.is_ascii_digit());
        plain.then(|| format!("{}[{index}..{index} + 1]", self.object))
    }
}

/// An address as the source writes it — `a[m]`, `g[0]`, `p->next` — or
/// nothing when the C names this diagnostic was given recover none. Unlike
/// [`describe_pointer`], the index is spelled with the caller's own names,
/// and a name that could only be a verifier-owned one is refused instead of
/// shown.
fn describe_source_cell(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
) -> Option<SourceCell> {
    describe_source_cell_of_width(pointer, None, parameter_binding)
}

/// [`describe_source_cell`] for an access of `width` bytes, when the width is
/// known: a constant offset into a struct-typed global is then the field
/// that occupies exactly those bytes, where exactly one does.
fn describe_source_cell_of_width(
    pointer: &Address,
    width: Option<u32>,
    parameter_binding: ParameterBinding<'_>,
) -> Option<SourceCell> {
    // Two parameters can point into one block, and then every one of them
    // can express the address -- `b[j]` is also `a[(b - a) + j]`. The
    // shortest spelling is the one written through the parameter the address
    // actually belongs to, and picking it is deterministic.
    //
    // When no candidate's index has a source spelling, every candidate reads
    // `name[…]` and the text no longer shows which base the address belongs
    // to. The raw index still does: through its own base the index is the
    // bare element offset, through another it also carries the difference of
    // the two bases. So among unnamed candidates the index with fewer
    // variables wins, and only then the shorter text.
    let mut best: Option<(SourceCell, usize)> = None;
    for (parameter, argument) in parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
    {
        let Some(base) = argument.pointer_literal() else {
            continue;
        };
        if let Some(field) =
            describe_parameter_struct_field_pointer(pointer, parameter, base.address())
        {
            match pointer.as_loaded_value() {
                // The field's own storage-relative encoding is the field.
                None => {
                    return Some(SourceCell {
                        object: field,
                        index: CellIndex::Whole,
                        element_bytes: None,
                        index_term: None,
                    });
                }
                // A pointer loaded from the field is spelled as the field,
                // but the cell it points at is one dereference further: the
                // first element, `input->data[0]`, of a scalar pointee. A
                // struct pointee's first field is named through the load
                // (`diagnostic_loaded_pointer_field_cell`), never as the
                // field the pointer was loaded from.
                Some(read) => {
                    if pointee_struct_at(&read.defining_address, parameter_binding).is_none() {
                        return Some(SourceCell {
                            object: field,
                            index: CellIndex::Named("0".to_string()),
                            element_bytes: None,
                            index_term: None,
                        });
                    }
                }
            }
        }
        if let Some(member) =
            describe_parameter_struct_member(pointer, parameter, base.address(), parameter_binding)
        {
            return Some(SourceCell {
                object: member,
                index: CellIndex::StructMember,
                element_bytes: None,
                index_term: None,
            });
        }
        let element_width = diagnostic_parameter_element_width(parameter);
        let Some((spelled, weight)) =
            with_diagnostic_pointer_index(pointer, base, element_width, |index| {
                let mut variables = std::collections::BTreeSet::new();
                crate::kernel::collect_bitvector_variables(index, &mut variables);
                let spelling = if index_variables_have_source_names(&variables, parameter_binding) {
                    CellIndex::Named(describe_scaled_index(
                        index,
                        scaled_index_signedness(pointer, base.address()),
                        parameter_binding,
                    ))
                } else {
                    CellIndex::Unnamed
                };
                let term = match index {
                    MachineOperandView::Shared(root) => {
                        StoredMachineTerm::from_root(root.clone()).expect("machine address index")
                    }
                    MachineOperandView::Old(word) => word.clone().into(),
                };
                (
                    SourceCell {
                        object: parameter.name().to_string(),
                        index: spelling,
                        element_bytes: u32::try_from(element_width).ok(),
                        index_term: Some(term),
                    },
                    variables.len(),
                )
            })
        else {
            continue;
        };
        if best.as_ref().is_none_or(|(best, best_weight)| {
            prefer_source_cell(&spelled, weight, best, *best_weight)
        }) {
            best = Some((spelled, weight));
        }
    }
    if let Some((best, _)) = best {
        return Some(best);
    }
    let declared = describe_memory_block(&pointer.base, parameter_binding)?;
    if let (Some(width), OffsetView::Constant(offset)) = (width, pointer.offset.view())
        && let Ok(offset) = u32::try_from(offset)
        && let Some(field) = object_fields::object_field_surface(&pointer.base, offset, width)
    {
        return Some(SourceCell {
            object: field,
            index: CellIndex::StructMember,
            element_bytes: None,
            index_term: None,
        });
    }
    match pointer.offset.view() {
        // A local's block holds one declared object, and the name the reader
        // wrote for it *is* the address: `q`, not `q[0]`, which would read as a
        // store through `q` rather than to it. A local array's element zero
        // loses its index this way, which costs an index-inequality repair the
        // reader could not have used anyway -- the array is one object, so the
        // two spellings name the same storage either way.
        OffsetView::Constant(0) if pointer.base.is_local_block() => Some(SourceCell {
            object: declared,
            index: CellIndex::Whole,
            element_bytes: None,
            index_term: None,
        }),
        OffsetView::Constant(0) => Some(SourceCell {
            object: declared,
            index: CellIndex::Named("0".to_string()),
            element_bytes: None,
            index_term: None,
        }),
        OffsetView::Constant(_) => Some(SourceCell {
            object: format!("{declared}+{}", describe_pointer_offset(&pointer.offset)),
            index: CellIndex::Whole,
            element_bytes: None,
            index_term: None,
        }),
        // Any other offset is a term the lowering owns; the object is still
        // the reader's, so it is named and the index is not.
        _ => Some(SourceCell {
            object: declared,
            index: CellIndex::Unnamed,
            element_bytes: None,
            index_term: None,
        }),
    }
}

/// A spelling the reader can act on beats one they cannot. Among two unnamed
/// ones the raw index with fewer variables (`index_variables`) wins, since the
/// text is `name[…]` either way; then the shortest text. Deterministic either
/// way.
fn prefer_source_cell(
    candidate: &SourceCell,
    candidate_index_variables: usize,
    best: &SourceCell,
    best_index_variables: usize,
) -> bool {
    match (
        candidate.named_index().is_some(),
        best.named_index().is_some(),
    ) {
        (true, false) => true,
        (false, true) => false,
        (false, false) if candidate_index_variables != best_index_variables => {
            candidate_index_variables < best_index_variables
        }
        _ => candidate.text().len() < best.text().len(),
    }
}

/// A memory range as the source writes it, or nothing when its base or its
/// bounds have no spelling in the caller's own names.
fn describe_source_range(
    range: &MemoryRange,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    let (lower, upper) = range.retained_bounds();
    let spelled =
        |word: MachineOperandView<'_>| bitvector_is_source_spelled(word, parameter_binding);
    if let Some((_, base_index)) = parameter_relative_base(range, parameter_binding) {
        let both_named = if range.kind() == crate::kernel::RangeIndexKind::UInt64 {
            spelled(lower.operand_view()) && spelled(upper.operand_view())
        } else {
            let (start, end) = parameter_relative_endpoints(&base_index, range);
            spelled(MachineOperandView::Old(&start)) && spelled(MachineOperandView::Old(&end))
        };
        if both_named {
            return Some(describe_memory_range(range, parameter_binding));
        }
    }
    if !matches!(range.base().offset.view(), OffsetView::Constant(0)) {
        return None;
    }
    let declared = describe_memory_block(&range.base().base, parameter_binding)?;
    let (start, end) = (lower.operand_view(), upper.operand_view());
    (spelled(start) && spelled(end)).then(|| {
        format!(
            "{declared}[{}..{}]",
            describe_machine_operand(start, parameter_binding),
            describe_machine_operand(end, parameter_binding)
        )
    })
}

/// True when every variable in this term has one of the caller's own names. A
/// kernel variable — a loop counter, a lowering temporary — has none, and a
/// term that mentions one is not shown to the reader at all: a repair written
/// over a name nobody wrote is not a repair.
fn bitvector_is_source_spelled<'a>(
    term: impl Into<MachineOperandView<'a>>,
    parameter_binding: ParameterBinding<'_>,
) -> bool {
    let mut variables = std::collections::BTreeSet::new();
    crate::kernel::collect_bitvector_variables(term, &mut variables);
    index_variables_have_source_names(&variables, parameter_binding)
}

fn index_variables_have_source_names(
    variables: &std::collections::BTreeSet<Variable>,
    parameter_binding: ParameterBinding<'_>,
) -> bool {
    variables.iter().all(|variable| {
        describe_matching_parameter(parameter_binding, |word| word.variable() == Some(variable))
            .is_some()
    })
}

/// The whole object a block names, spelled as the source declares it: a
/// parameter whose argument points into it, or a file-scope declaration.
pub(super) fn describe_memory_block(
    block: &AddressBase,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    for (parameter, argument) in parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
    {
        if let Some(base) = argument.pointer_literal()
            && &base.address().base == block
        {
            return Some(parameter.name().to_string());
        }
    }
    match block {
        AddressBase::StaticObject { binding } => Some(binding.spelling().to_owned()),
        AddressBase::AutomaticLocal { binding, .. } => binding.spelling().map(str::to_owned),
        // A block's spelling carries where the storage lives, which is the
        // verifier's business; the reader wrote only the name. `local:` covers
        // the re-declaration and call-frame forms too (`local:lifetime:2:q`,
        // `local:frame:3:parameter`), whose last segment is that name.
        AddressBase::Concrete(name) => Some(
            name.strip_prefix("global:")
                .or_else(|| {
                    name.rsplit(':').next().filter(|_| {
                        AddressBase::is_static_name(name) || AddressBase::is_local_name(name)
                    })
                })
                .unwrap_or(name)
                .to_string(),
        ),
        // Every other block is a verifier-owned lowering artifact; naming it
        // would tell the reader nothing they wrote.
        _ => None,
    }
}

/// Spell mutex storage as an address, including a field at offset zero, rather
/// than rendering the containing object or an array-element value.
pub(in crate::surface) fn describe_mutex_pointer(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    for (parameter, argument) in parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
    {
        let Some(base) = argument.pointer_literal() else {
            continue;
        };
        let Some(layout) = parameter
            .pointee_struct_layout()
            .or_else(|| parameter.struct_layout())
        else {
            continue;
        };
        let Some(offset) = diagnostic_pointer_element_index_from_base(pointer, base, 1)
            .and_then(|offset| offset.as_const())
        else {
            continue;
        };
        if let Some((name, _)) = layout
            .fields()
            .iter()
            .find(|(_, field)| field.offset().bytes() == Some(offset))
        {
            let selector = if parameter.is_struct_value() {
                "."
            } else {
                "->"
            };
            return format!("&{}{selector}{name}", parameter.name());
        }
    }
    describe_pointer(pointer, parameter_binding)
}

/// The element width of a parameter that points to (or is) an array of one
/// scalar type, the only shape a byte count can be read back as an element
/// count for.
fn scalar_element_width(interface_type: InterfaceType) -> Option<i64> {
    match interface_type {
        InterfaceType::CharPointer(_)
        | InterfaceType::CharArray(_, _)
        | InterfaceType::Int8Pointer
        | InterfaceType::Int8Array(_)
        | InterfaceType::UInt8Pointer
        | InterfaceType::UInt8Array(_) => Some(1),
        InterfaceType::Int16Pointer
        | InterfaceType::Int16Array(_)
        | InterfaceType::UInt16Pointer
        | InterfaceType::UInt16Array(_) => Some(2),
        InterfaceType::Int32Pointer
        | InterfaceType::Int32Array(_)
        | InterfaceType::UInt32Pointer
        | InterfaceType::UInt32Array(_)
        | InterfaceType::Float32Pointer
        | InterfaceType::Float32Array(_) => Some(4),
        InterfaceType::Int64Pointer(_)
        | InterfaceType::Int64Array(_, _)
        | InterfaceType::UInt64Pointer(_)
        | InterfaceType::UInt64Array(_, _)
        | InterfaceType::Float64Pointer
        | InterfaceType::Float64Array(_) => Some(8),
        InterfaceType::Int128Pointer
        | InterfaceType::UInt128Pointer
        | InterfaceType::Int128Array(_)
        | InterfaceType::UInt128Array(_) => Some(16),
        _ => None,
    }
}

thread_local! {
    /// How many addresses are being spelled inside one another's indices.
    static NESTED_ADDRESS_SPELLINGS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// An index inside an address spelling. It is named through the tables,
/// so a local reads as its name and a loaded value as the cell it was
/// loaded from. Naming a load spells its address, whose own index can be a
/// load again, and one address can be reached from itself that way; past a
/// small nesting the index is spelled without the tables, which ends it.
fn describe_address_index(
    index: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    const NESTING_LIMIT: u32 = 2;
    let depth = NESTED_ADDRESS_SPELLINGS.with(std::cell::Cell::get);
    if depth >= NESTING_LIMIT {
        return describe_machine_operand(index, ParameterBinding::default());
    }
    struct Leave(u32);
    impl Drop for Leave {
        fn drop(&mut self) {
            NESTED_ADDRESS_SPELLINGS.with(|nested| nested.set(self.0));
        }
    }
    NESTED_ADDRESS_SPELLINGS.with(|nested| nested.set(depth + 1));
    let _leave = Leave(depth);
    describe_machine_operand(index, parameter_binding)
}

pub(in crate::surface) fn describe_pointer(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    if matches!(
        pointer.base,
        AddressBase::ContractResult
            | AddressBase::ContractException
            | AddressBase::AggregateReturn { .. }
            | AddressBase::AutomaticLocal { .. }
            | AddressBase::ReferenceCarrier { .. }
            | AddressBase::StaticObject { .. }
    ) {
        return if matches!(pointer.offset.view(), OffsetView::Constant(0)) {
            pointer.base.to_string()
        } else {
            format!(
                "byte_offset({}, {})",
                pointer.base,
                describe_pointer_offset_with_context(&pointer.offset, parameter_binding)
            )
        };
    }
    if let AddressBase::StringLiteral { identity, .. } = &pointer.base {
        return if matches!(pointer.offset.view(), OffsetView::Constant(0)) {
            identity.to_string()
        } else {
            format!(
                "byte_offset({identity}, {})",
                describe_pointer_offset_with_context(&pointer.offset, parameter_binding)
            )
        };
    }
    if let Some((name, _)) = super::proof_diagnostics::render::c_library_pointer_name(pointer) {
        return if matches!(pointer.offset.view(), OffsetView::Constant(0)) {
            name
        } else {
            format!(
                "byte_offset({name}, {})",
                describe_pointer_offset_with_context(&pointer.offset, parameter_binding)
            )
        };
    }
    // Two parameters can point into one block, and then every one of them can
    // express the address -- `b[j]` is also `a[(b - a) + j]`. As in
    // [`describe_source_cell`], the shortest spelling is the one written
    // through the parameter the address actually belongs to, and picking it is
    // deterministic.
    // A pointer a load read is the place it was read from.
    if let Some(read) = pointer.as_loaded_value()
        && matches!(read.displacement.view(), OffsetView::Constant(0))
    {
        let place = describe_pointer_load_at(&read.defining_address, parameter_binding);
        if is_place_spelling(&place) {
            return place;
        }
    }
    let mut best: Option<String> = None;
    let mut byte_offset: Option<String> = None;
    for (parameter, argument) in parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
    {
        let Some(base) = argument.pointer_literal() else {
            continue;
        };
        if let Some(field) =
            describe_parameter_struct_field_pointer(pointer, parameter, base.address())
        {
            return field;
        }
        if let Some(spelled) = with_diagnostic_pointer_index(
            pointer,
            base,
            diagnostic_parameter_element_width(parameter),
            |index| {
                let name = crate::surface::surface_parameter_binding(parameter.binding_name());
                if index.written_literal_bits() == Some((MachineIntegerType::Int32, 0)) {
                    name.to_string()
                } else {
                    format!(
                        "{name}[{}]",
                        describe_address_index(index, parameter_binding)
                    )
                }
            },
        ) {
            if best.as_ref().is_none_or(|best| spelled.len() < best.len()) {
                best = Some(spelled);
            }
        } else if let Some(member) =
            describe_parameter_struct_member(pointer, parameter, base.address(), parameter_binding)
        {
            if best.as_ref().is_none_or(|best| member.len() < best.len()) {
                best = Some(member);
            }
        } else if let Some(bytes) = pointer.offset_from_base(base.address()) {
            // An address inside the parameter's object that is no whole
            // element of it -- a byte of a wider cell, say -- is still a
            // byte offset from the parameter, as a named object's is below.
            let spelled = format!(
                "(char *){} + {}",
                crate::surface::surface_parameter_binding(parameter.binding_name()),
                describe_pointer_offset(&bytes)
            );
            if byte_offset
                .as_ref()
                .is_none_or(|best: &String| spelled.len() < best.len())
            {
                byte_offset = Some(spelled);
            }
        }
    }
    if let Some(best) = best.or(byte_offset) {
        return best;
    }
    // A by-value aggregate parameter is two objects: the callee's copy,
    // which the tables name, and the argument it was copied from, which a
    // claim about the parameter reads. The second is the caller's.
    for (parameter, argument) in parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
    {
        let Some(copy) = argument.pointer_literal() else {
            continue;
        };
        let Some(source) = crate::kernel::registered_aggregate_argument_source(&copy.base) else {
            continue;
        };
        // A pointer the argument holds in a field is that field's value,
        // the same in the copy and in the argument it was copied from.
        if let Some(field) = describe_parameter_struct_field_pointer(pointer, parameter, &source) {
            return field.replacen("->", ".", 1);
        }
        let name = format!("the caller's {}", parameter.name());
        if let Some(member) =
            describe_struct_member_from(pointer, parameter, &source, &name, ".", parameter_binding)
        {
            return member;
        }
        if *pointer == source {
            return name;
        }
    }
    match &pointer.base {
        // External argument blocks are verifier-owned lowering artifacts. Do
        // not expose their block names or offsets in user-facing diagnostics.
        AddressBase::ExternalArgument => "the pointer value at this program point".to_string(),
        // A named object (a local, global or static, or the object a
        // parameter points into) is spelled by the name the source gave it,
        // never by the block's internal spelling (`local:frame:3:x@0`).
        AddressBase::Concrete(name)
            if name == "null" && matches!(pointer.offset.view(), OffsetView::Constant(0)) =>
        {
            "NULL".to_string()
        }
        block => match named_object_block(block, parameter_binding) {
            Some(name) if matches!(pointer.offset.view(), OffsetView::Constant(0)) => {
                format!("&{name}")
            }
            Some(name) => format!(
                "(char *)&{name} + {}",
                describe_pointer_offset_with_context(&pointer.offset, parameter_binding)
            ),
            // Heap, temporary and symbolic blocks have no source name.
            None => "…".to_string(),
        },
    }
}

/// Reconstructs the source spelling of a pointer loaded from a pointer-to-
/// struct parameter.  Field accesses are lowered to a memory load followed by
/// a pointer offset, so the kernel no longer carries the original `p->field`
/// AST node in the resource fact.  The parameter's parsed layout is the
/// source-level metadata needed to recover that spelling without printing the
/// lowered block, load, or version terms.
fn describe_parameter_struct_field_pointer(
    pointer: &Address,
    parameter: &crate::languages::interface::ImportedParameter,
    base: &Address,
) -> Option<String> {
    let layout = parameter
        .pointee_struct_layout()
        .or_else(|| parameter.struct_layout())?;
    // The value a load of the field read, or its storage-relative encoding.
    let (loaded_at, byte_width) = match pointer.as_loaded_value() {
        Some(read) if matches!(read.displacement.view(), OffsetView::Constant(0)) => {
            (read.defining_address, None)
        }
        Some(_) => return None,
        None => {
            let OffsetView::Int32Scaled {
                index: value,
                byte_width,
            } = pointer.offset.view()
            else {
                return None;
            };
            let operand = value.operand_view_preserving_casts();
            let loaded_at = if let Some((_, address, _)) = operand.written_read_parts() {
                address.clone()
            } else {
                crate::kernel::registered_load_for_variable(operand.variable()?)?.1
            };
            if pointer.base != base.base {
                return None;
            }
            (loaded_at, Some(byte_width))
        }
    };
    layout.fields().iter().find_map(|(name, field)| {
        let field_type = field.interface_type();
        let pointee_type = field_type.pointee_type()?;
        let pointee_width = diagnostic_c_type_byte_width(pointee_type, field.byte_width());
        if byte_width.is_some_and(|byte_width| pointee_width != byte_width) {
            return None;
        }
        let bytes = field.offset().bytes()?;
        let matches_offset = with_diagnostic_pointer_index(&loaded_at, base, 1, |index| {
            index.written_literal_bits() == Some((MachineIntegerType::Int32, u128::from(bytes)))
        })?;
        matches_offset.then(|| {
            describe_field_place(
                &crate::surface::surface_parameter_binding(parameter.binding_name()).to_string(),
                name,
            )
        })
    })
}

/// An address inside the struct a parameter points to, spelled through the
/// parameter: `p->field` for a member of `*p`, `p[i].field` for a member of
/// element `i`, and `p->field[k]` for an element of an array member.
///
/// The address is the parameter's own plus at most one index scaled by the
/// struct's size plus a constant inside the struct. Anything else has no
/// member spelling here.
///
/// The index is spelled by [`describe_address_index`].
fn describe_parameter_struct_member(
    pointer: &Address,
    parameter: &crate::languages::interface::ImportedParameter,
    base: &Address,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    describe_struct_member_from(
        pointer,
        parameter,
        base,
        parameter.name(),
        "->",
        parameter_binding,
    )
}

/// [`describe_parameter_struct_member`] against an object spelled `name`
/// whose members are selected with `select` (`->` through a pointer, `.` on
/// a value).
fn describe_struct_member_from(
    pointer: &Address,
    parameter: &crate::languages::interface::ImportedParameter,
    base: &Address,
    name: &str,
    select: &str,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    let layout = parameter
        .pointee_struct_layout()
        .or_else(|| parameter.struct_layout())?;
    // A symbolic layout's field is named by its `offsetof` term.
    if let Some(symbolic) = layout.symbolic_layout() {
        let rest = pointer.offset_from_base(base)?;
        let (None, field_layout, field) =
            crate::kernel::SymbolicLayoutName::field_displacement(&rest)?
        else {
            return None;
        };
        return (field_layout == symbolic)
            .then(|| format!("{name}{select}{}", symbolic.field_name(field)));
    }
    let size = i64::from(layout.size_bytes());
    if size == 0 {
        return None;
    }
    let mut constant = 0i64;
    let mut element = None;
    let rest = pointer.offset_from_base(base)?;
    let mut pending = vec![&rest];
    while let Some(term) = pending.pop() {
        match term.view() {
            OffsetView::Add(left, right) => {
                pending.push(left);
                pending.push(right);
            }
            OffsetView::Constant(bytes) => constant = constant.checked_add(bytes)?,
            OffsetView::Int32Scaled { index, byte_width }
            | OffsetView::Int64Scaled {
                index, byte_width, ..
            } if byte_width == size && element.is_none() => element = Some(index),
            _ => return None,
        }
    }
    let element = element
        .as_ref()
        .map(|index| index.operand_view_preserving_casts());
    // A constant past the first struct selects a later element.
    let (whole, inside) = (constant.div_euclid(size), constant.rem_euclid(size));
    let selected = match (element, whole) {
        (None, 0) => None,
        (None, whole) => Some(whole.to_string()),
        (Some(index), 0) => Some(describe_address_index(index, parameter_binding)),
        (Some(index), whole) => Some(format!(
            "{} + {whole}",
            describe_address_index(index, parameter_binding)
        )),
    };
    let fields = layout.fields();
    let (field_name, field) = fields
        .iter()
        .filter(|(_, field)| i64::from(field.offset_bytes()) <= inside)
        .max_by_key(|(_, field)| field.offset_bytes())?;
    let within = inside - i64::from(field.offset_bytes());
    let member = match &selected {
        Some(index) => format!("{name}[{index}].{field_name}"),
        None => format!("{name}{select}{field_name}"),
    };
    if within == 0 {
        return Some(member);
    }
    let width = scalar_element_width(field.interface_type())
        .or_else(|| field.array_element_width().map(i64::from))?;
    (within % width == 0).then(|| format!("{member}[{}]", within / width))
}

fn diagnostic_c_type_byte_width(interface_type: InterfaceType, pointer_width: u32) -> i64 {
    match interface_type {
        InterfaceType::Bool | InterfaceType::Char(_) | InterfaceType::UInt8 => 1,
        InterfaceType::Int8 => 1,
        InterfaceType::Int16 | InterfaceType::UInt16 => 2,
        InterfaceType::Int32 | InterfaceType::UInt32 => 4,
        InterfaceType::Int64(_) | InterfaceType::UInt64(_) => 8,
        _ if interface_type.is_pointer() => i64::from(pointer_width),
        _ => i64::from(pointer_width),
    }
}

pub(super) fn diagnostic_parameter_element_width(
    parameter: &crate::languages::interface::ImportedParameter,
) -> i64 {
    if let Some(width) = parameter.array_element_width() {
        return i64::from(width);
    }
    if let Some(pointee) = parameter
        .interface_type()
        .pointee_type()
        .filter(|ty| ty.is_pointer())
    {
        return i64::from(pointee.to_kernel_type().byte_width());
    }
    if let Some(size) = parameter
        .pointee_struct_layout()
        .and_then(|layout| layout.size().bytes())
    {
        return i64::from(size);
    }
    if !parameter.is_struct_value()
        && parameter
            .interface_type()
            .pointee_type()
            .is_some_and(|pointee| !pointee.is_pointer())
        && let Some(size) = parameter
            .struct_layout()
            .and_then(|layout| layout.size().bytes())
    {
        return i64::from(size);
    }
    // A pointer to (or array of) one scalar type is indexed by that scalar's
    // width, whatever the pointer itself occupies.
    if let Some(width) = scalar_element_width(parameter.interface_type()) {
        return width;
    }
    match parameter.interface_type() {
        InterfaceType::Int128
        | InterfaceType::UInt128
        | InterfaceType::Int128Array(_)
        | InterfaceType::UInt128Array(_) => 16,
        InterfaceType::Parameter(_) => 0,
        InterfaceType::Void => 0,
        InterfaceType::Bool => 1,
        InterfaceType::VoidPointer
        | InterfaceType::VoidPointerPointer
        | InterfaceType::Pointer
        | InterfaceType::ParameterPointer(_) => 8,
        InterfaceType::CharPointer(_)
        | InterfaceType::CharArray(_, _)
        | InterfaceType::UInt8Pointer
        | InterfaceType::UInt8Array(_) => 1,
        InterfaceType::Int8 | InterfaceType::Int8Array(_) => 1,
        InterfaceType::Int16
        | InterfaceType::UInt16
        | InterfaceType::Int16Array(_)
        | InterfaceType::UInt16Array(_) => 2,
        InterfaceType::Int32
        | InterfaceType::Char(_)
        | InterfaceType::UInt8
        | InterfaceType::UInt32
        | InterfaceType::Int32Pointer
        | InterfaceType::UInt32Pointer
        | InterfaceType::Int32Array(_)
        | InterfaceType::UInt32Array(_) => 4,
        InterfaceType::Int64(_)
        | InterfaceType::UInt64(_)
        | InterfaceType::Int64Array(_, _)
        | InterfaceType::UInt64Array(_, _) => 8,
        InterfaceType::Float32 | InterfaceType::Float32Array(_) => 4,
        InterfaceType::Float64 | InterfaceType::Float64Array(_) => 8,
        InterfaceType::Int8Pointer | InterfaceType::Int8PointerPointer => 8,
        InterfaceType::Int16Pointer
        | InterfaceType::UInt16Pointer
        | InterfaceType::Int128Pointer
        | InterfaceType::Int64Pointer(_)
        | InterfaceType::UInt128Pointer
        | InterfaceType::UInt64Pointer(_)
        | InterfaceType::Int16PointerPointer
        | InterfaceType::UInt16PointerPointer
        | InterfaceType::Int32PointerPointer
        | InterfaceType::CharPointerPointer(_)
        | InterfaceType::UInt8PointerPointer
        | InterfaceType::UInt32PointerPointer
        | InterfaceType::Int128PointerPointer
        | InterfaceType::Int64PointerPointer(_)
        | InterfaceType::UInt128PointerPointer
        | InterfaceType::UInt64PointerPointer(_)
        | InterfaceType::Float32Pointer
        | InterfaceType::Float64Pointer
        | InterfaceType::Float32PointerPointer
        | InterfaceType::Float64PointerPointer => 8,
        InterfaceType::FunctionPointer(_) => 8,
        InterfaceType::PointerArray(_, _, _) => 8,
        // A slice is indexed by its element: `&bytes[k]`.
        InterfaceType::Slice(element) => {
            use crate::kernel::SliceElement;
            match element {
                SliceElement::Int8 | SliceElement::UInt8 | SliceElement::Str => 1,
                SliceElement::Int16 | SliceElement::UInt16 => 2,
                SliceElement::Int32 | SliceElement::UInt32 | SliceElement::Float32 => 4,
                SliceElement::Int64 | SliceElement::UInt64 | SliceElement::Float64 => 8,
                SliceElement::Int128 | SliceElement::UInt128 => 16,
                SliceElement::Parameter(_) => 0,
            }
        }
    }
}

/// Whether the element offset `pointer` adds to `base` reads a 64-bit index
/// as unsigned (`Some(true)`) or signed (`Some(false)`); `None` for any other
/// offset. A 64-bit index term carries no signedness, so `p + k` and
/// `p + (k as int64)` for a `uint64` `k` share it: only this flag separates
/// the two addresses.
fn scaled_index_signedness(pointer: &Address, base: &Address) -> Option<bool> {
    if pointer.base != base.base {
        return None;
    }
    let extra = if matches!(base.offset.view(), OffsetView::Constant(0)) {
        &pointer.offset
    } else {
        match pointer.offset.view() {
            OffsetView::Add(left, right) if left == &base.offset => right,
            OffsetView::Add(left, right) if right == &base.offset => left,
            _ => return None,
        }
    };
    match extra.view() {
        OffsetView::Int64Scaled { unsigned, .. } => Some(unsigned),
        _ => None,
    }
}

/// `index` as an element index read with the signedness its offset gives
/// it. A parameter or local named with a 64-bit type of the other signedness
/// shows the conversion, `p[k as int64]`; any other index is spelled as is.
fn describe_scaled_index(
    index: MachineOperandView<'_>,
    unsigned: Option<bool>,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    let spelled = describe_machine_operand(index, parameter_binding);
    let Some(unsigned) = unsigned else {
        return spelled;
    };
    let declared = parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
        .find_map(|(parameter, argument)| {
            let ProgramExpression::Value(value) = argument else {
                return None;
            };
            let numeric = value.retained().numeric_value();
            (matches!(
                numeric.program_type(),
                ProgramType::Int64 | ProgramType::UInt64
            ) && numeric
                .value()
                .written_machine()
                .is_some_and(|(_, word)| word.written_input_view().same_predicate_operand(index)))
            .then(|| parameter.interface_type().to_kernel_type())
        });
    match (declared, unsigned) {
        (Some(crate::kernel::ProgramType::UInt64), false) => format!("{spelled} as int64"),
        (Some(crate::kernel::ProgramType::Int64), true) => format!("{spelled} as uint64"),
        _ => spelled,
    }
}

fn diagnostic_pointer_element_index_from_base(
    pointer: &Address,
    base: &Address,
    byte_width: i64,
) -> Option<OldMachineTerm> {
    with_diagnostic_pointer_index(pointer, base, byte_width, written_diagnostic_index)
}

fn with_diagnostic_pointer_index<R>(
    pointer: &Address,
    base: &Address,
    byte_width: i64,
    use_index: impl FnOnce(MachineOperandView<'_>) -> R,
) -> Option<R> {
    if pointer.base != base.base {
        return None;
    }
    if pointer.offset == base.offset {
        return Some(use_index((&OldMachineTerm::constant(0)).into()));
    }
    let displacement = match pointer.offset.view() {
        _ if matches!(base.offset.view(), OffsetView::Constant(0)) => Some(&pointer.offset),
        OffsetView::Add(left, right) if left == &base.offset => Some(right),
        OffsetView::Add(left, right) if right == &base.offset => Some(left),
        _ => None,
    };
    if let Some(offset) = displacement {
        return with_diagnostic_offset_index(offset, byte_width, use_index);
    }
    // Cancel the base's own summands, so ((a + k) + 1) - a prints as k + 1.
    if pointer.offset_from_base(base).is_some()
        && let Ok(width) = u32::try_from(byte_width)
        && let Some(index) = pointer.shared_element_index_from_base_with_width(base, width)
    {
        return Some(use_index(index.operand_view()));
    }
    let pointer_index =
        with_diagnostic_offset_index(&pointer.offset, byte_width, written_diagnostic_index)?;
    let base_index =
        with_diagnostic_offset_index(&base.offset, byte_width, written_diagnostic_index)?;
    Some(use_index(
        (&bitvector32_subtract(pointer_index, base_index)).into(),
    ))
}

/// Native input for the range arithmetic and stated-index fact readers.
fn written_diagnostic_index(view: MachineOperandView<'_>) -> OldMachineTerm {
    match view {
        MachineOperandView::Old(word) => word.clone(),
        MachineOperandView::Shared(root) => root.retained_machine_leaf().unwrap_or_else(|| {
            crate::kernel::KernelTermExport::machine(root)
                .expect("written diagnostic address index")
        }),
    }
}

fn with_diagnostic_offset_index<R>(
    offset: &AddressOffset,
    byte_width: i64,
    use_index: impl FnOnce(MachineOperandView<'_>) -> R,
) -> Option<R> {
    use crate::kernel::MachineCastSpelling as S;
    let (index, wide) = match offset.view() {
        OffsetView::Int32Scaled {
            index,
            byte_width: width,
        } if width == byte_width => (index, false),
        OffsetView::Int64Scaled {
            index,
            byte_width: width,
            ..
        } if width == byte_width => (index, true),
        OffsetView::Constant(bytes) if byte_width != 0 && bytes % byte_width == 0 => {
            let index = i32::try_from(bytes / byte_width).ok()?;
            return Some(use_index((&OldMachineTerm::constant(index as u32)).into()));
        }
        OffsetView::Add(left, right) if matches!(left.view(), OffsetView::Constant(0)) => {
            return with_diagnostic_offset_index(right, byte_width, use_index);
        }
        OffsetView::Add(left, right) if matches!(right.view(), OffsetView::Constant(0)) => {
            return with_diagnostic_offset_index(left, byte_width, use_index);
        }
        OffsetView::Add(left, right) => {
            let left = with_diagnostic_offset_index(left, byte_width, written_diagnostic_index)?;
            let right = with_diagnostic_offset_index(right, byte_width, written_diagnostic_index)?;
            return Some(use_index((&bitvector32_add(left, right)).into()));
        }
        _ => return None,
    };
    let view = match index.written_root() {
        Some(root) => MachineOperandView::Shared(root),
        None => MachineOperandView::Old(index.structural_value()),
    };
    if wide
        && let Some((S::Int64From32 | S::UInt64From32 | S::Int64FromUInt32, _, _, narrow)) =
            view.cast()
    {
        return Some(use_index(narrow));
    }
    Some(use_index(view))
}

/// Spell IEEE bits without host float formatting or NaN canonicalization.
pub(in crate::surface) fn exact_float_literal_spelling(value: &ProgramValue) -> Option<String> {
    exact_float_operand_spelling(crate::kernel::FloatOperandView::from_value(value)?)
}

pub(in crate::surface) fn exact_float_operand_spelling(
    value: crate::kernel::FloatOperandView<'_>,
) -> Option<String> {
    use crate::kernel::{KernelFloatType, MachineIntegerType};
    let (carrier, bits) = value.literal()?;
    match (value.format(), carrier) {
        (KernelFloatType::Float32, MachineIntegerType::Int32 | MachineIntegerType::UInt32)
            if bits <= u128::from(u32::MAX) =>
        {
            Some(format!("float32_from_bits(0x{bits:08x})"))
        }
        (KernelFloatType::Float64, MachineIntegerType::UInt64) if bits <= u128::from(u64::MAX) => {
            Some(format!("float64_from_bits(0x{bits:016x}u64)"))
        }
        _ => None,
    }
}

/// A value of a narrow or unsigned type as a refusal spells it. A literal
/// takes its type suffix (`5u32`), which is how the source writes one. A
/// name or a compound expression is already a typed source term, and a
/// suffix glued to it (`xu32`) would read as a different identifier.
fn typed_literal_spelling(spelled: String, suffix: &str) -> String {
    let magnitude = spelled.strip_prefix('-').unwrap_or(&spelled);
    let literal = magnitude.starts_with(|first: char| first.is_ascii_digit())
        && magnitude.parse::<f64>().is_ok();
    if literal {
        format!("{spelled}{suffix}")
    } else {
        spelled
    }
}

/// A wide range held in one element width and required in another: name
/// the range whose endpoint is the product and the product's no-wrap
/// condition, `range p[0u64..n] of 8-byte elements needs n * 8 to not wrap
/// (n * 8 <= UINT64_MAX)`.
fn describe_wide_range_no_wrap(
    no_wrap: &crate::kernel::WideRangeNoWrap,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    let range = render_resource_fact_diagnostic(&no_wrap.range, parameter_binding);
    let range = range.strip_prefix("owns ").unwrap_or(&range);
    let width = no_wrap
        .range
        .memory_range()
        .map_or(0, crate::kernel::MemoryRange::element_width);
    let product = format!(
        "{} * {}",
        describe_execution_value(no_wrap.count.value(), parameter_binding),
        no_wrap.factor
    );
    let elements = if width == 1 {
        "bytes".to_string()
    } else {
        format!("{width}-byte elements")
    };
    format!(
        "range `{range}` of {elements} needs `{product}` to not wrap (`{product} <= UINT64_MAX`): \
         a wide range stands for one of another element width only where that product is \
         decided, for example by a bound on the count"
    )
}

/// A Boolean may have its own declaration or be carried by a byte parameter.
fn describe_retained_bool(
    root: &crate::kernel::KernelTerm,
    names: ParameterBinding<'_>,
) -> Option<String> {
    use crate::kernel::{BooleanOperandView, KernelTermNode, KernelType};
    let variable = match (root.ty(), root.node()) {
        (_, KernelTermNode::BoolLiteral(truth)) => return Some(truth.to_string()),
        (KernelType::Bool, _) => None,
        (KernelType::Program(ProgramType::Bool), KernelTermNode::Variable(var)) => Some(*var),
        _ => return None,
    };
    let mut byte_name = None;
    for (parameter, argument) in names.parameters.iter().zip(names.arguments) {
        let ProgramExpression::Value(value) = argument else {
            continue;
        };
        match parameter.interface_type().to_kernel_type() {
            ProgramType::Bool if value.root() == Some(root) => {
                return Some(parameter.name().to_owned());
            }
            ProgramType::UInt8
                if byte_name.is_none()
                    && let Some(byte) = value.machine_word(MachineIntegerType::UInt8) =>
            {
                let same = match variable {
                    Some(var) => byte.variable() == Some(&var),
                    None => byte.boolean_conversion().is_some_and(|(to, held)| {
                        to == MachineIntegerType::UInt8 && held.root() == Some(root)
                    }),
                };
                if same {
                    byte_name = Some(parameter.name());
                }
            }
            _ => {}
        }
    }
    Some(byte_name.map(str::to_owned).unwrap_or_else(|| {
        let spelling = match variable {
            Some(var) => describe_machine_variable(var, names),
            None => describe_condition_with_context(BooleanOperandView::Shared(root), names),
        };
        typed_literal_spelling(spelling, "bool")
    }))
}

pub(super) fn describe_execution_value(
    value: &crate::kernel::ExecutionValue,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    use crate::kernel::{ExecutionValue, MachineIntegerType as T};
    let root = match value {
        ExecutionValue::Native(value) => return describe_program_value(value, parameter_binding),
        ExecutionValue::Shared(root) => root,
    };
    if let Some(spelling) = describe_retained_bool(root, parameter_binding) {
        return spelling;
    }
    if let Some(word) = written_program_bool(value) {
        return describe_program_bool_word(word, parameter_binding);
    }
    if let Some(float) = value.float() {
        if let Some(spelling) = exact_float_operand_spelling(float) {
            return spelling;
        }
        let suffix = match float.format() {
            crate::kernel::KernelFloatType::Float32 => "f32",
            crate::kernel::KernelFloatType::Float64 => "f64",
        };
        return typed_literal_spelling(
            describe_float_diagnostic_operand(float, parameter_binding),
            suffix,
        );
    }
    let Some((format, word)) = value.written_machine() else {
        return describe_program_value(&value.native(), parameter_binding);
    };
    if format == T::UInt32
        && let Some(bits) = word.written_input_view().written_word32()
    {
        return format!("{bits}u32");
    }
    if let Some((name, arguments)) = word.word_call()
        && let Some(spelling) = crate::kernel::layout_term_spelling(name, arguments.len())
    {
        return crate::languages::display_source_names(&spelling).into_owned();
    }
    let spelled = describe_machine_word(word, format, parameter_binding);
    let suffix = match format {
        T::Int32 => return spelled,
        T::Int8 => "i8",
        T::Int16 => "i16",
        T::Int64 => "i64",
        T::Int128 => "i128",
        T::UInt8 => "u8",
        T::UInt16 => "u16",
        T::UInt32 => "u32",
        T::UInt64 => "u64",
        T::UInt128 => "u128",
    };
    typed_literal_spelling(spelled, suffix)
}

fn describe_written_machine_literal(format: MachineIntegerType, bits: u128) -> String {
    use MachineIntegerType as T;
    let value =
        crate::kernel::MachineIntegerConstant::from_term_bits(format.format(), bits).to_integer();
    match format {
        T::Int8 | T::UInt8 | T::Int16 | T::UInt16 | T::Int32 => value.to_string(),
        T::UInt32 => format!("{value}u32"),
        T::Int64 => format!("{value}i64"),
        T::UInt64 => format!("{value}u64"),
        T::Int128 => format!("{value}i128"),
        T::UInt128 => format!("{value}u128"),
    }
}

/// Describe a captured word in the declaration context in which it was written.
fn describe_machine_word(
    word: crate::kernel::MachineOperandView<'_>,
    format: crate::kernel::MachineIntegerType,
    names: ParameterBinding<'_>,
) -> String {
    use crate::kernel::MachineOperandView;
    let written = word.written_input_view();
    if let Some(crate::kernel::WrittenMachineLeaf::Literal(format, bits)) = written.written_leaf() {
        return describe_written_machine_literal(format, bits);
    }
    if format.format().bits() <= 64 {
        let name = if let Some(naming) = names.naming {
            naming.machine_source(format, word)
        } else {
            let mut first = None;
            for (parameter, argument) in names.parameters.iter().zip(names.arguments) {
                if parameter.interface_type().to_kernel_type() != format.program_type() {
                    continue;
                }
                let ProgramExpression::Value(value) = argument else {
                    continue;
                };
                let Some(held) = value.machine_word(format) else {
                    continue;
                };
                if matches!(word, MachineOperandView::Shared(root) if value.root() == Some(root)) {
                    first = Some(parameter.name());
                    break;
                }
                if first.is_none() && same_named_machine_operand(written, held) {
                    first = Some(parameter.name());
                }
            }
            first
        };
        if let Some(name) = name {
            return name.to_owned();
        }
    }
    let word = written;
    if matches!(word, MachineOperandView::Old(_)) || word.variable().is_some() {
        return describe_machine_operand(word, names);
    }
    let describe = |child| describe_machine_word(child, format, names);
    if let Some((binary_format, operator, [left, right])) = word.binary() {
        if (binary_format, operator)
            == (
                MachineIntegerType::Int64,
                crate::kernel::MachineBinaryOp::Subtract,
            )
            && let Some(difference) = describe_parameter_pointer_difference(left, right, names)
        {
            return difference;
        }
        return format!(
            "({} {} {})",
            describe(left),
            operator.program_symbol(),
            describe(right)
        );
    }
    if let Some((_, _, child)) = word.unary() {
        return format!("~{}", describe(child));
    }
    if let Some((_, source, destination, child)) = word.cast() {
        return format!(
            "({})",
            click_cast(
                &describe_machine_word(child, source, names),
                destination.name()
            )
        );
    }
    crate::surface::proof_diagnostics::render::render_machine_word(word, format, names)
}

/// `(e - p)` for the difference of two pointer parameters' `int32` element
/// coordinates at one element width: the term C pointer subtraction lowers to.
fn describe_parameter_pointer_difference(
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
    names: ParameterBinding<'_>,
) -> Option<String> {
    let parameter = |view: MachineOperandView<'_>| {
        let (crate::kernel::MachineCastSpelling::Int64From32, _, _, child) = view.cast()? else {
            return None;
        };
        let (name, address) = parameter_pointer_with_coordinate(*child.variable()?, names)?;
        let crate::kernel::OffsetView::Int32Scaled { byte_width, .. } =
            crate::kernel::OffsetTree::view(&address.offset)
        else {
            return None;
        };
        Some((name, byte_width))
    };
    let (left, left_width) = parameter(left)?;
    let (right, right_width) = parameter(right)?;
    (left_width == right_width).then(|| format!("({left} - {right})"))
}

/// The pointer parameter whose argument address has `variable` as its
/// `int32` element coordinate, with that address.
pub(crate) fn parameter_pointer_with_coordinate<'n>(
    variable: crate::kernel::Variable,
    names: ParameterBinding<'n>,
) -> Option<(&'n str, &'n Address)> {
    if let Some(naming) = names.naming {
        let address = naming.pointer_with_coordinate(variable)?;
        let (parameter, _) = naming.pointer_source(address)?;
        return Some((parameter.name(), address));
    }
    names
        .parameters
        .iter()
        .zip(names.arguments)
        .find_map(|(parameter, argument)| {
            let address = argument.pointer_literal()?.address();
            let crate::kernel::OffsetView::Int32Scaled { index, .. } =
                crate::kernel::OffsetTree::view(&address.offset)
            else {
                return None;
            };
            (address.base == crate::kernel::AddressBase::ExternalArgument
                && index.operand_view().variable() == Some(&variable))
            .then(|| (parameter.name(), address))
        })
}

fn describe_program_bool_word(
    word: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    if let Some((MachineIntegerType::UInt8, bits @ 0..=1)) = word.written_literal_bits() {
        return (bits != 0).to_string();
    }
    typed_literal_spelling(describe_machine_operand(word, parameter_binding), "bool")
}

pub(super) fn describe_program_value(
    value: &ProgramValue,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    match value.numeric_value() {
        ProgramValue::PointerInteger(_) => unreachable!("numeric projection"),
        ProgramValue::Parameter(term) => format!("{term:?}"),
        ProgramValue::Void => "void".to_string(),
        value @ ProgramValue::Int128(_) => {
            let (_, word) = value.written_integer_operand().expect("wide integer word");
            typed_literal_spelling(describe_machine_operand(word, parameter_binding), "i128")
        }
        value @ ProgramValue::UInt128(_) => {
            let (_, word) = value.written_integer_operand().expect("wide integer word");
            typed_literal_spelling(describe_machine_operand(word, parameter_binding), "u128")
        }
        ProgramValue::Bool(value) => {
            describe_program_bool_word(value.operand_view(), parameter_binding)
        }
        value @ ProgramValue::Int8(_) => {
            let (_, word) = value.written_integer_operand().expect("Int8 word");
            typed_literal_spelling(describe_machine_operand(word, parameter_binding), "i8")
        }
        value @ ProgramValue::Int16(_) => {
            let (_, word) = value.written_integer_operand().expect("Int16 word");
            typed_literal_spelling(describe_machine_operand(word, parameter_binding), "i16")
        }
        ProgramValue::Int32(word) => {
            describe_machine_operand(word.operand_view(), parameter_binding)
        }
        value @ ProgramValue::UInt8(_) => {
            let (_, word) = value.written_integer_operand().expect("UInt8 word");
            typed_literal_spelling(describe_machine_operand(word, parameter_binding), "u8")
        }
        ProgramValue::UInt32(literal_word)
            if let Some(value) = &literal_word.operand_view().written_word32_bits() =>
        {
            format!("{value}u32", value = constant_u32(*value))
        }
        ProgramValue::UInt32(value) => typed_literal_spelling(
            describe_machine_operand(value.operand_view(), parameter_binding),
            "u32",
        ),
        value @ ProgramValue::UInt16(_) => {
            let (_, word) = value.written_integer_operand().expect("UInt16 word");
            typed_literal_spelling(describe_machine_operand(word, parameter_binding), "u16")
        }
        // A 64-bit constant already carries its suffix.
        value @ ProgramValue::Int64(_) => {
            let (_, word) = value.written_integer_operand().expect("Int64 word");
            typed_literal_spelling(describe_machine_operand(word, parameter_binding), "i64")
        }
        value @ ProgramValue::UInt64(_) => {
            let (_, word) = value.written_integer_operand().expect("UInt64 word");
            typed_literal_spelling(describe_machine_operand(word, parameter_binding), "u64")
        }
        value @ (ProgramValue::Float32(_) | ProgramValue::Float64(_)) => {
            let operand = crate::kernel::FloatOperandView::from_value(value).expect("float value");
            exact_float_operand_spelling(operand).unwrap_or_else(|| {
                let suffix = match operand.format() {
                    crate::kernel::KernelFloatType::Float32 => "f32",
                    crate::kernel::KernelFloatType::Float64 => "f64",
                };
                typed_literal_spelling(
                    describe_float_diagnostic_operand(operand, parameter_binding),
                    suffix,
                )
            })
        }
        ProgramValue::Pointer(pointer)
            if matches!(
                pointer.address().base,
                AddressBase::ContractResult
                    | AddressBase::ContractException
                    | AddressBase::AggregateReturn { .. }
                    | AddressBase::StringLiteral { .. }
                    | AddressBase::AutomaticLocal { .. }
                    | AddressBase::ReferenceCarrier { .. }
                    | AddressBase::StaticObject { .. }
            ) =>
        {
            let base = describe_pointer(pointer, parameter_binding);
            let ty = crate::kernel::program_type_spelling(pointer.program_type());
            format!("({})", click_cast(&base, ty))
        }
        ProgramValue::Pointer(pointer) => describe_pointer(pointer, parameter_binding),
    }
}

/// Whether `rendered` is wholly one parenthesized group, `(a as (T *))`.
fn is_parenthesized(rendered: &str) -> bool {
    let Some(inner) = rendered
        .strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'))
    else {
        return false;
    };
    let mut depth = 0usize;
    for character in inner.chars() {
        match character {
            '(' => depth += 1,
            ')' => match depth.checked_sub(1) {
                Some(next) => depth = next,
                None => return false,
            },
            _ => {}
        }
    }
    depth == 0
}

/// A pointer displaced by `bytes`: `byte_offset(p, 8)`, or, at a symbolic
/// layout's field, which has no number, the field's address `&p->f`, which
/// lowers to the same displacement.
fn describe_pointer_offset_bytes(pointer: &str, bytes: crate::kernel::LayoutOffset) -> String {
    match bytes {
        crate::kernel::LayoutOffset::Bytes(_) => format!("byte_offset({pointer}, {bytes})"),
        crate::kernel::LayoutOffset::Field(layout, field) => {
            let field = layout.field_name(field);
            if is_place_spelling(pointer) {
                format!("&{pointer}->{field}")
            } else {
                format!("&({pointer})->{field}")
            }
        }
    }
}

/// Whether a rendered pointer reads as one operand under a prefix `*`.
fn is_place_spelling(rendered: &str) -> bool {
    let mut delimiters = Vec::new();
    let mut quoted = false;
    let mut escaped = false;
    let mut after_comma = false;
    for character in rendered.chars() {
        if quoted {
            if escaped {
                escaped = false;
            } else if character == '\\' {
                escaped = true;
            } else if character == '"' {
                quoted = false;
            }
            continue;
        }
        match character {
            '"' => quoted = true,
            '(' | '[' => delimiters.push(character),
            ')' if delimiters.pop() == Some('(') => {}
            ']' if delimiters.pop() == Some('[') => {}
            ',' if delimiters.last() == Some(&'(') => {
                after_comma = true;
                continue;
            }
            ' ' if after_comma => continue,
            character if character.is_alphanumeric() || "_:->.".contains(character) => {}
            _ => return false,
        }
        after_comma = false;
    }
    !quoted && delimiters.is_empty()
}

pub(in crate::surface) fn describe_contract_segment(segment: &ContractSegment) -> String {
    let base = describe_program_expression(&segment.base);
    let current = match &segment.surface {
        // A place written alone is recorded as one element at its address.
        ContractSegmentSurface::Range {
            base: SyntaxTerm::ProgramExpression(ProgramExpression::AddressOf(place)),
            start: SyntaxTerm::ProgramExpression(ProgramExpression::Value(start)),
            end: SyntaxTerm::ProgramExpression(ProgramExpression::Value(end)),
        } if *start == int32(0)
            && *end == int32(1)
            && !matches!(place.as_ref(), ProgramExpression::Variable(_)) =>
        {
            match place.as_ref() {
                // A bare pointer name is not a memory place. Keep the
                // subscript that explicitly selects the variable's slot.
                ProgramExpression::Index(base, index)
                    if !rust_spelling()
                        && matches!(base.as_ref(), ProgramExpression::AddressOf(object)
                            if matches!(object.as_ref(), ProgramExpression::Variable(_))) =>
                {
                    describe_indexed_place(
                        &describe_program_expression(base),
                        &describe_program_expression(index),
                        true,
                    )
                }
                place => describe_program_expression(place),
            }
        }
        ContractSegmentSurface::Range {
            base:
                SyntaxTerm::CUnary {
                    operand,
                    op: CUnaryOp::AddressOf { .. },
                },
            start: SyntaxTerm::ProgramExpression(ProgramExpression::Value(start)),
            end: SyntaxTerm::ProgramExpression(ProgramExpression::Value(end)),
        } if *start == int32(0)
            && *end == int32(1)
            && !matches!(
                operand.as_ref(),
                SyntaxTerm::Binding(_)
                    | SyntaxTerm::ProgramBinding(_)
                    | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                        crate::kernel::BindingName::Named(_)
                    ))
            ) =>
        {
            describe_contract_expression(operand)
        }
        // The one element at a reference's carrier is the referenced place,
        // which the source names by the reference.
        ContractSegmentSurface::Range {
            base,
            start: SyntaxTerm::ProgramExpression(ProgramExpression::Value(start)),
            end: SyntaxTerm::ProgramExpression(ProgramExpression::Value(end)),
        } if let Some(referent) = reference_referent_place(base)
            && *start == int32(0)
            && *end == int32(1) =>
        {
            referent
        }
        ContractSegmentSurface::Range { base, start, end }
        | ContractSegmentSurface::StructRange {
            base, start, end, ..
        } => {
            let rendered_base = describe_contract_expression(base);
            // A Rust slice's range is written on the slice, whose data
            // pointer it ranges over, as an element is.
            let rendered_base = match rendered_base.strip_suffix(".as_ptr()") {
                Some(slice)
                    if !slice.is_empty()
                        && slice.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') =>
                {
                    slice.to_string()
                }
                _ => rendered_base,
            };
            let (start, end) = (
                describe_contract_expression(start),
                describe_contract_expression(end),
            );
            // A postfix range binds tighter than a prefix operator: a base
            // that is not one operand, `&a` or `*slot`, is parenthesized.
            if is_place_spelling(&rendered_base) || is_parenthesized(&rendered_base) {
                format!("{rendered_base}[{start}..{end}]")
            } else {
                format!("({rendered_base})[{start}..{end}]")
            }
        }
        ContractSegmentSurface::Field {
            base: surface_base,
            name,
            ..
        } => match surface_base {
            Some(surface_base) => cpp_model::describe_model_segment_field(surface_base, name)
                .unwrap_or_else(|| {
                    describe_field_place(&describe_contract_expression(surface_base), name)
                }),
            None => describe_field_place(&base, name),
        },
        ContractSegmentSurface::ObjectPlace { name, .. } => name.to_string(),
        // The object at a named object's address is that object.
        ContractSegmentSurface::Object(_)
            if base.strip_prefix('&').is_some_and(is_place_spelling) =>
        {
            base[1..].to_string()
        }
        ContractSegmentSurface::Object(_) if is_place_spelling(&base) => format!("*{base}"),
        ContractSegmentSurface::Object(_) => format!("*({base})"),
    };
    let current = match segment.state {
        ContractSegmentState::Current => current,
        ContractSegmentState::Old => format!("old({current})"),
    };
    if segment.uninitialized {
        format!("uninitialized({current})")
    } else {
        current
    }
}

pub(in crate::surface) fn describe_callback_source(expression: &syntax::CExpression) -> String {
    match expression {
        syntax::CExpression::Field {
            pointer,
            source: Some(source),
            ..
        } => {
            // Member lowering narrows the field after adding its offset.
            // Neither operation belongs in the source-level field spelling.
            let mut base = pointer.as_ref();
            while let syntax::CExpression::Subobject { pointer, .. } = base {
                base = pointer;
            }
            if let syntax::CExpression::PointerOffsetBytes { pointer, .. } = base {
                base = pointer;
            }
            match base {
                syntax::CExpression::AddressOf(object) => {
                    format!(
                        "{}.{}",
                        describe_callback_source(object),
                        source.field_name()
                    )
                }
                pointer => format!(
                    "{}->{}",
                    describe_callback_source(pointer),
                    source.field_name()
                ),
            }
        }
        expression => describe_program_expression(&expression.to_kernel_expression()),
    }
}

thread_local! {
    static REFERENCE_RESULT_SOURCE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static NULL_LITERAL_SOURCE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// A generated proof cannot rely on a C declaration for `NULL`.
pub(super) struct NullLiteralSourceScope(bool);

impl NullLiteralSourceScope {
    pub(super) fn enter() -> Self {
        Self(NULL_LITERAL_SOURCE.with(|slot| slot.replace(true)))
    }
}

impl Drop for NullLiteralSourceScope {
    fn drop(&mut self) {
        NULL_LITERAL_SOURCE.with(|slot| slot.set(self.0));
    }
}

/// Kernel reference results carry addresses. Function-directed proof printing
/// must spell that carrier as `&result`, and a load through it as `result`.
pub(super) struct ReferenceResultSourceScope(bool);

/// Whether `result` is spelled as a reference result's carrier here.
pub(crate) fn reference_result_source() -> bool {
    REFERENCE_RESULT_SOURCE.with(std::cell::Cell::get)
}

impl ReferenceResultSourceScope {
    pub(super) fn enter(reference: bool) -> Self {
        Self(REFERENCE_RESULT_SOURCE.with(|slot| slot.replace(reference)))
    }
}

impl Drop for ReferenceResultSourceScope {
    fn drop(&mut self) {
        REFERENCE_RESULT_SOURCE.with(|slot| slot.set(self.0));
    }
}

fn qualified_native_pointer_spelling(target: &str, constant: bool, volatile: bool) -> String {
    let target = match target {
        "float32*" => "float*",
        "float64*" => "double*",
        target => target,
    };
    if !target.contains('*') {
        return target.to_string();
    }
    let constant = if constant { "const " } else { "" };
    let volatile = if volatile { "volatile " } else { "" };
    format!("{constant}{volatile}{target}")
}

/// Click's cast, `operand as target`, from their spellings. A pointer
/// target is parenthesized, `p as (uint8 *)`. `as` binds tighter than every
/// binary operator and looser than every unary one, so an operand that is
/// not a unary expression, or a chain of casts, is parenthesized; a caller
/// that puts the cast under a unary operator parenthesizes the cast.
/// The target a written cast names: `struct S *` for a pointer to a named
/// struct, otherwise the program type, qualified as written.
pub(in crate::surface) fn cast_target_spelling(
    target_type: ProgramType,
    pointee_struct: Option<&str>,
    pointee_constant: bool,
    pointee_volatile: bool,
) -> String {
    if let Some(struct_name) = pointee_struct {
        return format!("struct {struct_name} *");
    }
    let spelling = match target_type {
        ProgramType::Float32Pointer => "float*",
        ProgramType::Float64Pointer => "double*",
        _ => crate::kernel::program_type_spelling(target_type),
    };
    qualified_native_pointer_spelling(spelling, pointee_constant, pointee_volatile)
}

/// The written conversion a pointer converted from an integer word stands
/// for: its word, and the cast's target type and pointee struct, recovered
/// from the pointer's retained type and object class. The raiser and the
/// diagnostic renderer both spell `(word as (T *))` from it.
pub(in crate::surface) fn integer_pointer_cast(
    pointer: &crate::kernel::Pointer,
) -> Option<(
    &crate::kernel::RetainedProgramValue,
    ProgramType,
    Option<String>,
)> {
    let word = pointer.integer_cast_operand()?;
    let pointee_struct = match pointer.object_class() {
        Some(crate::kernel::effective_type::CAccessClass::Struct(class)) => {
            Some(class.tag().to_string())
        }
        _ => None,
    };
    Some((word, pointer.program_type(), pointee_struct))
}

pub(in crate::surface) fn click_cast(operand: &str, target: &str) -> String {
    let target = click_cast_target(target);
    if spells_cast_operand(operand) {
        format!("{operand} as {target}")
    } else {
        format!("({operand}) as {target}")
    }
}

/// A cast target as Click source writes it: a numeric type bare, a pointer
/// parenthesized with a space before its `*`, `(uint8 *)`.
pub(in crate::surface) fn click_cast_target(target: &str) -> String {
    let source_name = |name: &str| match name {
        "float32" => "float".to_string(),
        "float64" => "double".to_string(),
        name => name.to_string(),
    };
    let Some(star) = target.find('*') else {
        return source_name(target);
    };
    let (pointee, stars) = target.split_at(star);
    format!("({} {stars})", source_name(pointee.trim_end()))
}

/// Whether `text` reads as the operand of an `as` cast without parentheses:
/// a unary expression (no space outside brackets), optionally followed by
/// casts of it, `x as int32 as uint64`.
pub(in crate::surface) fn spells_cast_operand(text: &str) -> bool {
    let mut depth = 0i32;
    let mut quoted = false;
    let bytes = text.as_bytes();
    let mut index = 0;
    while index < bytes.len() {
        let byte = bytes[index];
        match byte {
            b'"' => quoted = !quoted,
            _ if quoted => {}
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            b' ' if depth == 0 => {
                // Only a cast may follow at the top level: ` as T`.
                let rest = &text[index..];
                let Some(target) = rest.strip_prefix(" as ") else {
                    return false;
                };
                let end = if target.starts_with('(') {
                    let mut nesting = 0i32;
                    target
                        .char_indices()
                        .find_map(|(at, ch)| {
                            match ch {
                                '(' => nesting += 1,
                                ')' => nesting -= 1,
                                _ => {}
                            }
                            (nesting == 0).then_some(at + 1)
                        })
                        .unwrap_or(target.len())
                } else {
                    target.find(' ').unwrap_or(target.len())
                };
                index += 4 + end;
                continue;
            }
            _ => {}
        }
        index += 1;
    }
    !text.is_empty()
}

/// The path step that names an operator of kind `kind`.
pub(in crate::surface) fn operator_step_name(kind: crate::kernel::OperatorKind) -> &'static str {
    match kind {
        crate::kernel::OperatorKind::And => "and",
        crate::kernel::OperatorKind::Or => "or",
        crate::kernel::OperatorKind::Ternary => "ternary",
    }
}

/// The operator `kind` as a reader names it.
pub(in crate::surface) fn describe_operator_kind(
    kind: crate::kernel::OperatorKind,
) -> &'static str {
    match kind {
        crate::kernel::OperatorKind::And => "`&&`",
        crate::kernel::OperatorKind::Or => "`||`",
        crate::kernel::OperatorKind::Ternary => "the ternary operator",
    }
}

/// The type argument `T` of a typed load `load<T>(p)`, as the parser reads
/// it back: the C type in Click's spelling, `volatile` for a volatile
/// access, and `const` for a pointer whose pointee is `const`.
pub(in crate::surface) fn typed_load_type_argument(
    value_type: ProgramType,
    volatile: bool,
    pointee_constant: bool,
) -> String {
    let spelled = match value_type {
        ProgramType::FunctionPointer(signature) => {
            super::validation::describe_callback_signature(signature)
        }
        ProgramType::Bool => "Bool".to_string(),
        value_type => crate::kernel::program_type_spelling(value_type)
            .replace("float32", "float")
            .replace("float64", "double"),
    };
    let constant = if pointee_constant { "const " } else { "" };
    let volatile = if volatile { "volatile " } else { "" };
    format!("{volatile}{constant}{spelled}")
}

pub(super) fn describe_program_expression(expression: &ProgramExpression) -> String {
    match expression {
        ProgramExpression::StringLiteral(identity) => identity.to_string(),
        ProgramExpression::Value(literal_value)
            if let Some(pointer) = literal_value.value().pointer()
                && pointer.is_null()
                && !matches!(pointer.program_type(), ProgramType::FunctionPointer(_))
                && NULL_LITERAL_SOURCE.with(std::cell::Cell::get) =>
        {
            let target = qualified_native_pointer_spelling(
                crate::kernel::program_type_spelling(pointer.program_type()),
                false,
                false,
            );
            format!("({})", click_cast("0u64", &target))
        }
        ProgramExpression::Value(value) => {
            describe_execution_value(value.value(), ParameterBinding::default())
        }
        ProgramExpression::Variable(name)
            if name.is_named("result") && REFERENCE_RESULT_SOURCE.with(std::cell::Cell::get) =>
        {
            "&result".into()
        }
        ProgramExpression::Variable(name) => rust_binding_spelling(name).unwrap_or_else(|| {
            // A declared local or static written by a spelling that is also
            // a Click value is written `program::name`: bare, the name is
            // that value wherever it is valid, as `iterations` is inside
            // `at(loop(i).head, ...)`. One its typed selector spells needs
            // no qualifier. A binding named by its spelling alone may carry
            // the contract result, so its raise decides at its origin.
            let spelled = name.to_string();
            if (name.local_id().is_some() || name.static_id().is_some())
                && name.source_spelling() == Some(spelled.as_str())
                && crate::surface::is_click_value_name(spelled.as_str())
            {
                format!("program::{spelled}")
            } else {
                spelled
            }
        }),
        ProgramExpression::FunctionAddress(name) => format!("&{name}"),
        // A step's result is spelled by its step, as lowering reads it back.
        ProgramExpression::StepResult { step, .. }
            if let Some(spelled) = step_result_expression(*step) =>
        {
            describe_contract_expression(&spelled)
        }
        ProgramExpression::StepResult {
            origin: crate::kernel::StepOrigin::BuiltinConstantP,
            ..
        } => "__builtin_constant_p(…)".into(),
        ProgramExpression::StepResult {
            origin: crate::kernel::StepOrigin::Call(function_name),
            ..
        } => format!("{}(…)", describe_called_function(function_name)),
        ProgramExpression::StepResult {
            origin: crate::kernel::StepOrigin::Prior(local),
            ..
        } => format!(
            "{} (before its update)",
            rust_variable_spelling(local).unwrap_or_else(|| local.clone())
        ),
        ProgramExpression::StepResult {
            origin: crate::kernel::StepOrigin::Operator(kind),
            ..
        } => format!("the value of {}", describe_operator_kind(*kind)),
        ProgramExpression::StepResult {
            origin: crate::kernel::StepOrigin::Value(what),
            ..
        } => format!("the value of {what}"),
        ProgramExpression::Cast {
            expression,
            target_type,
            pointee_struct,
            pointee_constant,
            pointee_volatile,
            ..
        } => {
            // The contract parser accepts the null pointer constant directly;
            // a C header's `(void *)0` must not expose the kernel type name.
            if target_type.is_pointer()
                && !pointee_constant
                && !pointee_volatile
                && matches!(
                    expression.as_ref(),
                    ProgramExpression::Value(value) if matches!(value.int32_word().and_then(|word| word.written_leaf()), Some(crate::kernel::WrittenMachineLeaf::Literal(MachineIntegerType::Int32, 0)))
                )
            {
                return "0".into();
            }
            if let Some(struct_name) = pointee_struct {
                return format!(
                    "({})",
                    click_cast(
                        &describe_program_expression(expression),
                        &cast_target_spelling(*target_type, Some(struct_name), false, false)
                    )
                );
            }
            if rust_spelling()
                && let Some(spelling) = rust_scalar_spelling(target_type)
            {
                return format!(
                    "({} as {spelling})",
                    describe_program_expression(expression)
                );
            }
            let spelling =
                cast_target_spelling(*target_type, None, *pointee_constant, *pointee_volatile);
            // Contract expressions use the `expression as type` cast syntax.
            // Wrap the complete cast so it remains a single term when it is
            // embedded in a generated comparison or another proposition.
            format!(
                "({})",
                click_cast(&describe_program_expression(expression), &spelling)
            )
        }
        ProgramExpression::Negate(expression) | ProgramExpression::FloatNegate(expression) => {
            format!("-{}", describe_program_expression(expression))
        }
        ProgramExpression::EnumConstruct {
            enum_type,
            variant,
            fields,
        } => {
            let name = format!("{}::{variant}", enum_type.name());
            if fields.is_empty() {
                name
            } else {
                format!(
                    "{name}({})",
                    fields
                        .iter()
                        .map(describe_program_expression)
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
        }
        ProgramExpression::EnumField {
            value,
            variant,
            index,
        } => format!(
            "({} as {variant}).{index}",
            describe_program_expression(value)
        ),
        ProgramExpression::EnumIs { value, variant } => {
            format!("{} is {variant}", describe_program_expression(value))
        }
        ProgramExpression::SliceLength(_)
        | ProgramExpression::SliceData(_)
        | ProgramExpression::SliceFromRawParts { .. } => describe_contract_expression(
            &crate::surface::proof::raise_program_slice_operation(expression)
                .expect("a program slice operation raises"),
        ),
        ProgramExpression::FloatClassification {
            expression,
            classification,
        } => format!(
            "is{classification:?}({})",
            describe_program_expression(expression)
        ),
        ProgramExpression::Ternary {
            condition,
            then_branch,
            else_branch,
        } => format!(
            "{} ? {} : {}",
            describe_program_expression(condition),
            describe_program_expression(then_branch),
            describe_program_expression(else_branch)
        ),
        ProgramExpression::AddressOf(target) => format!("&{}", describe_program_expression(target)),
        ProgramExpression::CheckedObjectAddress(target) => {
            format!(
                "address of live object `{}`",
                describe_program_expression(target)
            )
        }
        ProgramExpression::PointerOffsetBytes { pointer, bytes } => {
            describe_pointer_offset_bytes(&describe_program_expression(pointer), *bytes)
        }
        ProgramExpression::Subobject { pointer, .. } => describe_program_expression(pointer),
        ProgramExpression::LessThan(left, right) => {
            describe_binary_program_expression(left, "<", right)
        }
        ProgramExpression::LessEqual(left, right) => {
            describe_binary_program_expression(left, "<=", right)
        }
        ProgramExpression::GreaterThan(left, right) => {
            describe_binary_program_expression(left, ">", right)
        }
        ProgramExpression::GreaterEqual(left, right) => {
            describe_binary_program_expression(left, ">=", right)
        }
        ProgramExpression::Equal(left, right) => {
            describe_binary_program_expression(left, "==", right)
        }
        ProgramExpression::NotEqual(left, right) => {
            describe_binary_program_expression(left, "!=", right)
        }
        ProgramExpression::Not(expression) => {
            format!("!{}", describe_program_expression(expression))
        }
        ProgramExpression::And(left, right) => {
            describe_binary_program_expression(left, "&&", right)
        }
        ProgramExpression::Or(left, right) => describe_binary_program_expression(left, "||", right),
        ProgramExpression::Add(left, right) => describe_binary_program_expression(left, "+", right),
        ProgramExpression::Subtract(left, right) => {
            describe_binary_program_expression(left, "-", right)
        }
        ProgramExpression::Multiply(left, right) => {
            describe_binary_program_expression(left, "*", right)
        }
        ProgramExpression::Divide(left, right) => {
            describe_binary_program_expression(left, "/", right)
        }
        ProgramExpression::Remainder(left, right) => {
            describe_binary_program_expression(left, "%", right)
        }
        ProgramExpression::ShiftLeft(left, right) => {
            describe_binary_program_expression(left, "<<", right)
        }
        ProgramExpression::RustShiftLeft(left, right) => {
            describe_binary_program_expression(left, "<<", right)
        }
        ProgramExpression::ShiftRight(left, right) => {
            describe_binary_program_expression(left, ">>", right)
        }
        ProgramExpression::RustShiftRight(left, right) => {
            describe_binary_program_expression(left, ">>", right)
        }
        ProgramExpression::BitwiseAnd(left, right) => {
            describe_binary_program_expression(left, "&", right)
        }
        ProgramExpression::BitwiseOr(left, right) => {
            describe_binary_program_expression(left, "|", right)
        }
        ProgramExpression::BitwiseXor(left, right) => {
            describe_binary_program_expression(left, "^", right)
        }
        ProgramExpression::BitwiseNot(expression) => {
            format!("~{}", describe_program_expression(expression))
        }
        // A load through `&name` keeps its address form. Whether it reads a
        // scalar referent whole or the first field of a struct referent
        // depends on a type this printer does not have.
        ProgramExpression::Load(pointer) => format!("*{}", describe_program_expression(pointer)),
        ProgramExpression::TypedLoad {
            pointer,
            value_type,
            volatile,
            pointee_constant,
            ..
        } => {
            if !*volatile
                && let Some(place) =
                    describe_read_through_parameter(pointer, *value_type, *pointee_constant)
            {
                return place;
            }
            format!(
                "load<{}>({})",
                typed_load_type_argument(*value_type, *volatile, *pointee_constant),
                describe_program_expression(pointer)
            )
        }
        ProgramExpression::Index(base, index) => {
            // A read through the checked address of a C++ reference's
            // object is the original lvalue. The read itself requires live
            // storage; diagnostic address prose is not source syntax.
            if let ProgramExpression::CheckedObjectAddress(object) = base.as_ref()
                && matches!(
                    index.as_ref(),
                    ProgramExpression::Value(value) if matches!(value.int32_word().and_then(|word| word.written_leaf()), Some(crate::kernel::WrittenMachineLeaf::Literal(MachineIntegerType::Int32, 0)))
                )
            {
                return describe_program_expression(object);
            }
            let explicit_local = indexed_local_address(base);
            let (base, index) = (
                describe_program_expression(base),
                describe_program_expression(index),
            );
            describe_indexed_place(&base, &index, explicit_local)
        }
    }
}

/// A load at `pointer`, as a sidecar would write the value read. A load at
/// the address of a reference parameter's referent is the referent: `value`
/// for a scalar, and the field at its start for a struct, `box.first`. A
/// load at a constant offset from a struct pointer parameter where exactly
/// one field starts is that field, `s->len`. Any other load keeps the
/// explicit `load(...)` form.
/// A `kind` read of a field of the struct a loaded pointer points at:
/// `o->b->len`, where `o->b` is that load. The field's declared type must
/// be read with exactly this kind.
pub(in crate::surface) fn diagnostic_loaded_field_load_cell(
    pointer: &Address,
    kind: crate::kernel::LoadKind,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    loaded_field_cell(pointer, parameter_binding, |field_type| {
        crate::kernel::LoadKind::of_type(field_type.to_kernel_type())
            .is_some_and(|read| read.reads_word_of(kind))
    })
}

/// A pointer field of the struct a loaded pointer points at, `o->b->next`,
/// where `o->b` is that load: the cell a pointer read at `pointer` reads.
pub(in crate::surface) fn diagnostic_loaded_pointer_field_cell(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    loaded_field_cell(pointer, parameter_binding, |field_type| {
        field_type.is_pointer()
    })
}

/// The one field of the struct a loaded pointer points at that starts at
/// `pointer` and whose declared type `accepts`, spelled through the load.
fn loaded_field_cell(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    accepts: impl Fn(&crate::languages::interface::InterfaceType) -> bool,
) -> Option<String> {
    pointer.as_loaded_value()?;
    let (address, offset) = loaded_pointer_base(pointer)?;
    let layout =
        object_fields::ambient_struct_layout(&pointee_struct_at(&address, parameter_binding)?)?;
    let mut fields = layout.fields().iter().filter(|(_, field)| {
        field.offset().bytes().map(u64::from) == Some(offset) && accepts(&field.interface_type())
    });
    let (Some((name, _)), None) = (fields.next(), fields.next()) else {
        return None;
    };
    let base = describe_pointer(
        &pointer.with_offset(AddressOffset::constant(0)),
        parameter_binding,
    );
    is_place_spelling(&base).then(|| describe_field_place(&base, name))
}

/// The place a load of `pointer` reads, when it has a source spelling.
pub(in crate::surface) fn diagnostic_load_place(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    let place = describe_load_at(pointer, parameter_binding);
    is_place_spelling(&place).then_some(place)
}

pub(super) fn describe_contract_entry_resource_error(
    error: &crate::kernel::RuntimeError,
    parameter_binding: ParameterBinding<'_>,
    struct_layouts: &BTreeMap<String, crate::languages::interface::RecordLayout>,
) -> String {
    let mut message = describe_runtime_error(error, parameter_binding);
    if let Some(range) = error.missing_contract_read()
        && range.constant_start() == Some(0)
        && range.constant_end() == Some(1)
        && let Some(place) =
            describe_struct_field_load(range.base(), parameter_binding, Some(struct_layouts))
    {
        message.push_str(&format!(
            "\n  cannot read `{place}` at entry. If the caller should supply read access, add `views {place};` to the contract"
        ));
    }
    message
}

/// The place a pointer was read from. A pointer field of a struct-typed
/// global or local is that field, `first.p`, not the object it starts.
fn describe_pointer_load_at(pointer: &Address, parameter_binding: ParameterBinding<'_>) -> String {
    if let OffsetView::Constant(offset) = pointer.offset.view()
        && let Ok(offset) = u32::try_from(offset)
        && let Some(field) = object_fields::object_pointer_field_surface(&pointer.base, offset)
    {
        return field;
    }
    describe_load_at(pointer, parameter_binding)
}

fn describe_load_at(pointer: &Address, parameter_binding: ParameterBinding<'_>) -> String {
    if let Some(field) = describe_struct_field_load(pointer, parameter_binding, None) {
        return field;
    }
    let address = describe_pointer(pointer, parameter_binding);
    let referent = parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
        .find_map(|(parameter, argument)| {
            let base = argument.pointer_literal()?;
            (parameter.is_reference() && base.address() == pointer)
                .then_some((parameter, parameter.name()))
        });
    match referent {
        Some((parameter, referent)) => match parameter
            .pointee_struct_layout()
            .or_else(|| parameter.struct_layout())
        {
            None => referent.to_string(),
            Some(layout) => match layout.leaf_field_offsets().find(|(_, offset)| *offset == 0) {
                Some((field, _)) => format!("{referent}.{field}"),
                None => dereference_spelling(&address),
            },
        },
        None => dereference_spelling(&address),
    }
}

/// The place an address spelling reads: `x` for `&x`, the place itself for
/// a cell spelling such as `p[1]` or `the caller's s.f`, and `*p` or
/// `*(p + 1)` otherwise.
fn dereference_spelling(address: &str) -> String {
    if let Some(place) = address.strip_prefix('&')
        && is_place_spelling(place)
    {
        return place.to_string();
    }
    if address.starts_with("the caller's ") || address.ends_with(']') && is_cell_spelling(address) {
        return address.to_string();
    }
    if is_place_spelling(address) {
        format!("*{address}")
    } else {
        format!("*({address})")
    }
}

/// Whether a spelling is a name followed by index brackets, `p[i + 1]`.
fn is_cell_spelling(text: &str) -> bool {
    text.split_once('[')
        .is_some_and(|(base, _)| is_place_spelling(base) && !base.is_empty())
}

/// The field of a struct pointer parameter a load at `pointer` reads, when
/// `pointer` is a constant byte offset from the parameter and exactly one
/// field of its layout starts there. The load carries no width here, so a
/// nested struct or a union whose members share that offset stays a load.
fn describe_struct_field_load(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    struct_layouts: Option<&BTreeMap<String, crate::languages::interface::RecordLayout>>,
) -> Option<String> {
    for (parameter, argument) in parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
    {
        let Some(base) = argument.pointer_literal() else {
            continue;
        };
        if parameter.is_struct_value() || parameter.is_reference() {
            continue;
        }
        let Some(layout) = parameter
            .pointee_struct_layout()
            .or_else(|| parameter.struct_layout())
            .or_else(|| struct_layouts?.get(parameter.struct_name()?))
        else {
            continue;
        };
        let Some(offset) = diagnostic_pointer_element_index_from_base(pointer, base.address(), 1)
            .and_then(|offset| offset.as_const())
        else {
            continue;
        };
        let mut fields = layout
            .leaf_field_offsets()
            .filter(|(_, field_offset)| *field_offset == offset);
        if let (Some((field, _)), None) = (fields.next(), fields.next()) {
            return Some(describe_field_place(
                &crate::surface::surface_parameter_binding(parameter.binding_name()).to_string(),
                field,
            ));
        }
    }
    // A field of a struct reached through a pointer some load read:
    // `o->b->data`, where `o->b` is that load.
    let (address, offset) = loaded_pointer_base(pointer)?;
    let layout =
        object_fields::ambient_struct_layout(&pointee_struct_at(&address, parameter_binding)?)?;
    let mut fields = layout
        .leaf_field_offsets()
        .filter(|(_, field_offset)| u64::from(*field_offset) == offset);
    let (Some((field, _)), None) = (fields.next(), fields.next()) else {
        return None;
    };
    let base = describe_load_at(&address, parameter_binding);
    is_place_spelling(&base).then(|| format!("{base}->{field}"))
}

/// `(a, c)` for the address `c` bytes past the pointer a load of `a` read.
fn loaded_pointer_base(address: &Address) -> Option<(Address, u64)> {
    let (loaded_from, bytes) = loaded_pointer_split(address)?;
    Some((loaded_from, u64::from(bytes.as_const()?)))
}

/// `(a, bytes)` for an address past the pointer a load of `a` read, with
/// the rest of its offset as a byte count, which may be symbolic.
fn loaded_pointer_split(address: &Address) -> Option<(Address, OldMachineTerm)> {
    if let Some(read) = address.as_loaded_value() {
        return Some((
            read.defining_address,
            pointer_offset_bytes(&read.displacement)?,
        ));
    }
    if address.base != AddressBase::ExternalArgument {
        return None;
    }
    let mut summands = Vec::new();
    let mut pending = vec![&address.offset];
    while let Some(offset) = pending.pop() {
        match offset.view() {
            OffsetView::Add(left, right) => {
                pending.push(right);
                pending.push(left);
            }
            _ => summands.push(offset),
        }
    }
    let loaded = |summand: &AddressOffset| match summand.view() {
        OffsetView::Int32Scaled { index, .. } => {
            let variable = index.operand_view_preserving_casts().variable()?;
            (crate::kernel::is_load_variable(variable)
                && crate::kernel::registered_load_for_variable(variable).is_some())
            .then_some(*variable)
        }
        _ => None,
    };
    let mut variables = summands.iter().filter_map(|summand| loaded(summand));
    let (Some(variable), None) = (variables.next(), variables.next()) else {
        return None;
    };
    let mut bytes = OldMachineTerm::constant(0);
    for summand in summands.iter().filter(|summand| loaded(summand).is_none()) {
        bytes = bitvector32_add(bytes, pointer_offset_bytes(summand)?);
    }
    Some((
        crate::kernel::registered_load_for_variable(&variable)?.1,
        bytes,
    ))
}

/// The struct a pointer field at `address` points at, by name: a pointer
/// field of the struct a parameter points at, or of a struct reached
/// through such a field. Display only.
fn pointee_struct_at(address: &Address, parameter_binding: ParameterBinding<'_>) -> Option<String> {
    pointee_struct_at_depth(address, parameter_binding, 0)
}

fn pointee_struct_at_depth(
    address: &Address,
    parameter_binding: ParameterBinding<'_>,
    depth: usize,
) -> Option<String> {
    if depth > MAX_POINTER_CHAIN {
        return None;
    }
    let field_at = |layout: &crate::languages::interface::RecordLayout, offset: u64| {
        let mut pointers = layout.fields().iter().filter(|(_, field)| {
            field.offset().bytes().map(u64::from) == Some(offset)
                && field.interface_type().is_pointer()
        });
        match (pointers.next(), pointers.next()) {
            (Some((_, field)), None) => field.struct_name().map(str::to_string),
            _ => None,
        }
    };
    for (parameter, argument) in parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
    {
        let Some(base) = argument.pointer_literal() else {
            continue;
        };
        if parameter.is_struct_value() || parameter.is_reference() {
            continue;
        }
        let Some(layout) = parameter
            .pointee_struct_layout()
            .or_else(|| parameter.struct_layout())
        else {
            continue;
        };
        if let Some(offset) = diagnostic_pointer_element_index_from_base(address, base.address(), 1)
            .and_then(|offset| offset.as_const())
        {
            return field_at(layout, u64::from(offset));
        }
    }
    let (outer, offset) = loaded_pointer_base(address)?;
    let name = pointee_struct_at_depth(&outer, parameter_binding, depth + 1)?;
    field_at(&object_fields::ambient_struct_layout(&name)?, offset)
}

/// How many pointer fields a place spelling follows from a parameter.
const MAX_POINTER_CHAIN: usize = 8;

/// A range past a pointer some load read, spelled from the place the load
/// read: `o->b->data[2]` or `o->b->data[i]`. A pointer to a struct is left
/// to the struct spelling. Display only.
fn describe_loaded_pointer_range(
    range: &MemoryRange,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    if range.kind() != crate::kernel::RangeIndexKind::Int32 {
        return None;
    }
    // One element at a wide index past a loaded pointer: `s->data[s->len]`.
    if let Some(read) = range.base().as_loaded_value()
        && let OffsetView::Int64Scaled {
            index: value,
            byte_width,
            ..
        } = read.displacement.view()
        && byte_width == i64::from(range.element_width())
        && range.constant_start() == Some(0)
        && range.constant_end() == Some(1)
        && pointee_struct_at(&read.defining_address, parameter_binding).is_none()
    {
        let name = describe_pointer_load_at(&read.defining_address, parameter_binding);
        return is_place_spelling(&name).then(|| {
            format!(
                "{name}[{}]",
                describe_machine_operand(value.operand_view_preserving_casts(), parameter_binding)
            )
        });
    }
    let (address, bytes) = loaded_pointer_split(range.base())?;
    if pointee_struct_at(&address, parameter_binding).is_some() {
        return None;
    }
    let shift = exact_quotient(&bytes, range.element_width())?;
    let name = describe_pointer_load_at(&address, parameter_binding);
    if !is_place_spelling(&name) {
        return None;
    }
    let start = bitvector32_add(shift.clone(), range.start().clone());
    let end = bitvector32_add(shift, range.end().clone());
    if is_one_element(&start, &end) {
        return Some(format!(
            "{name}[{}]",
            describe_bitvector_with_context(&start, parameter_binding)
        ));
    }
    Some(format!(
        "{name}[{}..{}]",
        describe_bitvector_with_context(&start, parameter_binding),
        describe_bitvector_with_context(&end, parameter_binding)
    ))
}

/// The object whose address `rendered` spells, when it is `&name`.
pub(super) fn object_at_address(rendered: &str) -> Option<&str> {
    rendered
        .strip_prefix('&')
        .filter(|name| !name.is_empty() && name.chars().all(|c| c.is_alphanumeric() || c == '_'))
}

fn indexed_local_address(base: &ProgramExpression) -> bool {
    // An indexed read through a C local's address can lower differently
    // from a read of the bare local. Keep the explicit place in source.
    !rust_spelling()
        && matches!(base, ProgramExpression::AddressOf(object)
            if matches!(object.as_ref(), ProgramExpression::Variable(name)
                if name.local_id().is_some_and(|local| !local.is_parameter())))
}

/// The place a reference names, when `base` is that reference's carrier
/// address. The source writes the place by the reference's own name.
fn reference_referent_place(base: &SyntaxTerm) -> Option<String> {
    let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(carrier)) = base else {
        return None;
    };
    let referent = carrier.reference_referent()?;
    Some(describe_program_expression(&ProgramExpression::Variable(
        referent.clone(),
    )))
}

fn describe_indexed_place(base: &str, index: &str, explicit_local: bool) -> String {
    if !explicit_local
        && index == "0"
        && let Some(object) = object_at_address(base)
    {
        return object.to_string();
    }
    // An element of a Rust slice reads through the slice's data pointer.
    let base = base.strip_suffix(".as_ptr()").unwrap_or(base);
    describe_indexed_pointer(base, index)
}

fn describe_indexed_pointer(base: &str, index: &str) -> String {
    if base.starts_with(['&', '*', '-', '!', '~']) {
        format!("({base})[{index}]")
    } else {
        format!("{base}[{index}]")
    }
}

/// A field of the struct `base` points at: `c.field` through an object's
/// address, `p->field` through a pointer.
pub(super) fn describe_field_place(base: &str, field: &str) -> String {
    // A field access binds tighter than a prefix operator: `&s->f` is the
    // address of `s->f`. A base written with one, such as the address of a
    // static object `&"file.c"::static(0)`, is parenthesized.
    let parenthesized;
    let base = if object_at_address(base).is_none() && base.starts_with(['&', '*', '-', '!']) {
        parenthesized = format!("({base})");
        parenthesized.as_str()
    } else {
        base
    };
    match object_at_address(base) {
        Some(object) => format!("{object}.{field}"),
        // Rust writes a field through a reference with `.`, and a tuple
        // field, which the importer names `_0`, by its position.
        None if rust_spelling() => {
            let field = field
                .strip_prefix('_')
                .filter(|position| {
                    !position.is_empty() && position.bytes().all(|byte| byte.is_ascii_digit())
                })
                .unwrap_or(field);
            format!("{base}.{field}")
        }
        None => format!("{base}->{field}"),
    }
}

/// The whole object `base` points at: the object itself through its
/// address, `*p` through a pointer.
pub(super) fn describe_pointee_place(base: &str) -> String {
    match object_at_address(base) {
        Some(object) => object.to_string(),
        None => format!("*{base}"),
    }
}

/// A state of `expression`. `result` exists only once the function
/// returns, so a state before the return cannot spell it; it has one
/// value along a path, though, so the state is written around the parts
/// of a C fragment that do not mention it and `result` stays outside, as in
/// `(result as uint64) + at(function.entry, node->word & 1)`.
fn describe_program_point_expression(
    selector: Option<&ProgramPointSelector>,
    expression: &SyntaxTerm,
) -> String {
    let wrap = |text: String| match selector {
        None => format!("old({text})"),
        Some(selector) => format!("at({}, {text})", describe_program_point_selector(selector)),
    };
    if crate::surface::program_point_can_name_result(selector) {
        return wrap(describe_contract_expression(expression));
    }
    describe_contract_state(expression, &wrap)
}

fn describe_contract_state(expression: &SyntaxTerm, wrap: &dyn Fn(String) -> String) -> String {
    let mut names = BTreeSet::new();
    crate::surface::collect_current_contract_expression_variables(expression, &mut names);
    if !names.contains("result") {
        return wrap(describe_contract_expression(expression));
    }
    // A constant operand split off from `result` reads no state either.
    let operand = |operand: &SyntaxTerm| match operand {
        SyntaxTerm::IntegerLiteral(_)
        | SyntaxTerm::ProgramExpression(ProgramExpression::Value(_)) => {
            describe_contract_expression(operand)
        }
        operand => describe_contract_state(operand, wrap),
    };
    let binary =
        |left, operator, right| format!("({} {operator} {})", operand(left), operand(right));
    match expression {
        SyntaxTerm::ProgramExpression(expression) => describe_c_state(expression, wrap),
        // `result` and a scalar cast of it read no state.
        SyntaxTerm::Binding(_) => describe_contract_expression(expression),
        SyntaxTerm::CUnary { operand, op }
            if matches!(operand.as_ref(), SyntaxTerm::Binding(_))
                && matches!(
                    op,
                    CUnaryOp::Cast(CastShape {
                        pointee_struct: None,
                        ..
                    })
                ) =>
        {
            describe_contract_expression(expression)
        }
        SyntaxTerm::Add(left, right) => binary(left, "+", right),
        SyntaxTerm::Subtract(left, right) => binary(left, "-", right),
        SyntaxTerm::Multiply(left, right) => binary(left, "*", right),
        SyntaxTerm::BitwiseAnd(left, right) => binary(left, "&", right),
        SyntaxTerm::BitwiseOr(left, right) => binary(left, "|", right),
        SyntaxTerm::BitwiseXor(left, right) => binary(left, "^", right),
        // Any other shape keeps its state whole; the parser then names
        // the state that cannot hold `result`.
        expression => wrap(describe_contract_expression(expression)),
    }
}

fn describe_c_state(expression: &ProgramExpression, wrap: &dyn Fn(String) -> String) -> String {
    let mut names = BTreeSet::new();
    crate::surface::collect_program_expression_variables(expression, &mut names);
    if !names.contains("result") {
        return wrap(describe_program_expression(expression));
    }
    let operand = |operand: &ProgramExpression| match operand {
        ProgramExpression::Value(_) => describe_program_expression(operand),
        operand => describe_c_state(operand, wrap),
    };
    let binary =
        |left, operator, right| format!("({} {operator} {})", operand(left), operand(right));
    match expression {
        // `result` and a scalar cast of it read no state.
        ProgramExpression::Variable(_) => describe_program_expression(expression),
        ProgramExpression::Cast {
            expression: inner,
            pointee_struct: None,
            ..
        } if matches!(inner.as_ref(), ProgramExpression::Variable(_)) => {
            describe_program_expression(expression)
        }
        ProgramExpression::Add(left, right) => binary(left, "+", right),
        ProgramExpression::Subtract(left, right) => binary(left, "-", right),
        ProgramExpression::Multiply(left, right) => binary(left, "*", right),
        ProgramExpression::BitwiseAnd(left, right) => binary(left, "&", right),
        ProgramExpression::BitwiseOr(left, right) => binary(left, "|", right),
        ProgramExpression::BitwiseXor(left, right) => binary(left, "^", right),
        ProgramExpression::Equal(left, right) => binary(left, "==", right),
        ProgramExpression::NotEqual(left, right) => binary(left, "!=", right),
        // Any other shape keeps its state whole; the parser then names
        // the state that cannot hold `result`.
        expression => wrap(describe_program_expression(expression)),
    }
}

pub(super) fn describe_binary_program_expression(
    left: &ProgramExpression,
    operator: &str,
    right: &ProgramExpression,
) -> String {
    format!(
        "({} {operator} {})",
        describe_program_expression(left),
        describe_program_expression(right)
    )
}

/// How much of one statement's own C spelling a diagnostic may carry.
const MAX_STATEMENT_HEAD_BYTES: usize = 512;

/// Names a statement the way its C reads, without its body.
///
/// `Debug` on a statement is an implementation dump: a `While` node carries
/// its whole body, every lowered invariant and effect check, every resource
/// spec, and the states inside them, so its size has no relation to what
/// the reader of a refusal needs. What a refusal needs is which statement the
/// cursor is on, and for a loop or a branch, the guard that produced the
/// successors it is complaining about.
pub(super) fn describe_execution_statement_head(statement: &ProgramStatement) -> String {
    let head = match statement {
        ProgramStatement::Skip => ";".to_string(),
        ProgramStatement::Break => "break;".to_string(),
        ProgramStatement::Continue => "continue;".to_string(),
        ProgramStatement::Goto { target, .. } => format!("goto target({});", target.0),
        ProgramStatement::EndAutomaticLifetimes { .. } => "automatic lifetime end".to_string(),

        ProgramStatement::Declare { name, .. } => format!("declaration of `{name}`"),
        ProgramStatement::DeclareAggregate { name, .. } => {
            format!("aggregate declaration of `{name}`")
        }
        ProgramStatement::CopyAggregate { target, source, .. }
        | ProgramStatement::InitializeScalarArray { target, source, .. } => format!(
            "{} = {};",
            describe_program_expression(target),
            describe_program_expression(source)
        ),
        ProgramStatement::Assign {
            name, expression, ..
        } => {
            format!("{name} = {};", describe_program_expression(expression))
        }
        ProgramStatement::CallConstruct {
            target,
            function_name,
            arguments,
        } => {
            let call = format!(
                "{}({});",
                describe_called_function(function_name),
                describe_program_expression_list(arguments)
            );
            format!("{target} = {call}")
        }
        ProgramStatement::Call {
            reference_binding: Some(binding),
            ..
        } => binding.contract.to_string(),
        ProgramStatement::Call {
            function_name,
            arguments,
            ..
        }
        | ProgramStatement::CallResult {
            function_name,
            arguments,
            ..
        } => format!(
            "{}({});",
            describe_called_function(function_name),
            describe_program_expression_list(arguments)
        ),
        ProgramStatement::CreateClosure { closure, .. } => {
            format!(
                "create closure at {}",
                crate::languages::display_source_names(closure)
            )
        }
        ProgramStatement::BuiltinConstantP { .. } => "__builtin_constant_p(…);".into(),
        ProgramStatement::HeapAllocate {
            target,
            bytes,
            zeroed,
            ends_program_on_failure,
            ..
        } => format!(
            "{target} = {}({});",
            if *ends_program_on_failure {
                "operator new"
            } else if *zeroed {
                "calloc"
            } else {
                "malloc"
            },
            describe_program_expression(bytes)
        ),
        ProgramStatement::HeapFree { pointer } => {
            format!("free({});", describe_program_expression(pointer))
        }
        ProgramStatement::StepValue { expression, .. } => {
            format!("value {};", describe_program_expression(expression))
        }
        ProgramStatement::Assert { condition, label } => format!(
            "assert{}({});",
            label
                .as_ref()
                .map(|label| format!(" {label}"))
                .unwrap_or_default(),
            describe_program_expression(condition)
        ),
        ProgramStatement::Seq(statements) => describe_execution_statement_head(statements.first()),
        ProgramStatement::Return(expression) => {
            format!("return {};", describe_program_expression(expression))
        }
        ProgramStatement::ThrowOpaque(payload_type) => {
            format!("throw opaque {}", payload_type.name())
        }
        ProgramStatement::Throw(expression) => {
            format!("throw {};", describe_program_expression(expression))
        }
        ProgramStatement::TryCatchInt32 { binding, .. } => {
            format!("try ... catch (int {binding})")
        }
        // The statement is its body; the cleanup is not source.
        ProgramStatement::UnwindCleanup { body, .. } => describe_execution_statement_head(body),
        ProgramStatement::Store { pointer, value } => format!(
            "*{} = {};",
            describe_program_expression(pointer),
            describe_program_expression(value)
        ),
        ProgramStatement::TypedStore { pointer, value, .. } => format!(
            "*{} = {};",
            describe_program_expression(pointer),
            describe_program_expression(value)
        ),
        ProgramStatement::Update {
            target,
            operator,
            operand,
        } => format!(
            "{} {}= {};",
            describe_program_expression(target),
            describe_c_update_operator(*operator),
            describe_program_expression(operand)
        ),
        ProgramStatement::If { condition, .. } => {
            format!("if ({})", describe_c_guard(condition))
        }
        ProgramStatement::LoopTest { condition, .. } => {
            format!("the loop's test ({})", describe_c_guard(condition))
        }
        ProgramStatement::Loop {
            test: loop_test, ..
        } => match loop_test.source_condition() {
            Some(condition) if loop_test.position == crate::kernel::LoopTestPosition::AfterBody => {
                format!("do ... while ({})", describe_c_guard(condition))
            }
            Some(condition) => format!("while ({})", describe_c_guard(condition)),
            None => "loop with test preparation".to_owned(),
        },
        ProgramStatement::Switch { expression, .. } => {
            format!("switch ({})", describe_c_guard(expression))
        }
    };
    truncate_utf8_with_suffix(&head, MAX_STATEMENT_HEAD_BYTES, "…")
}

/// The callee as the C names it: a function, or the function pointer a call
/// goes through as the source writes it.
pub(in crate::surface) fn describe_called_function(function_name: &str) -> &str {
    function_name
}

/// A guard already sits inside the parentheses the statement writes, so drop
/// the outermost pair the expression printer adds around a binary operator.
fn describe_c_guard(condition: &ProgramExpression) -> String {
    let rendered = describe_program_expression(condition);
    let Some(inner) = rendered
        .strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'))
    else {
        return rendered;
    };
    // Only strip a pair that really encloses the whole expression: `(a) + (b)`
    // starts and ends with a parenthesis without being parenthesized.
    let mut depth = 0usize;
    for character in inner.chars() {
        match character {
            '(' => depth += 1,
            ')' => match depth.checked_sub(1) {
                Some(next) => depth = next,
                None => return rendered,
            },
            _ => {}
        }
    }
    if depth == 0 {
        inner.to_string()
    } else {
        rendered
    }
}

fn describe_program_expression_list(expressions: &[ProgramExpression]) -> String {
    expressions
        .iter()
        .map(describe_program_expression)
        .collect::<Vec<_>>()
        .join(", ")
}

fn describe_c_update_operator(operator: UpdateOperator) -> &'static str {
    match operator {
        UpdateOperator::Add => "+",
        UpdateOperator::Subtract => "-",
        UpdateOperator::Multiply => "*",
        UpdateOperator::Divide => "/",
        UpdateOperator::Remainder => "%",
        UpdateOperator::ShiftLeft => "<<",
        UpdateOperator::ShiftRight => ">>",
        UpdateOperator::BitwiseAnd => "&",
        UpdateOperator::BitwiseOr => "|",
        UpdateOperator::BitwiseXor => "^",
    }
}

fn describe_untyped_array_field_read(base: &SyntaxTerm, index: &SyntaxTerm) -> Option<String> {
    // A registered library accessor already carries its element type and
    // is the source spelling used in both certificates and diagnostics.
    if describe_model_accessor(base).is_some() {
        return None;
    }
    let SyntaxTerm::Field {
        base,
        lowered:
            ProgramExpression::TypedLoad {
                pointer,
                value_type,
                volatile,
                pointee_constant,
                access_class: _,
                source,
            },
        ..
    } = base
    else {
        return None;
    };
    let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) = base.as_ref() else {
        return None;
    };
    // A member resolved against its base's declared layout is narrowed to
    // the member (`Subobject`) and is read as `b.items[i]`, which reparses.
    // Its base may be a struct object, whose lowered field pointer is the
    // object itself: a byte view would print the object's value, not its
    // address.
    if matches!(pointer.as_ref(), ProgramExpression::Subobject { .. }) {
        return None;
    }
    // A generated call argument can carry only a scalar pointer type. Its
    // captured field still knows the array type, but the printed field name
    // cannot recover that layout when the certificate is parsed again.
    if REFERENCE_CARRIERS.with(|scopes| {
        scopes
            .borrow()
            .iter()
            .rev()
            .any(|scope| matches!(scope.carriers.get(name), Some(PointeeShape::Struct { .. })))
    }) {
        return None;
    }
    let element_type = match value_type {
        ProgramType::Int8Array(_) => ProgramType::Int8,
        ProgramType::UInt8Array(_) => ProgramType::UInt8,
        ProgramType::Int16Array(_) => ProgramType::Int16,
        ProgramType::UInt16Array(_) => ProgramType::UInt16,
        ProgramType::Int32Array(_) => ProgramType::Int32,
        ProgramType::UInt32Array(_) => ProgramType::UInt32,
        ProgramType::Int64Array(_) => ProgramType::Int64,
        ProgramType::UInt64Array(_) => ProgramType::UInt64,
        ProgramType::Int128Array(_) => ProgramType::Int128,
        ProgramType::UInt128Array(_) => ProgramType::UInt128,
        _ => return None,
    };
    let index = crate::surface::lowering::contract_expression_as_program_expression(index)?;
    let pointer = ProgramExpression::Add(
        Box::new(ProgramExpression::Cast {
            expression: pointer.clone(),
            target_type: ProgramType::UInt8Pointer,
            integer_mode: crate::kernel::IntegerCastMode::CConversion,
            pointee_struct: None,
            pointee_struct_size: None,
            pointee_volatile: *volatile,
            pointee_constant: *pointee_constant,
            explicit_qualification: true,
        }),
        Box::new(ProgramExpression::Multiply(
            Box::new(index),
            Box::new(crate::kernel::program_expression::int32_literal(
                element_type.byte_width(),
            )),
        )),
    );
    Some(describe_program_expression(&ProgramExpression::TypedLoad {
        pointer: Box::new(pointer),
        value_type: element_type,
        volatile: *volatile,
        pointee_constant: *pointee_constant,
        access_class: None,
        source: source.clone(),
    }))
}

// Preserve a parseable, shallow spelling for concrete lists that would
// otherwise print one level of nested constructors per byte.
fn describe_byte_list(mut expression: &SyntaxTerm) -> Option<String> {
    let mut bytes = Vec::new();
    while let SyntaxTerm::AlgebraicConstructor {
        algebraic_type,
        variant,
        arguments,
    } = expression
    {
        if algebraic_type.rigid
            || algebraic_type.name != "List"
            || algebraic_type.arguments != [ClickType::Program(InterfaceType::UInt8)]
        {
            return None;
        }
        match (variant.as_str(), arguments.as_slice()) {
            ("Nil", []) => {
                return (!bytes.is_empty()).then(|| crate::source::click_byte_string(&bytes));
            }
            ("Cons", [head, tail]) if bytes.len() < crate::source::BYTE_STRING_MAX_BYTES => {
                let crate::kernel::WrittenMachineLeaf::Literal(MachineIntegerType::UInt8, bits) =
                    head.machine_word(MachineIntegerType::UInt8)?
                        .written_leaf()?
                else {
                    return None;
                };
                bytes.push(u8::try_from(bits).ok()?);
                expression = tail;
            }
            _ => return None,
        }
    }
    None
}

pub(super) fn describe_contract_expression(expression: &SyntaxTerm) -> String {
    describe_contract_expression_grouping_casts(expression, true)
}

fn describe_contract_expression_grouping_casts(
    expression: &SyntaxTerm,
    group_cast: bool,
) -> String {
    if matches!(
        expression,
        SyntaxTerm::Add(_, _) | SyntaxTerm::Subtract(_, _)
    ) {
        return describe_additive_contract_expression(expression);
    }
    match expression {
        SyntaxTerm::IntegerContext(value) => {
            format!("({} : Integer)", describe_contract_expression(value))
        }
        SyntaxTerm::Proposition(proposition) => {
            format!(
                "prop {{ {} }}",
                printing::source_click_proposition(proposition)
            )
        }
        SyntaxTerm::Resource(subject) => describe_resource_subject(subject),
        SyntaxTerm::RegionAllocation(region) => {
            format!("{}.allocation", describe_code_region_ref(region))
        }
        SyntaxTerm::RegionResult(region) => {
            format!("{}.result", describe_code_region_ref(region))
        }
        SyntaxTerm::RegionParameter { region, name } => {
            format!("{}.parameter({name})", describe_code_region_ref(region))
        }
        SyntaxTerm::Lambda {
            parameters,
            result,
            body,
        } => format!(
            "(|{}| -> {} {{ {} }})",
            parameters
                .iter()
                .map(|(name, ty)| format!("{name}: {}", validation::describe_click_type(ty)))
                .collect::<Vec<_>>()
                .join(", "),
            validation::describe_click_type(result),
            match body.as_ref() {
                SyntaxTerm::Proposition(proposition) =>
                    printing::source_click_proposition(proposition),
                body => describe_contract_expression(body),
            }
        ),
        SyntaxTerm::Apply {
            function,
            arguments,
        } => format!(
            "({})({})",
            describe_contract_expression(function),
            arguments
                .iter()
                .map(describe_contract_expression)
                .collect::<Vec<_>>()
                .join(", ")
        ),

        SyntaxTerm::IntegerLiteral(value) => value.clone(),
        SyntaxTerm::ResourceField(access) => {
            if let crate::surface::PointScope::Shadowed(depth) = access.point_scope {
                return format!("shadowed({depth}, {}).{}", access.owner, access.field);
            }
            // A body names its own fields bare.
            let mut parts = Vec::new();
            if access.identity != crate::kernel::InstanceRef::Body {
                parts.push(access.owner.as_str());
            }
            parts.extend(access.children.iter().map(String::as_str));
            parts.push(access.field.as_str());
            parts.join(".")
        }
        SyntaxTerm::AlgebraicConstructor {
            algebraic_type,
            variant,
            arguments,
        } => {
            if let Some(literal) = describe_byte_list(expression) {
                return literal;
            }
            if crate::surface::tuples::arity(variant).is_some() {
                return crate::surface::tuples::spell(
                    &arguments
                        .iter()
                        .map(describe_contract_expression)
                        .collect::<Vec<_>>(),
                );
            }
            // A struct's value, `*p` or a literal of its fields.
            if algebraic_type.name() == variant
                && algebraic_type.arguments().is_empty()
                && let Some(spelled) = crate::surface::struct_values::spell(
                    variant,
                    &arguments
                        .iter()
                        .map(describe_contract_expression)
                        .collect::<Vec<_>>(),
                )
            {
                return spelled;
            }
            let type_arguments = if algebraic_type.arguments.is_empty() {
                String::new()
            } else {
                format!(
                    "<{}>",
                    algebraic_type
                        .arguments
                        .iter()
                        .map(describe_click_type)
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            };
            let arguments = arguments
                .iter()
                .map(describe_contract_expression)
                .collect::<Vec<_>>();
            format!(
                "{}{type_arguments}::{variant}({})",
                algebraic_type.name,
                arguments.join(", ")
            )
        }
        SyntaxTerm::AlgebraicVariable { name, .. } => name.to_string(),
        SyntaxTerm::Binding(name) => name.clone(),
        SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
            let scrutinee = describe_contract_expression(scrutinee);
            if let Some(index) = crate::surface::tuples::projected_index(arms) {
                return crate::surface::tuples::spell_projection(&scrutinee, index);
            }
            let arms = arms
                .iter()
                .map(|arm| {
                    let bindings = arm
                        .bindings
                        .iter()
                        .map(ToString::to_string)
                        .collect::<Vec<_>>();
                    let pattern = if crate::surface::tuples::arity(&arm.type_name).is_some() {
                        crate::surface::tuples::spell(&bindings)
                    } else {
                        format!(
                            "{}::{}({})",
                            arm.type_name,
                            arm.variant,
                            bindings.join(", ")
                        )
                    };
                    format!("{pattern} => {}", describe_contract_expression(&arm.body))
                })
                .collect::<Vec<_>>();
            format!("match {scrutinee} {{ {} }}", arms.join(", "))
        }
        SyntaxTerm::SequenceLiteral(elements) => format!(
            "[{}]",
            elements
                .iter()
                .map(describe_contract_expression)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        SyntaxTerm::SequenceConcat(left, right) => {
            let left = describe_contract_expression(left);
            let right_text = describe_contract_expression(right);
            if matches!(right.as_ref(), SyntaxTerm::SequenceConcat(..)) {
                format!("{left} ++ ({right_text})")
            } else {
                format!("{left} ++ {right_text}")
            }
        }
        SyntaxTerm::QualifiedC { name, .. } => name.clone(),
        SyntaxTerm::MemoryLoad {
            pointer,
            value_type,
            volatile,
            pointee_constant,
        } => format!(
            "load<{}>({})",
            typed_load_type_argument(*value_type, *volatile, *pointee_constant),
            describe_contract_expression(pointer)
        ),
        SyntaxTerm::CUnary { operand, op } => {
            let operand = describe_contract_expression(operand);
            match op {
                CUnaryOp::FunctionAddress { .. } => format!("&{operand}"),
                CUnaryOp::Cast(CastShape {
                    target_type: ProgramType::VoidPointer,
                    integer_mode: crate::kernel::IntegerCastMode::PointerCoercion,
                    ..
                }) => {
                    // The name is only in scope in the body of the binding.
                    format!("(let pointer: void* = {operand}; pointer)")
                }
                CUnaryOp::Cast(CastShape {
                    target_type: ProgramType::UInt64,
                    integer_mode: crate::kernel::IntegerCastMode::Standard,
                    pointee_struct: None,
                    ..
                }) => format!("address({operand})"),
                CUnaryOp::Cast(CastShape {
                    target_type,
                    pointee_struct,
                    pointee_constant,
                    pointee_volatile,
                    ..
                }) => {
                    let cast = if pointee_struct.is_none()
                        && rust_spelling()
                        && let Some(spelling) = rust_scalar_spelling(target_type)
                    {
                        format!("{operand} as {spelling}")
                    } else {
                        let spelling = pointee_struct
                            .as_ref()
                            .map(|name| format!("struct {name} *"))
                            .unwrap_or_else(|| {
                                qualified_native_pointer_spelling(
                                    crate::kernel::program_type_spelling(*target_type),
                                    *pointee_constant,
                                    *pointee_volatile,
                                )
                            });
                        click_cast(&operand, &spelling)
                    };
                    if group_cast {
                        format!("({cast})")
                    } else {
                        cast
                    }
                }
                CUnaryOp::PointerOffsetBytes(bytes) => {
                    describe_pointer_offset_bytes(&operand, *bytes)
                }
                CUnaryOp::TypedLoad(TypedLoadShape {
                    value_type,
                    volatile,
                    pointee_constant,
                    ..
                }) => format!(
                    "load<{}>({operand})",
                    typed_load_type_argument(*value_type, *volatile, *pointee_constant)
                ),
                CUnaryOp::Load => format!("*({operand})"),
                CUnaryOp::AddressOf { .. } | CUnaryOp::Subobject { .. } => {
                    format!("&({operand})")
                }
                CUnaryOp::CheckedObjectAddress => {
                    unreachable!("the parser builds no checked object address over Surface syntax")
                }
            }
        }
        // A pointer address must retain its specification spelling: a scalar
        // cast is parsed as a C conversion and loses the address operand that
        // keeps tagged-word arithmetic native under Integer arithmetic.
        SyntaxTerm::ProgramExpression(ProgramExpression::Cast {
            expression,
            target_type: ProgramType::UInt64,
            integer_mode: crate::kernel::IntegerCastMode::Standard,
            pointee_struct: None,
            ..
        }) => format!("address({})", describe_program_expression(expression)),
        SyntaxTerm::ProgramExpression(expression) => describe_program_expression(expression),
        SyntaxTerm::Field { .. } if let Some(accessor) = describe_model_accessor(expression) => {
            accessor
        }
        // A call's aggregate argument copy or expression result is an object:
        // its fields are read with `.`, as Rust and C struct values write them.
        SyntaxTerm::Field { base, field, .. }
            if matches!(
                base.as_ref(),
                SyntaxTerm::RegionParameter { .. } | SyntaxTerm::RegionResult(_)
            ) =>
        {
            let field = field
                .strip_prefix('_')
                .filter(|position| {
                    !position.is_empty() && position.bytes().all(|byte| byte.is_ascii_digit())
                })
                .unwrap_or(field);
            format!("{}.{field}", describe_contract_expression(base))
        }
        SyntaxTerm::Field { base, field, .. } => match base.as_ref() {
            // A static struct's declaration reference names the object, so
            // its fields are read with `.`, as `"file.c"::static(0).field`.
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(binding))
                if binding
                    .static_id()
                    .and_then(|id| id.metadata())
                    .is_some_and(|metadata| {
                        metadata.aggregate && metadata.array_shape.is_none()
                    }) =>
            {
                format!("{}.{field}", describe_contract_expression(base))
            }
            // A member of an embedded struct member is reached with `.`:
            // the inner member is an object, which lowers to its address
            // rather than to a load of a pointer.
            SyntaxTerm::Field { lowered, .. }
                if !matches!(lowered, ProgramExpression::TypedLoad { .. }) =>
            {
                format!("{}.{field}", describe_contract_expression(base))
            }
            _ => describe_field_place(
                &input_struct_pointer_place(base)
                    .unwrap_or_else(|| describe_contract_expression(base)),
                field,
            ),
        },
        SyntaxTerm::ProgramBinding(name) => format!("program::{name}"),
        SyntaxTerm::ResourceWildcard => "_".to_string(),
        SyntaxTerm::ResourceCount(resource) => {
            // Population patterns name the resource, not the permission of
            // the observation that supplied it. `count(view r(...))` is not
            // syntax, and count lowering ignores that access annotation.
            match resource.as_ref() {
                ResourceClause::Declared {
                    name, arguments, ..
                } => format!(
                    "count({name}({}))",
                    arguments
                        .iter()
                        .map(describe_contract_expression)
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                _ => format!("count({})", describe_resource_clause(resource)),
            }
        }
        SyntaxTerm::Old(expression) => describe_program_point_expression(None, expression),
        SyntaxTerm::At {
            selector,
            expression,
        } => describe_program_point_expression(Some(selector), expression),
        SyntaxTerm::Exact(place) => {
            format!("exact({})", describe_contract_expression(place))
        }
        SyntaxTerm::Negate(expression) => {
            format!("-{}", describe_contract_expression(expression))
        }
        SyntaxTerm::Add(_, _) | SyntaxTerm::Subtract(_, _) => {
            unreachable!("addition and subtraction are rendered iteratively above")
        }
        SyntaxTerm::Multiply(left, right) => describe_binary_contract_expression(left, "*", right),
        SyntaxTerm::Divide(left, right) => describe_binary_contract_expression(left, "/", right),
        SyntaxTerm::Remainder(left, right) => describe_binary_contract_expression(left, "%", right),
        SyntaxTerm::ShiftLeft(left, right) => {
            describe_binary_contract_expression(left, "<<", right)
        }
        SyntaxTerm::RustShiftLeft(left, right) => {
            describe_binary_contract_expression(left, "<<", right)
        }
        SyntaxTerm::ShiftRight(left, right) => {
            describe_binary_contract_expression(left, ">>", right)
        }
        SyntaxTerm::RustShiftRight(left, right) => {
            describe_binary_contract_expression(left, ">>", right)
        }
        SyntaxTerm::BitwiseAnd(left, right) => {
            describe_binary_contract_expression(left, "&", right)
        }
        SyntaxTerm::BitwiseOr(left, right) => describe_binary_contract_expression(left, "|", right),
        SyntaxTerm::BitwiseXor(left, right) => {
            describe_binary_contract_expression(left, "^", right)
        }
        SyntaxTerm::BitwiseNot(expression) => {
            format!("~{}", describe_contract_expression(expression))
        }
        // Qualified C array indices have already been flattened by the
        // parser. Offset the decayed pointer explicitly so reparsing does
        // not interpret this as an incomplete multidimensional subscript.
        SyntaxTerm::Index(base, index)
            if matches!(base.as_ref(), SyntaxTerm::QualifiedC { .. }) =>
        {
            format!(
                "({} + {})[0]",
                describe_contract_expression(base),
                describe_contract_expression(index)
            )
        }
        SyntaxTerm::Index(base, index)
            if let Some(read) = describe_untyped_array_field_read(base, index) =>
        {
            read
        }
        SyntaxTerm::Index(base, index) => {
            let index = describe_contract_expression(index);
            if index == "0"
                && let SyntaxTerm::ProgramExpression(ProgramExpression::CheckedObjectAddress(
                    object,
                )) = base.as_ref()
            {
                return describe_program_expression(object);
            }
            let explicit_local = matches!(base.as_ref(), SyntaxTerm::ProgramExpression(base)
                if indexed_local_address(base));
            let base = describe_contract_expression(base);
            describe_indexed_place(&base, &index, explicit_local)
        }
        SyntaxTerm::ArrayIndex { base, indexes, .. } => format!(
            "{}{}",
            describe_contract_expression(base),
            indexes
                .iter()
                .map(|index| format!("[{}]", describe_contract_expression(index)))
                .collect::<String>()
        ),
        SyntaxTerm::If {
            condition,
            then_branch,
            else_branch,
        } => format!(
            // This describer also prints expanded proof text, so a
            // conditional must come back as the syntax that wrote it. The
            // parentheses are what let the result sit where a term is
            // expected, as in `result == (if c { a } else { b })`.
            "(if {} {{ {} }} else {{ {} }})",
            printing::source_click_proposition(condition),
            describe_contract_expression(then_branch),
            describe_contract_expression(else_branch)
        ),
        SyntaxTerm::RangeFold {
            start,
            end,
            initial,
            ..
        } if let Some(step) = lambdas::range_fold_step(expression) => format!(
            "({}..{}).fold({}, {})",
            describe_contract_expression(start),
            describe_contract_expression(end),
            describe_contract_expression(initial),
            describe_contract_expression(step),
        ),
        SyntaxTerm::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } => format!(
            "({}..{}).fold({}, |{accumulator}, {item}| {{ {} }})",
            describe_contract_expression(start),
            describe_contract_expression(end),
            describe_contract_expression(initial),
            describe_contract_expression(body)
        ),
        SyntaxTerm::Let {
            click_type: Some(ClickType::Integer),
            ..
        } => {
            // Retain the type when printing checked evidence and flatten a
            // chain of lexical aliases into one parenthesized expression.
            let mut output = String::from("(");
            let mut body = expression;
            while let SyntaxTerm::Let {
                name,
                click_type: Some(ClickType::Integer),
                value,
                body: next,
            } = body
            {
                output.push_str(&format!(
                    "let {name}: Integer = {}; ",
                    describe_let_value(value)
                ));
                body = next;
            }
            output.push_str(&describe_let_value(body));
            output.push(')');
            output
        }
        // A machine-typed `let` keeps its annotation: the type is the
        // expected type of its value's arithmetic.
        SyntaxTerm::Let {
            name,
            click_type: Some(click_type),
            value,
            body,
        } => format!(
            "(let {name}: {} = {}; {})",
            describe_let_type(click_type),
            describe_let_value(value),
            describe_let_value(body)
        ),
        SyntaxTerm::Let {
            name, value, body, ..
        } => format!(
            "(let {name} = {}; {})",
            describe_let_value(value),
            describe_let_value(body)
        ),
        SyntaxTerm::MethodCall {
            receiver,
            method,
            arguments,
        } => {
            let receiver = describe_contract_expression(receiver);
            let receiver = if receiver.contains(' ') {
                format!("({receiver})")
            } else {
                receiver
            };
            let arguments = arguments
                .iter()
                .map(describe_contract_expression)
                .collect::<Vec<_>>();
            match (method.as_str(), arguments.as_slice()) {
                ("[]", [index]) => format!("{receiver}[{index}]"),
                ("[..]", []) => format!("{receiver}[..]"),
                ("[a..]", [start]) => format!("{receiver}[{start}..]"),
                ("[..b]", [end]) => format!("{receiver}[..{end}]"),
                ("[a..b]", [start, end]) => format!("{receiver}[{start}..{end}]"),
                _ => format!("{receiver}.{method}({})", arguments.join(", ")),
            }
        }
        SyntaxTerm::Call { name, arguments } => {
            let arguments = arguments
                .iter()
                .map(describe_contract_expression)
                .collect::<Vec<_>>();
            slice_call_spelling(name, &arguments)
                .unwrap_or_else(|| format!("{name}({})", arguments.join(", ")))
        }
    }
}

/// A cast binds more tightly than addition and subtraction. Its own operand
/// still needs grouping when it contains arithmetic, but grouping the cast
/// itself adds another level at every step of an unfolded recurrence.
fn describe_additive_operand(expression: &SyntaxTerm) -> String {
    describe_contract_expression_grouping_casts(expression, false)
}

fn describe_additive_contract_expression(expression: &SyntaxTerm) -> String {
    // The parser associates both operators to the left. Walk that spine and
    // keep each right operand grouped to preserve overflow and pointer arithmetic.
    let mut left = expression;
    let mut operations = Vec::new();
    loop {
        let (first, operator, right) = match left {
            SyntaxTerm::Add(first, right) => (first, " + ", right),
            SyntaxTerm::Subtract(first, right) => (first, " - ", right),
            _ => break,
        };
        operations.push((operator, right.as_ref()));
        left = first;
    }
    let mut output = format!("({}", describe_additive_operand(left));
    for (operator, right) in operations.into_iter().rev() {
        output.push_str(operator);
        output.push_str(&describe_additive_operand(right));
    }
    output.push(')');
    output
}

/// A `let` annotation as the file's language spells it.
fn describe_let_type(click_type: &ClickType) -> String {
    let name = describe_click_type(click_type);
    if !rust_spelling() {
        return name;
    }
    match name.as_str() {
        "int8" => "i8",
        "int16" => "i16",
        "int32" => "i32",
        "int64" => "i64",
        "uint8" => "u8",
        "uint16" => "u16",
        "uint32" => "u32",
        "uint64" => "u64",
        "int128" => "i128",
        "uint128" => "u128",
        other => other,
    }
    .to_string()
}

/// Keep long left-associated sums shallow without changing their grouping.
/// Right operands retain parentheses: explicit rewrites target exact terms.
fn describe_let_value(value: &SyntaxTerm) -> String {
    if !matches!(value, SyntaxTerm::Add(_, _)) {
        return describe_contract_expression(value);
    }
    let mut left = value;
    let mut rights = Vec::new();
    while let SyntaxTerm::Add(first, second) = left {
        rights.push(second.as_ref());
        left = first;
    }
    let mut output = describe_contract_expression(left);
    for right in rights.into_iter().rev() {
        output.push_str(" + ");
        output.push_str(&describe_contract_expression(right));
    }
    output
}

pub(super) fn describe_binary_contract_expression(
    left: &SyntaxTerm,
    operator: &str,
    right: &SyntaxTerm,
) -> String {
    format!(
        "({} {operator} {})",
        describe_contract_expression(left),
        describe_contract_expression(right)
    )
}

/// The `aligned(p, n)` sugar behind `address(p) & (n - 1) == 0`, so a
/// generated or expanded alignment fact renders in its source spelling.
pub(super) fn aligned_sugar(proposition: &SyntaxProposition) -> Option<(&ProgramExpression, u64)> {
    let SyntaxProposition::Comparison {
        left,
        operator: ComparisonOperator::Equal,
        right,
    } = proposition
    else {
        return None;
    };
    aligned_comparison_sugar(left, right)
}

/// The same sugar for an alignment fact read at one state, whose sides
/// are each qualified `at(S, address(p) & (n - 1)) == at(S, 0u64)`, as a
/// function-entry alignment fact is when it is cited after execution. It
/// renders as `at(S, aligned(p, n))`. The pointer-to-`uint64` conversion
/// inside has no cast spelling in Click (only `address(p)` or `aligned`),
/// so rendering the qualified sides expression by expression would emit an
/// unparseable `p as uint64`.
pub(super) fn program_point_aligned_sugar(
    proposition: &SyntaxProposition,
) -> Option<(&ProgramPointSelector, &ProgramExpression, u64)> {
    let SyntaxProposition::Comparison {
        left: SyntaxTerm::At {
            selector,
            expression: left,
        },
        operator: ComparisonOperator::Equal,
        right,
    } = proposition
    else {
        return None;
    };
    let right = match right {
        SyntaxTerm::At {
            selector: right_selector,
            expression,
        } if right_selector == selector => expression.as_ref(),
        SyntaxTerm::At { .. } => return None,
        right => right,
    };
    let (pointer, alignment) = aligned_comparison_sugar(left, right)?;
    Some((selector, pointer, alignment))
}

fn aligned_comparison_sugar<'a>(
    left: &'a SyntaxTerm,
    right: &SyntaxTerm,
) -> Option<(&'a ProgramExpression, u64)> {
    let SyntaxTerm::BitwiseAnd(address, mask) = left else {
        return None;
    };
    if right
        .machine_word(MachineIntegerType::UInt64)?
        .uint64_constant()
        != Some(0)
    {
        return None;
    }
    let SyntaxTerm::ProgramExpression(ProgramExpression::Cast {
        expression: pointer,
        target_type: ProgramType::UInt64,
        ..
    }) = address.as_ref()
    else {
        return None;
    };
    let alignment = mask
        .machine_word(MachineIntegerType::UInt64)?
        .uint64_constant()?
        .checked_add(1)?;
    alignment
        .is_power_of_two()
        .then_some((pointer.as_ref(), alignment))
}

pub(super) fn describe_click_proposition(proposition: &SyntaxProposition) -> String {
    printing::print_proposition(proposition, printing::PropositionSpelling::Diagnostic)
}

pub(super) fn describe_program_point_selector(selector: &ProgramPointSelector) -> String {
    match selector {
        ProgramPointSelector::ProgramPoint(point) => describe_program_point_ref(point),
    }
}

thread_local! {
    /// The source layout of the function whose proof is being checked, while
    /// a [`SourcePathSpellingScope`] is alive: a `region(N)` point prints as
    /// the path through the statements as written that names it.
    static SPELLING_LAYOUT: std::cell::RefCell<Option<crate::surface::lowering::SourceExecutionLayout>> =
        const { std::cell::RefCell::new(None) };
    /// The layout that spells step results while a [`StepResultSpellingScope`]
    /// is alive, without changing how points print.
    static STEP_RESULT_LAYOUT: std::cell::RefCell<Option<crate::surface::lowering::SourceExecutionLayout>> =
        const { std::cell::RefCell::new(None) };
}

/// Spells step results by a checked function's layout while alive, for a
/// certificate rendered after its check ended. Points keep the spelling the
/// certificate recorded.
pub(in crate::surface) struct StepResultSpellingScope(
    Option<crate::surface::lowering::SourceExecutionLayout>,
);

impl StepResultSpellingScope {
    pub(in crate::surface) fn enter(
        layout: &crate::surface::lowering::SourceExecutionLayout,
    ) -> Self {
        Self(STEP_RESULT_LAYOUT.with(|slot| slot.replace(Some(layout.clone()))))
    }
}

impl Drop for StepResultSpellingScope {
    fn drop(&mut self) {
        STEP_RESULT_LAYOUT.with(|slot| {
            slot.replace(self.0.take());
        });
    }
}

/// The source layout of the function whose proof is being checked, if any.
pub(in crate::surface) fn spelling_layout()
-> Option<crate::surface::lowering::SourceExecutionLayout> {
    SPELLING_LAYOUT.with(|slot| slot.borrow().clone())
}

/// Spells `region(N)` points by the statements as written while alive.
pub(in crate::surface) struct SourcePathSpellingScope(
    Option<crate::surface::lowering::SourceExecutionLayout>,
);

impl SourcePathSpellingScope {
    pub(in crate::surface) fn enter(
        layout: &crate::surface::lowering::SourceExecutionLayout,
    ) -> Self {
        Self(SPELLING_LAYOUT.with(|slot| slot.replace(Some(layout.clone()))))
    }
}

impl Drop for SourcePathSpellingScope {
    fn drop(&mut self) {
        SPELLING_LAYOUT.with(|slot| {
            slot.replace(self.0.take());
        });
    }
}

/// `point` as a proof writes it: a `region(N)` point by the path through the
/// statements as written that names it, when the function being checked has
/// one; see [`describe_program_point_ref_as_recorded`] for the recorded form.
pub(super) fn describe_program_point_ref(point: &ProgramPointRef) -> String {
    if let CodeRegionRef::Region(index) = point.region
        && let Some(steps) = SPELLING_LAYOUT.with(|slot| {
            slot.borrow()
                .as_ref()?
                .source_path_spelling(index, point.kind)
        })
    {
        return describe_program_point_ref_as_recorded(&ProgramPointRef {
            region: CodeRegionRef::Path(steps),
            kind: point.kind,
        });
    }
    describe_program_point_ref_as_recorded(point)
}

/// The statement at `region` as a proof names it: the path through the
/// statements as written (`statement(5)`) when the function being checked
/// has one, as [`describe_program_point_ref`] spells its points, and
/// `region(N)` otherwise. Both lower back to this statement.
pub(in crate::surface) fn describe_statement_region(region: usize) -> String {
    let point = ProgramPointRef {
        region: CodeRegionRef::Region(region),
        kind: ProgramPointKind::Entry,
    };
    if let Some(steps) = SPELLING_LAYOUT.with(|slot| {
        slot.borrow()
            .as_ref()?
            .source_path_spelling(region, point.kind)
    }) {
        return describe_code_region_ref(&CodeRegionRef::Path(steps));
    }
    describe_code_region_ref(&point.region)
}

/// `point` exactly as it is spelled, `region(N)` included.
pub(super) fn describe_program_point_ref_as_recorded(point: &ProgramPointRef) -> String {
    let kind = match point.kind {
        ProgramPointKind::Entry => "entry",
        ProgramPointKind::Exit => "exit",
        ProgramPointKind::Effect => "effect",
        ProgramPointKind::Head => "head",
    };
    format!("{}.{}", describe_code_region_ref(&point.region), kind)
}

pub(super) fn describe_execution_point(point: &ExecutionPoint) -> String {
    match point {
        ExecutionPoint::ProgramPoint(point) => describe_program_point_ref_as_recorded(point),
        ExecutionPoint::BackEdge(None) => "loop.back_edge".into(),
        ExecutionPoint::BackEdge(Some(index)) => format!("loop({index}).back_edge"),
    }
}

pub(super) fn describe_code_region_ref(region: &CodeRegionRef) -> String {
    match region {
        CodeRegionRef::Function => "function".to_string(),
        CodeRegionRef::Loop(index) => format!("loop({index})"),
        CodeRegionRef::Read(index) => format!("read({index})"),
        CodeRegionRef::Region(index) => format!("region({index})"),
        CodeRegionRef::Label(name) => name.clone(),
        CodeRegionRef::Assignment { local, occurrence } => {
            format!("assignment({local}, {occurrence})")
        }
        CodeRegionRef::Path(steps) => steps
            .iter()
            .map(|step| match step {
                SourcePathStep::Statement(index) => format!("statement({index})"),
                SourcePathStep::Loop(index) => format!("loop({index})"),
                SourcePathStep::Region(index) => format!("region({index})"),
                SourcePathStep::Call(function, index) => format!("call({function}, {index})"),
                SourcePathStep::AnyCall(index) => format!("call({index})"),
                SourcePathStep::ClosureArgument(index) => format!("argument({index})"),
                SourcePathStep::ClosureInitializer => "initializer".to_owned(),
                SourcePathStep::Binding { slot, release } => {
                    let slot = match slot {
                        crate::kernel::ReferenceBindingSlot::Receiver => "receiver".to_owned(),
                        crate::kernel::ReferenceBindingSlot::Argument(index) => {
                            format!("argument({index})")
                        }
                    };
                    let suffix = if *release { ".release" } else { "" };
                    format!("{slot}.binding{suffix}")
                }
                SourcePathStep::Test => "test()".to_string(),
                SourcePathStep::Assignment(local, index) => format!("assignment({local}, {index})"),
                SourcePathStep::Operator(kind, index) => {
                    format!("{}({index})", operator_step_name(*kind))
                }
                SourcePathStep::Read(index) => format!("read({index})"),
                SourcePathStep::ReadEvent(index) => format!("read_event({index})"),
            })
            .collect::<Vec<_>>()
            .join("."),
    }
}

/// A kernel variable no local, parameter, load, or model field names: a term
/// only the lowering has a name for. It reads `…`, never as the kernel's
/// variable id, which is an identity the reader cannot write
/// (`docs/internals/resource-tracker.md`). `CLICK_FULL_DIAGNOSTICS` keeps the
/// id for engine debugging.
fn lowering_only_variable(prefix: &str, id: u64) -> String {
    if std::env::var_os(FULL_DIAGNOSTICS_ENV).is_some() {
        format!("{prefix}{id}")
    } else {
        "…".to_string()
    }
}

pub(super) fn describe_bitvector(term: &OldMachineTerm) -> String {
    describe_bitvector_with_context(term, ParameterBinding::default())
}

fn describe_machine_cell(
    operand: MachineOperandView<'_>,
    binding: ParameterBinding<'_>,
) -> Option<String> {
    let (address, read) = if let Some((_, address, _)) = operand.written_read_parts() {
        (address, true)
    } else {
        (operand.integer_address()?.written().ok()?, false)
    };
    if let Some(name) =
        describe_matching_parameter(binding, |candidate| operand.same_written_cell(candidate))
    {
        return Some(name);
    }
    Some(if read {
        describe_load_at(address, binding)
    } else {
        format!(
            "({})",
            click_cast(&describe_pointer(address, binding), "uint64")
        )
    })
}

pub(super) fn describe_bitvector_with_context(
    term: &OldMachineTerm,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    describe_machine_operand(MachineOperandView::Old(term), parameter_binding)
}

fn describe_machine_operand(
    operand: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    if let Some(cell) = describe_machine_cell(operand, parameter_binding) {
        return cell;
    }
    if let Some((format, bits)) = operand.written_literal_bits() {
        return describe_written_machine_literal(format, bits);
    }
    if let Some(name) = describe_parameter_machine_operand(operand, parameter_binding) {
        return name;
    }
    if let Some(variable) = operand.variable() {
        return describe_machine_variable(*variable, parameter_binding);
    }
    if let Some((guard, [yes, no])) = operand.conditional_view() {
        return format!(
            "(if {} {{ {} }} else {{ {} }})",
            describe_condition_with_context(guard, parameter_binding),
            describe_machine_operand(yes, parameter_binding),
            describe_machine_operand(no, parameter_binding)
        );
    }
    if let Some((spelling, _, written_to, child)) = operand.cast() {
        let destination = spelling.legacy_formats().map_or(written_to, |(_, to)| to);
        return format!(
            "({})",
            click_cast(
                &describe_machine_operand(child, parameter_binding),
                &format!("{destination:?}").to_ascii_lowercase()
            )
        );
    }
    if let Some((destination, integer)) = operand.stored_integer_conversion() {
        return format!(
            "to_{}({})",
            format!("{destination:?}").to_ascii_lowercase(),
            describe_integer_term(&integer)
        );
    }
    if let Some((to, guard)) = operand.boolean_conversion() {
        let condition = describe_condition_with_context(guard.producer_view(), parameter_binding);
        return if to == MachineIntegerType::UInt8 {
            condition
        } else {
            format!(
                "({})",
                click_cast(
                    &format!("({condition})"),
                    &format!("{to:?}").to_ascii_lowercase()
                )
            )
        };
    }
    if let MachineOperandView::Shared(root) = operand
        && matches!(root.node(), crate::kernel::KernelTermNode::Match(_))
    {
        return "match <algebraic value> { ... }".to_string();
    }
    // A typed machine operation reads from its own operands; only the
    // shapes below that have no typed arm yet go through the export.
    if let MachineOperandView::Shared(root) = operand
        && let crate::kernel::KernelTermNode::MachineBinary {
            operator,
            arguments,
            ..
        } = root.node()
    {
        return format!(
            "({} {} {})",
            describe_machine_operand(MachineOperandView::Shared(&arguments[0]), parameter_binding),
            operator.program_symbol(),
            describe_machine_operand(MachineOperandView::Shared(&arguments[1]), parameter_binding)
        );
    }
    let written;
    let term = match operand {
        MachineOperandView::Old(term) => term,
        MachineOperandView::Shared(_) => {
            written = operand.written_predicate_operand();
            &written
        }
    };
    match term {
        OldMachineTerm::SharedLeaf(_) => format!("{term:?}"),
        OldMachineTerm::RetainedLiteral(leaf) => {
            let (format, bits) = leaf.literal_bits();
            describe_written_machine_literal(format, bits)
        }
        OldMachineTerm::RetainedVariable(variable) => {
            describe_machine_variable(*variable.variable(), parameter_binding)
        }
        crate::kernel::OldMachineTerm::RetainedUnary(unary)
            if unary.parts().0 == crate::kernel::MachineIntegerType::Int32 =>
        {
            let value = unary.written_child();
            format!(
                "~{}",
                describe_bitvector_with_context(value, parameter_binding)
            )
        }
        OldMachineTerm::FloatArithmetic(operation) if operation.operator().is_none() => {
            let (_, value) = operation.unary_spelling().expect("float negation");
            format!(
                "-{}",
                describe_bitvector_with_context(value, parameter_binding)
            )
        }
        OldMachineTerm::RetainedUnary(unary) => {
            let value = unary.written_child();
            format!(
                "~{}",
                describe_bitvector_with_context(value, parameter_binding)
            )
        }
        // A fold body is an arbitrary term over its own binders, so it has no
        // shorter source spelling; render it through the bounded proposition
        // printer rather than dumping the developer structure.
        OldMachineTerm::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } => {
            let _ = (accumulator, item);
            format!(
                "({}..{}).fold({}, |acc, k| {{ {} }})",
                describe_bitvector_with_context(start, parameter_binding),
                describe_bitvector_with_context(end, parameter_binding),
                describe_bitvector_with_context(initial, parameter_binding),
                describe_bitvector_with_context(body, parameter_binding)
            )
        }
        OldMachineTerm::PureFunctionApplication { name, arguments }
            if let Some(spelled) = crate::kernel::layout_term_spelling(name, arguments.len()) =>
        {
            crate::languages::display_source_names(&spelled).into_owned()
        }
        OldMachineTerm::PureFunctionApplication {
            name,
            arguments: values,
        } => format!(
            "{}({})",
            name,
            values
                .iter()
                .map(|argument| { describe_bitvector_with_context(argument, parameter_binding) })
                .collect::<Vec<_>>()
                .join(", ")
        ),
        OldMachineTerm::ClickFunctionApplication {
            name, arguments, ..
        } => crate::surface::proof_diagnostics::render::source_click_call(
            name,
            arguments,
            parameter_binding,
        ),
        OldMachineTerm::PureApplicationCount(application) => {
            crate::surface::proof_diagnostics::render::source_application_count(
                application,
                parameter_binding,
            )
        }
        OldMachineTerm::AlgebraicMatch { .. } => "match <algebraic value> { ... }".to_string(),
        OldMachineTerm::MemoryLoad(..) | OldMachineTerm::IntegerAddress(..) => {
            unreachable!("described from the cell above")
        }
        // A generic input can lend a written conversion even when its root has
        // no dedicated machine operator.
        OldMachineTerm::Cast { .. }
        | OldMachineTerm::If { .. }
        | OldMachineTerm::IntegerToMachine { .. }
        | OldMachineTerm::BoolCast { .. } => {
            describe_machine_operand(MachineOperandView::Old(term), parameter_binding)
        }
        term => {
            let (operator, left, right) = term
                .as_binary()
                .expect("every other variant has its own arm");
            describe_binary_bitvector_with_context(
                left,
                operator.program_symbol(),
                right,
                parameter_binding,
            )
        }
    }
}

fn describe_machine_variable(variable: Variable, binding: ParameterBinding<'_>) -> String {
    if crate::kernel::is_load_variable(&variable)
        && let Some((_, pointer)) = crate::kernel::registered_load_for_variable(&variable)
    {
        return describe_load_at(&pointer, binding);
    }
    binding
        .mints
        .and_then(|mints| mints.origin(variable))
        .and_then(crate::kernel::model_fields::ModelFieldOrigin::surface)
        .unwrap_or_else(|| lowering_only_variable("v", variable.0))
}

pub(super) fn describe_parameter_bitvector(
    term: &OldMachineTerm,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    describe_parameter_machine_operand(term.into(), parameter_binding)
}

pub(super) fn describe_parameter_machine_operand(
    term: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    // A constant is its literal. A local that happens to hold the same
    // value does not name it: `b->content[0u64..n]` is not
    // `b->content[skipped..n]`.
    if term.written_literal_bits().is_some() {
        return None;
    }
    let matches = |value: MachineOperandView<'_>| value.same_predicate_operand(term);
    // The naming index holds, in order, the arguments whose operand has this
    // term's scalar key: the only ones the scan below could accept.
    match parameter_binding.naming {
        Some(naming) => first_matching_parameter(naming.predicate_sources(term), matches),
        None => describe_matching_parameter(parameter_binding, matches),
    }
}

fn describe_matching_parameter(
    parameter_binding: ParameterBinding<'_>,
    matches: impl Fn(MachineOperandView<'_>) -> bool,
) -> Option<String> {
    first_matching_parameter(
        parameter_binding
            .parameters
            .iter()
            .zip(parameter_binding.arguments),
        matches,
    )
}

fn first_matching_parameter<'p>(
    candidates: impl Iterator<
        Item = (
            &'p crate::languages::interface::ImportedParameter,
            &'p ProgramExpression,
        ),
    >,
    matches: impl Fn(MachineOperandView<'_>) -> bool,
) -> Option<String> {
    for (parameter, argument) in candidates {
        if let ProgramExpression::Value(value) = argument
            && value.program_type() == parameter.interface_type().to_kernel_type()
            && let Some(format) = MachineIntegerType::from_program_type(value.program_type())
            && format.format().bits() <= 64
        {
            let numeric = value.retained().numeric_value();
            if let Some((_, word)) = numeric.value().written_machine()
                && matches(word.written_input_view())
            {
                return Some(parameter.name().to_owned());
            }
        }
    }
    None
}

pub(super) fn describe_binary_bitvector_with_context(
    left: &OldMachineTerm,
    operator: &str,
    right: &OldMachineTerm,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    format!(
        "({} {operator} {})",
        describe_bitvector_with_context(left, parameter_binding),
        describe_bitvector_with_context(right, parameter_binding)
    )
}

/// [`describe_pointer_offset`] with each scaled index spelled in the
/// caller's names where it has them (`j * 4` rather than `… * 4`).
fn describe_pointer_offset_with_context(
    offset: &AddressOffset,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    match offset.view() {
        OffsetView::Add(left, right) => format!(
            "({} + {})",
            describe_pointer_offset_with_context(left, parameter_binding),
            describe_pointer_offset_with_context(right, parameter_binding)
        ),
        OffsetView::Int32Scaled {
            index: value,
            byte_width,
        } => format!(
            "{} * {byte_width}",
            describe_machine_operand(value.operand_view_preserving_casts(), parameter_binding)
        ),
        OffsetView::Int64Scaled {
            index: value,
            byte_width,
            unsigned,
        } => {
            let signedness = if unsigned { "uint64" } else { "int64" };
            format!(
                "{signedness}({}) * {byte_width}",
                describe_machine_operand(value.operand_view_preserving_casts(), parameter_binding)
            )
        }
        OffsetView::Constant(value) => value.to_string(),
        OffsetView::Variable(variable) => lowering_only_variable("off", variable.0),
    }
}

/// The writes to file-scope or static storage that no owned range covers, in
/// source terms and at most the diagnostic item limit of them: each store's
/// width and address, or the range a callee's summary may write.
pub(super) fn describe_storage_writes_outside_footprint(
    escapes: &[crate::kernel::StorageWriteOutsideFootprint],
    parameter_binding: ParameterBinding<'_>,
) -> String {
    let limit = diagnostic_item_limit();
    let mut entries = escapes
        .iter()
        .take(limit)
        .map(|escape| describe_storage_write_outside_footprint(escape, parameter_binding))
        .collect::<Vec<_>>();
    if escapes.len() > limit {
        entries.push(format!("… {} more omitted", escapes.len() - limit));
    }
    entries.join(", ")
}

fn describe_storage_write_outside_footprint(
    escape: &crate::kernel::StorageWriteOutsideFootprint,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    match escape {
        crate::kernel::StorageWriteOutsideFootprint::Write { pointer, bytes } => {
            // A store that fills exactly one scalar field of a struct-typed
            // global names that field (`shared.first`), not its address.
            if let OffsetView::Constant(offset) = pointer.offset.view()
                && let Ok(offset) = u32::try_from(offset)
                && let Some(field) =
                    object_fields::object_field_surface(&pointer.base, offset, *bytes)
            {
                return format!("the {bytes}-byte store to `{field}`");
            }
            format!(
                "the {bytes}-byte store to `{}`",
                describe_pointer(pointer, parameter_binding)
            )
        }
        crate::kernel::StorageWriteOutsideFootprint::Range(range) => format!(
            "the range `{}` a callee may write",
            describe_memory_range(range, parameter_binding)
        ),
    }
}

pub(super) fn describe_pointer_offset(offset: &AddressOffset) -> String {
    describe_pointer_offset_with_context(offset, ParameterBinding::default())
}

/// Renders an exact-arithmetic comparison through the bounded term printer.
///
/// An `IntegerTerm` can carry a pure-function application or an algebraic
/// elimination, so its `Debug` reaches the whole instantiated datatype schema
/// graph the way a proposition's does.
fn describe_integer_comparison(view: crate::kernel::BooleanOperandView<'_>) -> Option<String> {
    let (operator, [left, right]) =
        crate::kernel::machine_integer::comparison::written_integer_comparison(view)?;
    Some(
        crate::surface::proof_diagnostics::render::render_integer_comparison(
            &left,
            ComparisonOperator::from(operator).symbol(),
            &right,
        ),
    )
}

fn describe_integer_term(term: &crate::kernel::SharedIntegerTerm) -> String {
    crate::surface::proof_diagnostics::render::render_integer_term(term)
}

/// A pointer value in a described condition: its address, and for a wide
/// pointer the slice built from that address and its element count, as Rust
/// spells an unrecorded construction (`design/rust-slice-values.md`).
fn describe_pointer_value(value: &crate::kernel::Pointer) -> String {
    let address = describe_pointer(value.address(), ParameterBinding::default());
    if let Some(application) = value.counted_application() {
        let count = crate::surface::proof_diagnostics::render::source_application_count(
            application,
            ParameterBinding::default(),
        );
        return format!("slice::from_raw_parts({address}, {count})");
    }
    match value.written_element_count() {
        Some(count) => format!(
            "slice::from_raw_parts({address}, {})",
            describe_bitvector(count)
        ),
        None => address,
    }
}

fn describe_condition_with_context(
    view: BooleanOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    if let Some(logical) = describe_logical_condition(view, parameter_binding) {
        return logical;
    }
    if let Some((format, relation, operands)) = view.comparison() {
        let [left, right] = operands;
        let symbol = relation.program_symbol();
        if format == MachineIntegerType::UInt32 && relation != CompareRelation::Equal {
            let operand =
                |term: MachineOperandView<'_>| match term.literal().and_then(|v| v.as_const()) {
                    Some(value) => value.to_string(),
                    None => describe_machine_operand(term, parameter_binding),
                };
            return format!("{} {symbol} {} (unsigned)", operand(left), operand(right));
        }
        // These are the word comparisons whose operands are spelled through C parameters.
        let binding = match (format, relation) {
            (
                MachineIntegerType::Int32 | MachineIntegerType::UInt32 | MachineIntegerType::Int64,
                _,
            )
            | (
                MachineIntegerType::UInt64,
                CompareRelation::LessThan
                | CompareRelation::LessEqual
                | CompareRelation::GreaterThan
                | CompareRelation::GreaterEqual,
            ) => parameter_binding,
            _ => ParameterBinding::default(),
        };
        return format!(
            "{} {symbol} {}",
            describe_machine_operand(left, binding),
            describe_machine_operand(right, binding)
        );
    }
    if view.algebraic_equality().is_some() {
        return "algebraic equality".into();
    }
    if let Some(predicate) = view.float_predicate() {
        return describe_float_condition(predicate);
    }
    view.pointer_equality()
        .expect("pointer equality")
        .with_written(|pair| match pair {
            crate::kernel::WrittenPointerEquality::Pointer([left, right]) => format!(
                "{} == {}",
                describe_pointer_value(left),
                describe_pointer_value(right)
            ),

            crate::kernel::WrittenPointerEquality::Offset([left, right]) => format!(
                "{} == {}",
                describe_pointer_offset(left),
                describe_pointer_offset(right)
            ),
            crate::kernel::WrittenPointerEquality::Address([left, right]) => format!(
                "{} == {}",
                describe_pointer(left, parameter_binding),
                describe_pointer(right, parameter_binding)
            ),
        })
}

fn describe_overflow_condition(view: crate::kernel::BooleanOperandView<'_>) -> Option<String> {
    let (_, operation, operands) = view.overflow()?;
    let [left, right] = operands.map(crate::kernel::MachineOperandView::written_predicate_operand);
    Some(format!(
        "overflow({} {} {})",
        describe_bitvector(&left),
        operation.program_symbol(),
        describe_bitvector(&right)
    ))
}

fn describe_logical_condition(
    view: crate::kernel::BooleanOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
) -> Option<String> {
    if let Some(literal) = view.constant() {
        return Some(literal.to_string());
    }
    if let Some(variable) = view.variable() {
        return Some(lowering_only_variable("cond", variable.0));
    }
    if let Some(call) = view.written_call() {
        return Some(
            crate::surface::proof_diagnostics::render::source_click_call(
                call.name(),
                call.arguments(),
                parameter_binding,
            ),
        );
    }
    if let Some(comparison) = describe_integer_comparison(view) {
        return Some(comparison);
    }
    if let Some(overflow) = describe_overflow_condition(view) {
        return Some(overflow);
    }
    let child = |operand: crate::kernel::BooleanOperandView<'_>| {
        describe_condition_with_context(operand, ParameterBinding::default())
    };
    if let Some([guard, yes, no]) = view.conditional() {
        return Some(format!(
            "if {} {{ {} }} else {{ {} }}",
            child(guard),
            child(yes),
            child(no)
        ));
    }
    let [left, right] = view.equality()?;
    Some(format!("({}) == ({})", child(left), child(right)))
}

/// A fact spelled with its operands through the C parameter names, for a
/// message that must show two lowered terms side by side, such as a rewrite
/// whose equality was not found in its goal. It is [`describe_pure_fact`],
/// which now spells a condition's operands itself.
pub(super) fn describe_pure_fact_spelled(
    fact: &Proposition,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    describe_pure_fact(fact, parameter_binding)
}

/// A stated fact uses the same checked-proposition display as every goal.
pub(super) fn describe_stated_fact(
    fact: &Proposition,
    parameter_binding: ParameterBinding<'_>,
) -> String {
    describe_pure_fact(fact, parameter_binding)
}

#[cfg(test)]
pub(super) fn describe_binary_condition(
    left: &OldMachineTerm,
    operator: &str,
    right: &OldMachineTerm,
) -> String {
    format!(
        "{} {operator} {}",
        describe_bitvector(left),
        describe_bitvector(right)
    )
}

fn describe_float_condition(
    condition: FloatCondition<crate::kernel::FloatOperandView<'_>>,
) -> String {
    let binding = ParameterBinding::default();
    match condition {
        FloatCondition::Identity { left, right } => format!(
            "{} == {}",
            describe_float_diagnostic_operand(left, binding),
            describe_float_diagnostic_operand(right, binding),
        ),
        FloatCondition::Comparison {
            operator,
            left,
            right,
        } => {
            if matches!(
                operator,
                KernelComparisonOperator::Equal | KernelComparisonOperator::NotEqual
            ) {
                let prefix = if operator == KernelComparisonOperator::Equal {
                    ""
                } else {
                    "not "
                };
                return format!(
                    "{prefix}ieee_eq({}, {})",
                    describe_float_diagnostic_operand(left, binding),
                    describe_float_diagnostic_operand(right, binding),
                );
            }
            let operator = match operator {
                KernelComparisonOperator::Equal | KernelComparisonOperator::NotEqual => {
                    unreachable!()
                }
                KernelComparisonOperator::LessThan => "<",
                KernelComparisonOperator::LessEqual => "<=",
                KernelComparisonOperator::GreaterThan => ">",
                KernelComparisonOperator::GreaterEqual => ">=",
            };
            format!(
                "{} {operator} {}",
                describe_float_diagnostic_operand(left, binding),
                describe_float_diagnostic_operand(right, binding)
            )
        }
        FloatCondition::Classification {
            classification,
            value,
        } => format!(
            "is{classification:?}({})",
            describe_float_diagnostic_operand(value, binding)
        ),
    }
}

fn describe_retained_float_read(
    operand: crate::kernel::FloatOperandView<'_>,
    binding: ParameterBinding<'_>,
) -> Option<String> {
    let crate::kernel::FloatOperandView::Shared(root) = operand else {
        return None;
    };
    let crate::kernel::KernelTermNode::FloatRead(read) = root.node() else {
        return None;
    };
    let (point, address) = read.parts();
    describe_matching_parameter(binding, |candidate| {
        candidate.reads_written_cell(point, address, operand.format().load_kind())
    })
    .or_else(|| Some(describe_load_at(address.written().ok()?, binding)))
}

fn describe_float_diagnostic_operand(
    operand: crate::kernel::FloatOperandView<'_>,
    binding: ParameterBinding<'_>,
) -> String {
    use crate::kernel::{BitvectorBinaryOp, FloatOperandView, KernelFloatType};
    if let Some(child) = operand.negate() {
        return format!("-{}", describe_float_diagnostic_operand(child, binding));
    }
    if let Some((operator, [left, right])) = operand.binary() {
        let operator = match operand.format() {
            KernelFloatType::Float32 => BitvectorBinaryOp::Float32(operator),
            KernelFloatType::Float64 => BitvectorBinaryOp::Float64(operator),
        };
        return format!(
            "({} {} {})",
            describe_float_diagnostic_operand(left, binding),
            operator.program_symbol(),
            describe_float_diagnostic_operand(right, binding)
        );
    }
    if let Some(read) = describe_retained_float_read(operand, binding) {
        return read;
    }
    if let FloatOperandView::Shared(root) = operand {
        if let Some((name, arguments)) = operand.call() {
            // Each argument is spelled from its retained term, as the
            // call's other operands are.
            let arguments = arguments
                .iter()
                .map(|argument| {
                    describe_execution_value(
                        &crate::kernel::ExecutionValue::Shared(argument.clone()),
                        binding,
                    )
                })
                .collect::<Vec<_>>();
            return format!("{name}({})", arguments.join(", "));
        }
        if let Some((carrier, bits)) = operand.literal() {
            return describe_written_machine_literal(carrier, bits);
        }
        if let Some(variable) = operand.variable() {
            return describe_parameter_machine_operand(MachineOperandView::Shared(root), binding)
                .unwrap_or_else(|| describe_machine_variable(variable, binding));
        }
    }
    describe_bitvector_with_context(operand.written_operand().expect("float operand"), binding)
}

#[cfg(test)]
mod boolean_value_diagnostic_tests {
    use super::*;
    use crate::kernel::{ExecutionValue, KernelTerm, KernelType, StoredConditionTerm};
    use crate::languages::interface::{ImportedParameter, InterfaceType};

    #[test]
    fn unresolved_boolean_diagnostics_borrow_only_the_written_read() {
        use crate::kernel::{
            AlgebraicBitvectorMatchArm, KernelMatch, KernelTermExport, KernelTermImport, LoadKind,
            ProgramPoint, PureFunctionArgument, SymbolicMemory,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new());
        let cell = Address::symbolic(Variable(985_404));
        let written = OldMachineTerm::read_named(point, cell.clone(), LoadKind::UInt8);
        let expected = crate::kernel::scalar_read_observation(MachineOperandView::Old(&written))
            .expect("a written byte read");
        let raw_bool = ProgramValue::from_written_bool(written.clone());
        let mut import = KernelTermImport::default();
        let raw_read = import.argument(&PureFunctionArgument::Value(raw_bool.clone()));
        let written_match = OldMachineTerm::AlgebraicMatch {
            scrutinee: Box::new(KernelMatch::test_scrutinee(Vec::new())),
            arms: vec![AlgebraicBitvectorMatchArm {
                variant: "Arm".into(),
                bindings: Vec::new(),
                body: written,
                binding_names: Default::default(),
            }],
        };
        let raw_match = import.boolean_word_match(&written_match);
        let stored = |root| StoredProgramValue::from(ExecutionValue::Shared(root));
        let exports = KernelTermExport::machine_export_count();
        let (actual, kind) = unresolved_load(&stored(raw_read.clone())).expect("the byte read");
        assert_eq!(actual.point, expected.point);
        assert_eq!(actual.pointer, cell);
        assert_eq!(kind, Some(LoadKind::UInt8));
        assert!(unresolved_load(&stored(raw_match.clone())).is_none());
        assert!(
            unresolved_model_field(&stored(raw_match.clone()), &ExecutionState::new()).is_none()
        );
        for (root, written) in [
            (&raw_read, raw_bool),
            (&raw_match, ProgramValue::from_written_bool(written_match)),
        ] {
            let binding = ParameterBinding::default();
            assert_eq!(
                describe_execution_value(&ExecutionValue::Shared(root.clone()), binding),
                describe_program_value(&written, binding)
            );
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!raw_read.has_cached_native_argument());
        assert!(!raw_match.has_cached_native_argument());
    }

    #[test]
    fn retained_boolean_diagnostics_keep_the_declared_byte_and_guard_name() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = Variable(985_402);
        let declared = KernelTerm::variable(KernelType::Program(ProgramType::Bool), variable);
        let guard = KernelTerm::variable(KernelType::Bool, Variable(985_403));
        let held = StoredConditionTerm::from_root(guard.clone()).unwrap();
        let parameters = [
            ("wide_flag", InterfaceType::UInt32),
            ("flag", InterfaceType::UInt8),
            ("wrong_width", InterfaceType::UInt32),
            ("ready", InterfaceType::UInt8),
        ]
        .map(|(name, ty)| ImportedParameter::new(ty, name.into(), None));
        let arguments = [
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                OldMachineTerm::var(variable),
            )),
            crate::kernel::uint8(OldMachineTerm::var(variable)),
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                OldMachineTerm::bool_cast_stored(MachineIntegerType::UInt32, held.clone()),
            )),
            crate::kernel::uint8(OldMachineTerm::bool_cast_stored(
                MachineIntegerType::UInt8,
                held.clone(),
            )),
        ]
        .map(ProgramExpression::value);
        let binding = ParameterBinding::new(&parameters, &arguments);
        for (root, expected) in [(&declared, "flag"), (&guard, "ready")] {
            assert!(!root.has_cached_native_argument());
            assert_eq!(
                describe_execution_value(&ExecutionValue::Shared(root.clone()), binding),
                expected
            );
            assert!(!root.has_cached_native_argument());
        }
        let mut declared_names = parameters.to_vec();
        declared_names.push(ImportedParameter::new(
            InterfaceType::Bool,
            "selected".into(),
            None,
        ));
        let mut declared_arguments = arguments.to_vec();
        declared_arguments.push(ProgramExpression::value(ExecutionValue::Shared(
            guard.clone(),
        )));
        assert_eq!(
            describe_execution_value(
                &ExecutionValue::Shared(guard.clone()),
                ParameterBinding::new(&declared_names, &declared_arguments)
            ),
            "selected"
        );
        let unnamed = ParameterBinding::new(&parameters[..3], &arguments[..3]);
        assert_eq!(
            describe_execution_value(&ExecutionValue::Shared(guard), unnamed),
            describe_program_value(
                &ProgramValue::from_written_bool(OldMachineTerm::bool_cast_stored(
                    MachineIntegerType::UInt8,
                    held
                )),
                unnamed
            )
        );
        for truth in [false, true] {
            assert_eq!(
                describe_execution_value(&KernelTerm::boolean_literal(truth).into(), binding),
                truth.to_string()
            );
        }
    }

    #[test]
    fn retained_boolean_diagnostics_distinguish_equal_reads_with_different_declarations() {
        use crate::kernel::{
            CompareRelation, LoadKind, LocalBindingId, LocalFunctionId, LocalStorageInstance,
            ProgramPoint, SymbolicMemory,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new());
        let guards = ["left_slot", "right_slot"].map(|name| {
            let binding = LocalBindingId::new(
                LocalFunctionId::new(None, "read_flag".into()),
                false,
                0,
                Some(name.into()),
            );
            binding.initialize_program_type(ProgramType::Int32);
            let cell = Address::new(
                AddressBase::AutomaticLocal {
                    binding,
                    instance: LocalStorageInstance::Implicit,
                },
                AddressOffset::constant(0),
            );
            let read = KernelTerm::shared_scalar_read_descriptor(
                MachineIntegerType::Int32,
                &point,
                cell.shared(),
                LoadKind::Int32,
            );
            let root = KernelTerm::boolean_comparison_raw(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [read, KernelTerm::int32_literal(1)],
            );
            StoredConditionTerm::from_root(root).unwrap()
        });
        assert_ne!(guards[0].root(), guards[1].root());
        assert_eq!(guards[0], guards[1]);
        let names = ["left_flag", "right_flag"]
            .map(|name| ImportedParameter::new(InterfaceType::UInt8, name.into(), None));
        let arguments = guards.each_ref().map(|guard| {
            ProgramExpression::value(crate::kernel::uint8(OldMachineTerm::bool_cast_stored(
                MachineIntegerType::UInt8,
                guard.clone(),
            )))
        });
        let binding = ParameterBinding::new(&names, &arguments);
        for (guard, name) in guards.iter().zip(&names) {
            let root = guard.root().unwrap();
            assert!(!root.has_cached_native_argument());
            assert_eq!(
                describe_execution_value(&ExecutionValue::Shared(root.clone()), binding),
                name.name()
            );
            assert!(!root.has_cached_native_argument());
        }
    }
}

#[cfg(test)]
mod float_diagnostic_tests {
    use super::*;
    use crate::kernel::{
        FloatBinaryOperator, FloatClassification, KernelFloatType, KernelTerm, KernelTermExport,
        KernelTermImport, ProgramPoint, StoredConditionTerm, SymbolicMemory,
    };

    /// A Click call inside a machine word spells each argument from its
    /// retained typed value, not a placeholder.
    #[test]
    fn a_click_call_in_a_word_spells_its_arguments() {
        let _session = crate::kernel::VerificationSession::enter();
        let call = OldMachineTerm::ClickFunctionApplication {
            name: "scale".into(),
            arguments: vec![
                crate::kernel::PureFunctionArgument::Value(crate::kernel::int32(
                    OldMachineTerm::constant(3),
                )),
                crate::kernel::PureFunctionArgument::Value(crate::kernel::int32(
                    OldMachineTerm::constant(4),
                )),
            ],
            declared: crate::kernel::DeclaredResultType::int32(),
        };
        assert_eq!(describe_bitvector(&call), "scale(3, 4)");
    }

    #[test]
    fn float_predicate_operands_keep_their_written_diagnostics_and_cold_cache() {
        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new());
        let cell = Address::symbolic(Variable(985_399));
        let names = ParameterBinding::default();
        for (format, bits) in [
            (
                KernelFloatType::Float32,
                OldMachineTerm::uint32_constant(0x7fc0_0107),
            ),
            (
                KernelFloatType::Float64,
                OldMachineTerm::uint64_constant(0x7ff8_0000_0000_0107),
            ),
        ] {
            let supplied_read =
                OldMachineTerm::read_named(point.clone(), cell.clone(), format.load_kind());
            let declared = OldMachineTerm::var(Variable(985_398));
            let mut import = KernelTermImport::default();
            let read = import.float(format, &supplied_read);
            let literal = import.float(format, &bits);
            let variable = import.float(format, &declared);
            assert_eq!(
                describe_execution_value(
                    &crate::kernel::ExecutionValue::Shared(variable.clone()),
                    names,
                ),
                describe_bitvector(&declared)
            );
            let compare = KernelTerm::float_compare(
                format,
                KernelComparisonOperator::LessThan,
                [read.clone(), literal.clone()],
            )
            .unwrap();
            let classify =
                KernelTerm::float_classify(format, FloatClassification::Finite, variable.clone())
                    .unwrap();
            let negate = KernelTerm::float_negate(format, read.clone()).unwrap();
            let sum = KernelTerm::float_binary(
                format,
                FloatBinaryOperator::Add,
                [negate.clone(), literal.clone()],
            )
            .unwrap();
            let classify_sum =
                KernelTerm::float_classify(format, FloatClassification::Finite, sum.clone())
                    .unwrap();
            let sum_spelling = format!(
                "(-{} + {})",
                describe_bitvector(&supplied_read),
                describe_bitvector(&bits)
            );
            assert_eq!(
                describe_execution_value(
                    &crate::kernel::ExecutionValue::Shared(sum.clone()),
                    names,
                ),
                sum_spelling
            );
            for (root, expected) in [
                (
                    compare,
                    describe_binary_condition(&supplied_read, "<", &bits),
                ),
                (
                    classify,
                    format!("isFinite({})", describe_bitvector(&declared)),
                ),
                (classify_sum, format!("isFinite({sum_spelling})")),
            ] {
                let stored = StoredConditionTerm::from_root(root).unwrap();
                assert_eq!(
                    describe_condition_with_context(stored.operand_view(), names),
                    expected
                );
            }
            let call = KernelTerm::float_call(
                format,
                "selected_float".to_owned(),
                vec![(read.clone(), None), (variable.clone(), None)],
            );
            let exports = KernelTermExport::float_export_count();
            assert_eq!(
                describe_execution_value(
                    &crate::kernel::ExecutionValue::Shared(call.clone()),
                    names,
                ),
                format!(
                    "selected_float({}, {})",
                    describe_execution_value(
                        &crate::kernel::ExecutionValue::Shared(read.clone()),
                        names,
                    ),
                    describe_execution_value(
                        &crate::kernel::ExecutionValue::Shared(variable.clone()),
                        names,
                    )
                )
            );
            assert_eq!(KernelTermExport::float_export_count(), exports);
            for root in [read, literal, variable, negate, sum, call] {
                assert!(!root.has_cached_native_argument());
            }
        }
        let format = KernelFloatType::Float32;
        let literal = KernelTermImport::default().float(format, &OldMachineTerm::constant(1));
        let negate = KernelTerm::float_negate(format, literal.clone()).unwrap();
        assert_eq!(
            describe_execution_value(
                &crate::kernel::ExecutionValue::Shared(negate.clone()),
                names,
            ),
            "-1f32"
        );
        assert!(!literal.has_cached_native_argument());
        assert!(!negate.has_cached_native_argument());
    }
}

#[cfg(test)]
mod wide_range_reader_tests {
    use super::*;
    // Native missing resources can reach both source-spelling and repair hints.
    #[test]
    fn wide_missing_ranges_are_rendered_or_omitted_without_signed_readers() {
        let base = Address::symbolic(Variable(985_400));
        let wide = MemoryRange::new_wide(
            base,
            OldMachineTerm::uint64_constant(0),
            OldMachineTerm::uint64_constant(1 << 33),
            1,
        );
        assert!(describe_source_range(&wide, ParameterBinding::default()).is_none());
        let resource = ResourceFact::view_memory(wide);
        let error = crate::kernel::RuntimeError::MissingResource {
            resource: Box::new(resource.clone()),
        };
        assert!(
            describe_missing_range_end_note(&error, &[resource], None, ParameterBinding::default())
                .is_empty()
        );
    }
}

#[cfg(test)]
mod relevant_fact_tests {
    use super::*;
    use crate::kernel::{
        KernelTerm, LoadKind, ProgramPoint, SymbolicMemory, Term, VerificationSession,
        intern_memory,
    };

    #[test]
    fn structural_read_relevance_keeps_the_cell_version_and_decoding() {
        let _session = VerificationSession::enter();
        let cell = Address::new(
            AddressBase::Concrete("slot".into()),
            AddressOffset::constant(0),
        );
        let neighbor = cell.clone().with_offset(AddressOffset::constant(4));
        let memory = SymbolicMemory::new().with_block("slot", 8);
        let point = ProgramPoint::at(&intern_memory(memory.clone()));
        let other_point = ProgramPoint::at(&intern_memory(memory.with_block("other", 1)));
        let read = |point, cell: &Address, format, kind| {
            KernelTerm::shared_scalar_read_descriptor(format, point, cell.shared(), kind)
        };
        let signed = MachineIntegerType::Int32;
        let selected = read(&point, &cell, signed, LoadKind::Int32);
        let different_cell = read(&point, &neighbor, signed, LoadKind::Int32);
        let different_version = read(&other_point, &cell, signed, LoadKind::Int32);
        let different_kind = read(&point, &cell, MachineIntegerType::UInt32, LoadKind::UInt32);
        let predicate = |name: &str, root: &KernelTerm| Proposition::Predicate {
            name: name.into(),
            arguments: vec![Term::Bitvector32(
                StoredMachineTerm::from_root(root.clone()).unwrap(),
            )],
        };
        let goal = predicate("goal", &selected);
        let relevant = predicate("stored", &selected);
        let facts = [
            predicate("other_cell", &different_cell),
            predicate("other_version", &different_version),
            relevant.clone(),
            predicate("other_kind", &different_kind),
        ];
        assert_eq!(pure_facts_relevant_to(&goal, &facts), [relevant]);
        for root in [selected, different_cell, different_version, different_kind] {
            assert!(!root.has_cached_machine_leaf());
        }
    }
}

#[cfg(test)]
mod assembly_fact_tests {
    use super::*;

    #[test]
    fn refused_assembly_names_the_captured_machine_binding() {
        use crate::kernel::{ExecutionValue, KernelTerm, KernelTermExport, KernelType};
        let _session = crate::kernel::VerificationSession::enter();
        let root = KernelTerm::fixture_call(
            KernelType::Program(ProgramType::UInt32),
            "assembly_count".into(),
            vec![],
        );
        let source = crate::kernel::ResourceBodyFactSource {
            spelling: "count == 0u32".into(),
            bindings: vec![("count".into(), ExecutionValue::Shared(root.clone()).into())],
        };
        let exports = KernelTermExport::machine_export_count();
        let text = describe_assembly_body_fact_source(
            &source,
            &mut crate::surface::proof_diagnostics::render::MemoryStateLabels::ambient(),
        );
        assert!(text.contains("count = assembly_count()"), "{text}");
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!root.has_cached_native_argument());
    }

    #[test]
    fn a_folded_false_body_fact_keeps_its_clause_and_call_bindings() {
        let parsed = syntax::parse_function("void caller(int32* actual) {}").unwrap();
        let pointer = ProgramValue::pointer(Address::symbolic(Variable(985_410)));
        let arguments = vec![ProgramExpression::value(pointer.clone())];
        let binding = ParameterBinding::new(parsed.parameters(), &arguments);
        let mut error = crate::kernel::RuntimeError::UnestablishedAssemblyFact {
            assembled: Box::new(ResourceFact::view_composite(
                "zero".into(),
                vec![pointer.clone()],
            )),
            fact: Box::new(Proposition::condition_is(
                crate::kernel::StoredConditionTerm::constant(false),
                true,
            )),
            source: Some(Box::new(crate::kernel::ResourceBodyFactSource {
                spelling: "*formal == 0".into(),
                bindings: vec![("formal".into(), pointer.into())],
            })),
        };
        let full = describe_unestablished_assembly_fact(&error, &[], &[], binding, &[]).unwrap();
        let brief = describe_runtime_error(&error, binding);
        for text in [full, brief] {
            assert!(text.contains("views zero(actual)"), "{text}");
            assert!(text.contains("missing pure fact: `*formal == 0`"), "{text}");
            assert!(text.contains("formal = actual"), "{text}");
            assert!(!text.contains("missing pure fact: false"), "{text}");
        }
        let crate::kernel::RuntimeError::UnestablishedAssemblyFact { source, .. } = &mut error
        else {
            unreachable!()
        };
        *source = None;
        // Hand-built kernel definitions need no source metadata to report
        // the actual missing judgment through the ordinary fallback.
        let fallback =
            describe_unestablished_assembly_fact(&error, &[], &[], binding, &[]).unwrap();
        assert!(fallback.contains("missing pure fact: false"), "{fallback}");
    }
}

#[cfg(test)]
mod wide_pointer_description_tests {
    use super::*;

    #[test]
    fn wide_element_index_only_removes_value_preserving_legacy_casts() {
        use crate::kernel::{
            KernelTerm, KernelTermExport, KernelType, MachineCastSpelling as S,
            MachineIntegerType as M, SharedMachineIntegerTerm,
        };
        let _session = crate::kernel::VerificationSession::enter();
        for (spelling, source, destination, peel) in [
            (S::Int64From32, M::Int32, M::Int64, true),
            (S::UInt64From32, M::UInt32, M::UInt64, true),
            (S::Int64FromUInt32, M::UInt32, M::Int64, true),
            (S::UInt64FromInt32, M::Int32, M::UInt64, false),
            (S::Generic, M::Int32, M::Int64, false),
            (S::Generic, M::UInt32, M::UInt64, false),
        ] {
            let input = KernelTerm::variable(
                KernelType::Program(source.program_type()),
                Variable(1_008_363),
            );
            let cast =
                KernelTerm::machine_cast_shared(spelling, source, destination, input.clone());
            let expected = KernelTermExport::machine(if peel { &input } else { &cast }).unwrap();
            let observed =
                SharedMachineIntegerTerm::from_shared(destination, cast.clone()).unwrap();
            let offset = AddressOffset::int64_scaled(observed.clone(), 4, destination == M::UInt64);
            let exports = KernelTermExport::machine_export_count();
            assert!(with_diagnostic_offset_index(&offset, 8, |_| ()).is_none());
            let selected = with_diagnostic_offset_index(&offset, 4, |view| {
                let MachineOperandView::Shared(root) = view else {
                    panic!("captured index")
                };
                root.clone()
            })
            .unwrap();
            assert_eq!(&selected, if peel { &input } else { &cast });
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(!observed.has_boxed_operand());
            assert_eq!(
                with_diagnostic_offset_index(&offset, 4, written_diagnostic_index),
                Some(expected)
            );
            if peel {
                assert!(!observed.has_boxed_operand(), "{spelling:?}");
            }
        }
    }

    #[test]
    fn unnameable_range_diagnostics_leave_conditional_bounds_cold() {
        use crate::kernel::{ExecutionValue, KernelTerm, KernelTermExport};

        let _session = crate::kernel::VerificationSession::enter();
        let bound = KernelTerm::machine_if_shared(
            MachineIntegerType::Int32,
            [
                KernelTerm::boolean_literal(true),
                KernelTerm::int32_literal(2),
                KernelTerm::int32_literal(3),
            ],
        );
        let base = Address::symbolic(Variable(823109));
        let range = MemoryRange::from_retained_address_bounds(
            base,
            ExecutionValue::Shared(KernelTerm::int32_literal(0)),
            ExecutionValue::Shared(bound.clone()),
            4,
        )
        .unwrap();
        let binding = ParameterBinding::default();
        let exports = KernelTermExport::machine_export_count();
        assert!(describe_source_range(&range, binding).is_none());
        assert!(struct_byte_bounds(&range, binding).is_none());
        assert!(describe_loaded_pointer_range(&range, binding).is_none());
        assert_eq!(range.constant_end(), Some(2));
        assert_eq!(range.retained_bounds().1.root(), Some(&bound));
        assert!(!bound.has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn source_range_reports_a_named_global_with_its_retained_conditional_endpoint() {
        use crate::kernel::{ExecutionValue, KernelTerm, KernelTermExport};

        let _session = crate::kernel::VerificationSession::enter();
        let word = KernelTerm::machine_if_shared(
            MachineIntegerType::Int32,
            [
                KernelTerm::boolean_literal(false),
                KernelTerm::int32_literal(2),
                KernelTerm::int32_literal(3),
            ],
        );
        let base = Address::new(
            AddressBase::Concrete("global:words".into()),
            AddressOffset::constant(0),
        );
        let range = MemoryRange::from_retained_address_bounds(
            base,
            ExecutionValue::Shared(KernelTerm::int32_literal(0)),
            ExecutionValue::Shared(word.clone()),
            4,
        )
        .unwrap();
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            describe_source_range(&range, ParameterBinding::default()).as_deref(),
            Some("words[0..(if false { 2 } else { 3 })]")
        );
        assert!(!word.has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn a_conditional_address_index_keeps_its_cast_spelling_and_narrow_literals() {
        use crate::kernel::{
            KernelTerm, KernelTermExport, KernelTermImport, MachineCastSpelling,
            MachineIntegerType as M,
        };

        let _session = crate::kernel::VerificationSession::enter();
        let narrow = KernelTermImport::for_exact_field_inputs()
            .machine(M::Int8, &OldMachineTerm::literal_word(M::Int8, 0x81));
        let extended = KernelTerm::machine_cast_shared(
            MachineCastSpelling::Generic,
            M::Int8,
            M::Int32,
            narrow,
        );
        let boolean = KernelTerm::bool_cast(M::Int32, KernelTerm::boolean_literal(false)).unwrap();
        let converted =
            KernelTerm::integer_to_machine(M::Int32, KernelTerm::integer_literal(9.into()))
                .unwrap();
        let guard = KernelTerm::boolean_literal(true);
        let nested = KernelTerm::machine_if_shared(M::Int32, [guard.clone(), converted, boolean]);
        let root = KernelTerm::machine_if_shared(M::Int32, [guard, extended, nested]);
        let native = KernelTermExport::machine(&root).unwrap();
        let expected = describe_address_index(
            MachineOperandView::Old(&native),
            ParameterBinding::default(),
        );
        assert!(
            expected.contains("-127")
                && expected.contains("to_int32(9)")
                && expected.contains("false"),
            "{expected}"
        );
        let exports = KernelTermExport::machine_export_count();
        let actual = describe_address_index(
            MachineOperandView::Shared(&root),
            ParameterBinding::default(),
        );
        assert_eq!(actual, expected);
        let observed =
            crate::kernel::SharedMachineIntegerTerm::from_shared(M::Int32, root).unwrap();
        let offset = AddressOffset::int32_scaled(observed.clone(), 4);
        assert_eq!(describe_pointer_offset(&offset), format!("{expected} * 4"));
        let base = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let parameters = [crate::languages::interface::ImportedParameter::new(
            crate::languages::interface::InterfaceType::Int32Pointer,
            "p".into(),
            None,
        )];
        let arguments = [ProgramExpression::value(ProgramValue::typed_pointer(
            base.clone(),
            ProgramType::Int32Pointer,
        ))];
        let indexed = Address::new(base.base.clone(), offset);
        assert_eq!(
            describe_pointer(&indexed, ParameterBinding::new(&parameters, &arguments)),
            format!("p[{expected}]"),
        );
        let cell = describe_source_cell(&indexed, ParameterBinding::new(&parameters, &arguments))
            .expect("named source cell");
        assert_eq!(cell.text(), format!("p[{expected}]"));
        assert!(
            matches!(cell.index_term.unwrap().operand_view(), MachineOperandView::Shared(actual)
            if actual == observed.written_root().unwrap())
        );
        assert!(!observed.has_boxed_operand());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn typed_machine_variables_keep_their_diagnostic_names() {
        use crate::kernel::model_fields::{ModelFieldOrigin, ModelMint};
        use crate::kernel::{InstanceId, KernelTerm, KernelType, LoadKind, ProgramPoint};

        let _session = crate::kernel::VerificationSession::enter();
        let address = Address::symbolic(Variable(710));
        let read = OldMachineTerm::read_named(
            ProgramPoint::starting_at(&SymbolicMemory::new()),
            address.clone(),
            LoadKind::Int32,
        );
        let (load, _) = crate::kernel::load_variable_for_term(&read).unwrap();
        let field = Variable(711);
        // The described state's path minted `field` as a contract entry model.
        let mut state = ExecutionState::new();
        state.record_model_field_origins([(
            field,
            ModelFieldOrigin {
                identity: InstanceId::from_variable(Variable(712)),
                field: "rank".into(),
                field_index: 0,
                minted_by: ModelMint::ContractEntry {
                    owner: "counter".into(),
                },
                minted_at: None,
                mint_id: None,
                holder: None,
            },
        )]);
        let binding = ParameterBinding::default().with_mints_of(&state);
        let stored = |root: &KernelTerm| {
            StoredProgramValue::from(crate::kernel::ExecutionValue::Shared(root.clone()))
        };
        let exports = crate::kernel::KernelTermExport::float_export_count();
        for ty in [
            ProgramType::Float32,
            ProgramType::Float64,
            ProgramType::Bool,
        ] {
            let root = KernelTerm::variable(KernelType::Program(ty), field);
            assert_eq!(
                unresolved_model_field(&stored(&root), &state)
                    .unwrap()
                    .field
                    .as_ref(),
                "rank"
            );
            assert!(!root.has_cached_native_argument());
        }
        for format in [
            crate::kernel::KernelFloatType::Float32,
            crate::kernel::KernelFloatType::Float64,
        ] {
            let value = KernelTerm::variable(KernelType::Program(format.program_type()), field);
            let negated = KernelTerm::float_negate(format, value).unwrap();
            assert!(unresolved_model_field(&stored(&negated), &state).is_none());
            assert!(!negated.has_cached_native_argument());
        }
        let raw = KernelTerm::variable(KernelType::Program(ProgramType::Bool), load);
        let (observed, kind) = unresolved_load(&stored(&raw)).unwrap();
        assert_eq!(observed.pointer, address);
        assert_eq!(kind, Some(LoadKind::Int32));
        let logical = KernelTerm::variable(KernelType::Bool, load);
        assert!(unresolved_load(&stored(&logical)).is_none());
        assert!(
            unresolved_model_field(
                &stored(&KernelTerm::variable(KernelType::Bool, field)),
                &state
            )
            .is_none()
        );
        assert!(!raw.has_cached_native_argument());
        assert!(!logical.has_cached_native_argument());
        assert_eq!(
            crate::kernel::KernelTermExport::float_export_count(),
            exports
        );
        let anonymous = Variable(713);
        for (variable, expected) in [
            (load, describe_load_at(&address, binding)),
            (field, "old(counter.rank)".to_owned()),
            (anonymous, lowering_only_variable("v", anonymous.0)),
        ] {
            let format = MachineIntegerType::Int32;
            let root = KernelTerm::variable(KernelType::Program(format.program_type()), variable);
            let view = MachineOperandView::Shared(&root);
            assert_eq!(describe_address_index(view, binding), expected);
            assert_eq!(describe_machine_word(view, format, binding), expected);

            let signature = syntax::parse_function("void inspect(int32 actual) {}").unwrap();
            let arguments = [ProgramExpression::value(
                crate::kernel::ExecutionValue::Shared(root.clone()),
            )];
            let parameters = ParameterBinding::new(signature.parameters(), &arguments);
            assert_eq!(describe_machine_word(view, format, parameters), "actual");
            // The load also depends on its address variable, which has no parameter.
            assert_eq!(
                bitvector_is_source_spelled(&OldMachineTerm::var(variable), parameters),
                variable != load
            );
            assert!(!root.has_cached_machine_leaf());
        }
    }

    #[test]
    fn typed_read_and_integer_address_diagnostics_name_the_written_local() {
        use crate::kernel::{
            AddressObjectClass, KernelTerm, LoadKind, LocalBindingId, LocalFunctionId,
            LocalStorageInstance, ProgramPoint,
        };
        for names in [["first", "second"], ["second", "first"]] {
            let _session = crate::kernel::VerificationSession::enter();
            let point = ProgramPoint::starting_at(&SymbolicMemory::new());
            let cells = names.map(|name| {
                let binding = LocalBindingId::new(
                    LocalFunctionId::new(None, "inspect".into()),
                    false,
                    0,
                    Some(name.into()),
                );
                binding.initialize_program_type(ProgramType::Int32);
                Address::new(
                    AddressBase::AutomaticLocal {
                        binding,
                        instance: LocalStorageInstance::Implicit,
                    },
                    AddressOffset::constant(0),
                )
            });
            for (ty, word) in [
                (ProgramType::Int32, "int32"),
                (ProgramType::UInt64, "uint64"),
            ] {
                let [first, second] = names;
                let signature = syntax::parse_function(&format!(
                    "void inspect({word} {first}, {word} {second}) {{}}"
                ))
                .unwrap();
                let arguments = cells.each_ref().map(|address| {
                    ProgramExpression::value(if ty == ProgramType::Int32 {
                        crate::kernel::int32(OldMachineTerm::read_named(
                            point.clone(),
                            address.clone(),
                            LoadKind::Int32,
                        ))
                    } else {
                        ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(
                            OldMachineTerm::integer_address(address.clone()),
                        ))
                    })
                });
                let roots = cells.each_ref().map(|cell| {
                    if ty == ProgramType::Int32 {
                        KernelTerm::scalar_read_descriptor(
                            MachineIntegerType::Int32,
                            &point,
                            cell,
                            LoadKind::Int32,
                        )
                        .unwrap()
                    } else {
                        KernelTerm::shared_pointer_address_observation(
                            MachineIntegerType::UInt64,
                            cell.shared().clone(),
                            AddressObjectClass::NONE,
                        )
                    }
                });
                let captured = roots.each_ref().map(|root| {
                    ProgramExpression::value(crate::kernel::ExecutionValue::Shared(root.clone()))
                });
                for arguments in [&arguments, &captured] {
                    let parameters = ParameterBinding::new(signature.parameters(), arguments);
                    let naming = std::sync::Arc::new(ParameterNaming::new(
                        signature.parameters(),
                        arguments,
                    ));
                    for i in [0, 1] {
                        let root = &roots[i];
                        assert_eq!(
                            describe_machine_operand(MachineOperandView::Shared(root), parameters),
                            names[i]
                        );
                        let format = MachineIntegerType::from_program_type(ty).unwrap();
                        for binding in [parameters, parameters.with_naming(&naming)] {
                            assert_eq!(
                                describe_machine_word(
                                    MachineOperandView::Shared(root),
                                    format,
                                    binding
                                ),
                                names[i]
                            );
                        }
                        assert!(!root.has_cached_machine_leaf());
                    }
                }
            }
        }
    }

    /// A slice in a described equality keeps its count, spelled as an
    /// unrecorded construction, and a refusal names `.as_ptr()`.
    #[test]
    fn a_slice_equality_is_described_with_its_count() {
        let _session = crate::kernel::VerificationSession::enter();
        let slice = |pointer, length| {
            crate::kernel::Pointer::new(
                Address::symbolic(Variable(pointer)),
                crate::kernel::ProgramType::UInt8Pointer,
            )
            .with_element_count(OldMachineTerm::var(Variable(length)))
        };
        let (s, t) = (slice(985_500, 985_501), slice(985_502, 985_503));
        let described = describe_condition_with_context(
            (StoredConditionTerm::written_pointer_equal(&s.clone(), &t.clone())).operand_view(),
            ParameterBinding::default(),
        );
        assert_eq!(
            described.matches("slice::from_raw_parts(").count(),
            2,
            "{described}"
        );
        assert!(described.contains(" == "), "{described}");
        let thin = describe_condition_with_context(
            (StoredConditionTerm::written_pointer_equal(&s.as_ptr(), &t.as_ptr())).operand_view(),
            ParameterBinding::default(),
        );
        assert!(!thin.contains("from_raw_parts"), "{thin}");
        let refusal =
            crate::kernel::RuntimeError::thin_pointer_required_message("pointer arithmetic");
        assert!(refusal.contains("`.as_ptr()`"), "{refusal}");
    }

    /// The program slice operations (`design/rust-slice-values.md`, step 3a)
    /// raise as the methods `s.len()` and `s.as_ptr()` of their operand,
    /// resolved by its type, and as the library's `from_raw_parts`; a
    /// construction shaped like a subslice is not spelled `s[a..b]`, whose
    /// lowering owes bounds the program construction does not.
    #[test]
    fn program_slice_operations_raise_as_methods_and_construction() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = |name: &str| Box::new(ProgramExpression::Variable(name.into()));
        let length = ProgramExpression::SliceLength(variable("s"));
        let data = ProgramExpression::SliceData(variable("s"));
        assert!(matches!(
            crate::surface::proof::raise_program_slice_operation(&length),
            Some(SyntaxTerm::MethodCall { ref method, ref arguments, .. })
                if method == "len" && arguments.is_empty()
        ));
        assert_eq!(describe_program_expression(&length), "s.len()");
        assert_eq!(describe_program_expression(&data), "s.as_ptr()");
        let saved = ResourceSubject::SavedMemory {
            base: SyntaxTerm::ProgramExpression(data.clone()),
            start: SyntaxTerm::IntegerLiteral("0u64".into()),
            end: Some(SyntaxTerm::ProgramExpression(length)),
        };
        assert_eq!(
            describe_resource_subject(&saved),
            "memory(s.as_ptr()[0u64..s.len()])"
        );
        let start = variable("a");
        let subslice_shape = ProgramExpression::SliceFromRawParts {
            data: Box::new(ProgramExpression::Add(Box::new(data), start.clone())),
            count: Box::new(ProgramExpression::Subtract(variable("b"), start)),
        };
        let raised = crate::surface::proof::raise_program_slice_operation(&subslice_shape);
        assert!(matches!(
            raised,
            Some(SyntaxTerm::Call { ref name, ref arguments })
                if name == crate::surface::RUST_SLICE_FROM_RAW_PARTS && arguments.len() == 2
        ));
        let described = describe_program_expression(&subslice_shape);
        assert!(
            described == "click::rust::slice::from_raw_parts((s.as_ptr() + a), (b - a))",
            "{described}"
        );
        assert!(!described.contains('['), "{described}");
        let refusal = crate::kernel::RuntimeError::slice_type_mismatch_message("`.len()`");
        assert!(refusal.contains("takes a slice"), "{refusal}");
    }
}

#[cfg(test)]
mod reference_place_description_tests {
    use super::*;

    fn carrier_expression() -> ProgramExpression {
        ProgramExpression::Variable(crate::kernel::BindingName::reference_carrier(
            crate::kernel::BindingName::Named("cell".into()),
        ))
    }

    fn carrier() -> SyntaxTerm {
        SyntaxTerm::ProgramExpression(carrier_expression())
    }

    #[test]
    fn a_reference_cell_is_spelled_by_the_reference() {
        // A closer's saved cell at a reference's carrier is the referenced place.
        let saved = ResourceSubject::SavedMemory {
            base: carrier(),
            start: SyntaxTerm::IntegerLiteral("0".into()),
            end: None,
        };
        assert_eq!(describe_resource_subject(&saved), "memory(cell)");
        // The closer's pointed cell carries its index as a program value.
        let saved = ResourceSubject::SavedMemory {
            base: carrier(),
            start: SyntaxTerm::ProgramExpression(ProgramExpression::Value(int32(0).into())),
            end: None,
        };
        assert_eq!(describe_resource_subject(&saved), "memory(cell)");
        // A current one-element range over the carrier, as `memory(cell)` records it.
        let zero = ProgramExpression::Value(int32(0).into());
        let one = ProgramExpression::Value(int32(1).into());
        let current = ResourceSubject::Memory(ContractSegment {
            element_type: None,
            uninitialized: false,
            state: ContractSegmentState::Current,
            base: carrier_expression(),
            start: zero.clone(),
            end: one.clone(),
            surface: ContractSegmentSurface::Range {
                base: carrier(),
                start: SyntaxTerm::ProgramExpression(zero),
                end: SyntaxTerm::ProgramExpression(one),
            },
        });
        assert_eq!(describe_resource_subject(&current), "memory(cell)");
    }

    #[test]
    fn a_saved_cell_under_a_prefix_operator_keeps_its_parentheses() {
        // `&a[1]` would index `a` before taking its address.
        let address = SyntaxTerm::ProgramExpression(ProgramExpression::AddressOf(Box::new(
            ProgramExpression::Variable(crate::kernel::BindingName::Named("a".into())),
        )));
        let saved = ResourceSubject::SavedMemory {
            base: address,
            start: SyntaxTerm::IntegerLiteral("1".into()),
            end: None,
        };
        assert_eq!(describe_resource_subject(&saved), "memory((&a)[1])");
    }
}

#[cfg(test)]
mod program_binding_spelling_tests {
    use super::*;
    use crate::kernel::{BindingName, LocalBindingId, LocalFunctionId};

    fn declared(function: &LocalFunctionId, spelling: &str) -> BindingName {
        function.record_declaration_spelling(spelling, false);
        BindingName::Local(LocalBindingId::new(
            function.clone(),
            false,
            0,
            Some(spelling.into()),
        ))
    }

    /// A C local resolved to its declaration and named like a Click value
    /// is written `program::name` on every route, inside `at(...)` too:
    /// bare `iterations` there is the loop's pass count
    /// (`a_c_local_named_iterations_is_written_program_iterations.md`).
    #[test]
    fn a_declared_local_named_like_a_click_value_is_written_program_name() {
        let function = LocalFunctionId::new(None, "count".into());
        let spell = |name| describe_program_expression(&ProgramExpression::Variable(name));
        assert_eq!(
            spell(declared(&function, "iterations")),
            "program::iterations"
        );
        assert_eq!(spell(declared(&function, "count")), "count");
        assert_eq!(spell(BindingName::ContractResult), "result");
    }
}

#[cfg(test)]
mod member_array_element_tests {
    use super::*;
    use crate::kernel::BindingName;

    /// An element of a struct object's array member is spelled through the
    /// member, as the source reads it. The member's lowered pointer is the
    /// object itself; a byte view of it would print the object's value where
    /// its address is meant, which no frontend lowers back.
    #[test]
    fn a_struct_local_member_element_is_spelled_through_its_member() {
        // `b_vec.0[1]` as the parser lowers it for a Rust struct object: the
        // member's address is the object itself, narrowed to the member.
        let object = ProgramExpression::Variable(BindingName::Named("b_vec".into()));
        let read = SyntaxTerm::Index(
            Box::new(SyntaxTerm::Field {
                pointee_struct: None,
                base: Box::new(SyntaxTerm::ProgramExpression(object.clone())),
                field: "_0".into(),
                field_type: None,
                lowered: ProgramExpression::TypedLoad {
                    pointer: Box::new(ProgramExpression::Subobject {
                        pointer: Box::new(object),
                        width: 16,
                    }),
                    value_type: ProgramType::UInt32Array(4),
                    volatile: false,
                    pointee_constant: false,
                    access_class: None,
                    source: Default::default(),
                },
                offset_bytes: 0u32.into(),
            }),
            Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                crate::kernel::int32(1),
            ))),
        );
        let printed = describe_contract_expression(&read);
        assert!(printed.ends_with("_0[1]"), "{printed}");
        assert!(!printed.contains("load<"), "{printed}");
    }
}

#[cfg(test)]
mod typed_machine_operand_tests {
    use super::*;
    use crate::kernel::{KernelTerm, KernelType, MachineBinaryOp as Op, MachineIntegerType as Ty};

    /// A typed machine operation reads as its export reads, operand by
    /// operand, without exporting the operation.
    #[test]
    fn a_typed_machine_binary_reads_as_its_export_reads() {
        let _session = crate::kernel::VerificationSession::enter();
        let binding = ParameterBinding::default();
        let word = |ty: Ty, id: u64| {
            let program = match ty {
                Ty::Int32 => ProgramType::Int32,
                Ty::UInt32 => ProgramType::UInt32,
                Ty::Int64 => ProgramType::Int64,
                _ => ProgramType::UInt64,
            };
            KernelTerm::variable(KernelType::Program(program), Variable(id))
        };
        let written = KernelTerm::written_machine_operand_view(
            Ty::Int32,
            MachineOperandView::Old(&OldMachineTerm::legacy_cast(
                crate::kernel::MachineCastSpelling::UInt64From32,
                Box::new(OldMachineTerm::var(Variable(998_801))),
            )),
        );
        let mut roots = Vec::new();
        for (ty, op) in [
            (Ty::Int32, Op::Add),
            (Ty::Int32, Op::Subtract),
            (Ty::Int32, Op::Multiply),
            (Ty::UInt32, Op::Add),
            (Ty::Int64, Op::Multiply),
            (Ty::UInt64, Op::Subtract),
            (Ty::UInt64, Op::Add),
        ] {
            let leaf = KernelTerm::machine_binary_shared(
                ty,
                op,
                [
                    word(ty, 998_802),
                    KernelTerm::written_machine_literal(ty, 3),
                ],
            );
            let nested =
                KernelTerm::machine_binary_shared(ty, Op::Add, [leaf.clone(), word(ty, 998_803)]);
            roots.extend([leaf, nested]);
        }
        roots.push(KernelTerm::machine_binary_shared(
            Ty::Int32,
            Op::Subtract,
            [written, word(Ty::Int32, 998_804)],
        ));
        for root in roots {
            let operand = MachineOperandView::Shared(&root);
            let exported = operand.written_predicate_operand();
            assert_eq!(
                describe_machine_operand(operand, binding),
                describe_machine_operand(MachineOperandView::Old(&exported), binding),
                "{root:?}"
            );
        }
    }

    /// An element index from a base reads the same from the shared index as
    /// from the native one, including the base-cancelling shapes.
    #[test]
    fn a_shared_element_index_reads_as_the_native_index() {
        use crate::kernel::{Address, AddressOffset};
        let _session = crate::kernel::VerificationSession::enter();
        let binding = ParameterBinding::default();
        let k = || AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(998_831)), 4);
        let j = || AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(998_832)), 1);
        let c = AddressOffset::constant;
        let add = AddressOffset::raw_add;
        let at = |offset| Address::symbolic(Variable(998_830)).with_offset(offset);
        let pairs = [
            (at(c(12)), at(c(4))),
            (at(add(add(k(), j()), c(4))), at(add(j(), c(4)))),
            (at(add(add(c(8), k()), c(-4))), at(c(8))),
            (at(add(add(c(8), k()), c(4))), at(c(8))),
            (at(add(k(), j())), at(k())),
            (at(add(add(k(), c(16)), j())), at(add(k(), c(8)))),
        ];
        let mut compared = 0;
        for (pointer, base) in &pairs {
            for width in [1, 4, 8] {
                let native = pointer.element_index_from_base_with_width(base, width);
                let shared = pointer.shared_element_index_from_base_with_width(base, width);
                assert_eq!(
                    native.is_some(),
                    shared.is_some(),
                    "{pointer:?} from {base:?}"
                );
                if let (Some(native), Some(shared)) = (native, shared) {
                    compared += 1;
                    assert_eq!(
                        describe_machine_operand(MachineOperandView::Old(&native), binding),
                        describe_machine_operand(shared.operand_view(), binding),
                        "{pointer:?} from {base:?} at {width}"
                    );
                }
            }
        }
        assert!(compared >= pairs.len(), "{compared}");
    }
}
