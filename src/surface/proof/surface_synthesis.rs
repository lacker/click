use super::*;
use crate::kernel::binary_term;
use crate::kernel::{CompareRelation, MachineIntegerType, MachineOperandView, OverflowOperation};
use crate::kernel::{KernelTerm, MachineBinaryOp};
use crate::kernel::{MachineCastSpelling, cast_term};
use crate::kernel::{OffsetTree as _, OffsetView};

#[cfg(test)]
mod tests;

pub(super) mod folds;
mod matches;
mod pointer_indices;
mod pointer_names;
mod slices;
pub(in crate::surface) use slices::raise_program_slice_operation;

use crate::kernel::program_local_source_name as surface_local_name;
use crate::surface::diagnostics::has_surface_iterator_binding;

const SURFACE_SYNTHESIS_WORK_LIMIT: usize = 16_384;
pub(super) const SURFACE_SYNTHESIS_DEPTH_LIMIT: usize = 128;

#[derive(Clone, Copy)]
struct SurfaceSynthesisBudget {
    remaining_work: usize,
    depth: usize,
    exhausted_category: Option<&'static str>,
}

thread_local! {
    static STRUCTURAL_GOAL_SYNTHESIS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static SYNTHESIS_QUALIFIED_SOURCES: std::cell::RefCell<Option<SurfacePropositionMap>> = const { std::cell::RefCell::new(None) };
    static SYNTHESIS_ENTRY_STATE: std::cell::RefCell<Option<ExecutionState>> = const { std::cell::RefCell::new(None) };
    /// A second reference state, named by its own recorded program point selector
    /// rather than by `old(...)`. A loop back edge needs this: the iteration
    /// entry is neither the function entry nor the current state, and the
    /// ranking members compare the two ends of one iteration.
    static SYNTHESIS_REFERENCE_STATE: std::cell::RefCell<Option<(ExecutionState, ProgramPointSelector)>> = const { std::cell::RefCell::new(None) };
    /// The mints of the path the outermost proposition is raised against:
    /// where every part of it looks a model-field value's origin up.
    static SYNTHESIS_PATH_MINTS: std::cell::RefCell<Option<crate::kernel::MintLog>> = const { std::cell::RefCell::new(None) };
    /// The proof's recorded points. A load registered in a memory that
    /// neither the spelled state nor the entry state reads is spelled at the
    /// point whose memory reads it, found by
    /// [`RecordedStates::point_reading_memory`].
    static SYNTHESIS_RECORDED_POINTS: std::cell::RefCell<Option<RecordedStates>> = const { std::cell::RefCell::new(None) };
    static SURFACE_SYNTHESIS_BUDGET: std::cell::RefCell<Option<SurfaceSynthesisBudget>> =
        const { std::cell::RefCell::new(None) };
    static LAST_SURFACE_SYNTHESIS_EXHAUSTION: std::cell::Cell<Option<&'static str>> =
        const { std::cell::Cell::new(None) };
    static SYNTHESIS_ACTIVE_POINTERS: std::cell::RefCell<std::collections::HashSet<PointerSynthesisKey>> =
        std::cell::RefCell::new(std::collections::HashSet::new());
    static SURFACE_SYNTHESIS_BITVECTOR_NESTING: std::cell::Cell<usize> =
        const { std::cell::Cell::new(0) };
    /// The struct layouts synthesis may read memory through for the
    /// function under proof: its automatic struct-pointer locals and its
    /// `void *` parameters cast to a struct in the sidecar, each by C
    /// spelling. A generated obligation over memory reached through one of
    /// them (the loadability of `job->output[k]`, say) has no written
    /// spelling; this is what lets synthesis name that memory as the field
    /// read the source performs.
    static SYNTHESIS_STRUCT_OWNERS: std::cell::RefCell<Option<std::sync::Arc<SynthesisStructOwners>>> =
        const { std::cell::RefCell::new(None) };
    /// The names the source wrote for kernel quantifier binders, when the
    /// proposition being spelled came from lowering a written quantifier.
    /// A synthesized binder takes its written name instead of a generated
    /// generated one, so a proof focused on the synthesized goal names it
    /// the way the source did.
    static SYNTHESIS_BINDER_NAMES: std::cell::RefCell<Option<std::sync::Arc<BTreeMap<Variable, SurfaceBinder>>>> =
        const { std::cell::RefCell::new(None) };
}

/// Goal production uses only the selected term's indexed names. Speculative
/// local alias selection belongs to premise search, not every rewrite step.
pub(in crate::surface::proof) fn with_structural_goal_synthesis<T>(f: impl FnOnce() -> T) -> T {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            STRUCTURAL_GOAL_SYNTHESIS.with(|slot| slot.set(self.0));
        }
    }
    let _restore = Restore(STRUCTURAL_GOAL_SYNTHESIS.with(|slot| slot.replace(true)));
    f()
}

/// Runs `synthesize` with `names` as the written names of kernel quantifier
/// binders; see `SYNTHESIS_BINDER_NAMES`. A name is used only where it does
/// not collide with a parameter, a local, or an enclosing binder, and the
/// caller still validates the result by lowering it.
pub(in crate::surface) fn with_synthesis_binder_names<T>(
    names: &std::sync::Arc<BTreeMap<Variable, SurfaceBinder>>,
    synthesize: impl FnOnce() -> T,
) -> T {
    struct Restore(Option<std::sync::Arc<BTreeMap<Variable, SurfaceBinder>>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            SYNTHESIS_BINDER_NAMES.with(|slot| {
                slot.replace(self.0.take());
            });
        }
    }
    let _restore = Restore(SYNTHESIS_BINDER_NAMES.with(|slot| slot.replace(Some(names.clone()))));
    synthesize()
}

#[derive(Default)]
pub(in crate::surface) struct SynthesisStructOwners {
    locals: BTreeMap<crate::kernel::BindingName, crate::languages::interface::RecordLayout>,
    /// The function's struct layouts by tag: the fields a C name declared
    /// to point to one has.
    structs: crate::languages::c::syntax::DeclarationMap<crate::languages::interface::RecordLayout>,
    cast_parameters: BTreeMap<String, (String, crate::languages::interface::RecordLayout)>,
    callback_sources: std::sync::Arc<BTreeMap<crate::kernel::BindingName, syntax::CExpression>>,
    /// The function's global and static arrays by kernel and source name: the source name and
    /// declared shape an element read is spelled with.
    storage_arrays: BTreeMap<crate::kernel::BindingName, (crate::kernel::BindingName, Vec<u32>)>,
    storage_scalars: BTreeMap<Address, (crate::kernel::BindingName, ProgramType)>,
    /// The scalar fields of the function's global and static struct objects,
    /// by the address of the field: the object, the field and its type.
    storage_fields: BTreeMap<Address, StorageField>,
    /// Declaration spellings for kernel identifiers in retained C arguments.
    storage_source_names: BTreeMap<String, SyntaxTerm>,
}

/// A scalar field of a global or static struct object.
struct StorageField {
    object: crate::kernel::BindingName,
    field: String,
    offset: crate::kernel::LayoutOffset,
    ty: ProgramType,
}

/// Installs the function's struct owners for synthesis while the guard
/// lives, restoring the previous scope on drop.
pub(in crate::surface) struct LocalStructLayoutScope(Option<std::sync::Arc<SynthesisStructOwners>>);

impl LocalStructLayoutScope {
    pub(in crate::surface) fn enter(
        function: &crate::languages::interface::ImportedFunction,
        block: &FunctionBlock,
    ) -> Self {
        let locals = function
            .local_struct_pointers()
            .iter()
            .filter_map(|(local, struct_name)| {
                Some((local.clone(), function.structs().get(struct_name)?.clone()))
            })
            .collect::<BTreeMap<_, _>>();
        let cast_parameters = block
            .parameter_struct_casts()
            .iter()
            .filter_map(|(parameter, struct_name)| {
                Some((
                    parameter.clone(),
                    (
                        struct_name.clone(),
                        function.structs().get(struct_name)?.clone(),
                    ),
                ))
            })
            .collect::<BTreeMap<_, _>>();
        // The slot index names an array by its source name, or by its
        // kernel name where another object shadows the source name.
        let storage_arrays = function
            .global_arrays()
            .values()
            .filter_map(|array| {
                let spelling = (array.kernel_name().clone(), array.shape()?.to_vec());
                Some([
                    (array.kernel_name().clone(), spelling.clone()),
                    (array.name().into(), spelling),
                ])
            })
            .flatten()
            .chain(function.static_arrays().values().flat_map(|array| {
                let spelling = (array.kernel_name().clone(), array.shape().to_vec());
                [
                    (array.kernel_name().clone(), spelling.clone()),
                    (array.name().into(), spelling),
                ]
            }))
            .collect();
        let storage_scalars = function
            .globals()
            .values()
            .map(|global| {
                (
                    SymbolicMemory::global_pointer(global.kernel_name()),
                    (
                        global.kernel_name().clone(),
                        global.interface_type().to_kernel_type(),
                    ),
                )
            })
            .chain(function.static_locals().values().map(|local| {
                (
                    SymbolicMemory::static_pointer(function.name(), local.kernel_name()),
                    (
                        local.kernel_name().clone(),
                        local.interface_type().to_kernel_type(),
                    ),
                )
            }))
            .collect();
        let storage_fields = function
            .global_aggregates()
            .values()
            .map(|object| {
                (
                    SymbolicMemory::global_pointer(object.kernel_name()),
                    object.kernel_name(),
                    object.layout(),
                )
            })
            .chain(function.static_aggregates().values().map(|object| {
                (
                    SymbolicMemory::static_pointer(function.name(), object.kernel_name()),
                    object.kernel_name(),
                    object.layout(),
                )
            }))
            .flat_map(|(pointer, object, layout)| {
                layout
                    .fields()
                    .iter()
                    .filter(|(_, field)| {
                        field.struct_name().is_none() && field.union_name().is_none()
                    })
                    .map(move |(name, field)| {
                        (
                            pointer.offset_by_layout(field.offset()),
                            StorageField {
                                object: object.clone(),
                                field: name.clone(),
                                offset: field.offset(),
                                ty: field.interface_type().to_kernel_type(),
                            },
                        )
                    })
                    .collect::<Vec<_>>()
            })
            .collect();
        let storage_source_names = function
            .globals()
            .values()
            .map(|object| (object.kernel_name(), object.name()))
            .chain(
                function
                    .global_arrays()
                    .values()
                    .map(|object| (object.kernel_name(), object.name())),
            )
            .chain(
                function
                    .global_aggregates()
                    .values()
                    .map(|object| (object.kernel_name(), object.name())),
            )
            .chain(
                function
                    .global_aggregate_arrays()
                    .values()
                    .map(|object| (object.kernel_name(), object.name())),
            )
            .chain(
                function
                    .static_locals()
                    .values()
                    .map(|object| (object.kernel_name(), object.name())),
            )
            .chain(
                function
                    .static_arrays()
                    .values()
                    .map(|object| (object.kernel_name(), object.name())),
            )
            .chain(
                function
                    .static_aggregates()
                    .values()
                    .map(|object| (object.kernel_name(), object.name())),
            )
            .filter_map(|(kernel, source)| {
                Some((
                    kernel.named()?.to_owned(),
                    SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                        (source.to_owned()).into(),
                    )),
                ))
            })
            .collect();
        let owners = SynthesisStructOwners {
            storage_source_names,
            storage_scalars,
            storage_fields,
            locals,
            structs: function.structs().clone(),
            cast_parameters,
            callback_sources: function.callback_statement_sources().clone(),
            storage_arrays,
        };
        Self(SYNTHESIS_STRUCT_OWNERS.with(|slot| slot.replace(Some(std::sync::Arc::new(owners)))))
    }
}

/// Restore declaration names in one retained call argument. This traverses
/// only that argument and performs indexed name lookups; it never synthesizes
/// an alias from facts or memory history.
pub(in crate::surface) fn source_c_argument(argument: &ProgramExpression) -> ProgramExpression {
    SYNTHESIS_STRUCT_OWNERS.with(|slot| {
        let owners = slot.borrow();
        let owners = owners
            .as_ref()
            .expect("call argument has a function source scope");
        crate::surface::lowering::substitute_program_expression(
            argument,
            &owners.storage_source_names,
        )
        .expect("declaration names are C fragments")
    })
}

pub(in crate::surface) fn callback_source_name(name: &str) -> Option<String> {
    SYNTHESIS_STRUCT_OWNERS.with(|slot| {
        let owners = slot.borrow();
        let expression = owners.as_ref()?.callback_sources.get(&name.into())?;
        Some(crate::surface::diagnostics::describe_callback_source(
            expression,
        ))
    })
}

impl Drop for LocalStructLayoutScope {
    fn drop(&mut self) {
        SYNTHESIS_STRUCT_OWNERS.with(|slot| {
            slot.replace(self.0.take());
        });
    }
}

/// One object synthesis may spell field reads through: how its pointer is
/// written, the pointer's value here, and the struct layout at that value.
struct StructOwner {
    base: ProgramExpression,
    pointer: crate::kernel::Pointer,
    layout: crate::languages::interface::RecordLayout,
}

/// The cast `void *` parameters, with their argument values, and the
/// struct-pointer locals present in this state. Declared struct-pointer
/// parameters keep their own parameter-based spelling paths.
fn struct_owners(
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Vec<StructOwner> {
    let Some(owners) = SYNTHESIS_STRUCT_OWNERS.with(|slot| slot.borrow().clone()) else {
        return Vec::new();
    };
    let mut found = Vec::new();
    for (parameter, argument) in parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
    {
        let (Some((struct_name, layout)), Some(base)) = (
            owners.cast_parameters.get(parameter.name()),
            argument.pointer_literal(),
        ) else {
            continue;
        };
        found.push(StructOwner {
            base: ProgramExpression::Cast {
                expression: Box::new(ProgramExpression::Variable(
                    crate::surface::surface_parameter_binding(parameter.binding_name()),
                )),
                target_type: ProgramType::Int32Pointer,
                integer_mode: crate::kernel::IntegerCastMode::Standard,
                pointee_struct: Some(struct_name.clone()),
                pointee_struct_size: Some(layout.size_bytes()),
                pointee_volatile: false,
                pointee_constant: false,
                explicit_qualification: false,
            },
            pointer: base.clone(),
            layout: layout.clone(),
        });
    }
    for (name, value) in state.locals().object_values() {
        // A C name declared to point to a struct reads that struct's fields,
        // whatever its value's carrier (`PointerElement::of_name`).
        let layout = match declared_stride(name) {
            DeclaredStride::Struct(tag) => owners.structs.get(tag),
            _ => owners.locals.get(name),
        };
        if let (Some(layout), Some(base)) = (layout, value.pointer()) {
            found.push(StructOwner {
                base: ProgramExpression::Variable(surface_local_name(name)),
                pointer: base.clone(),
                layout: layout.clone(),
            });
        }
    }
    found
}

/// A program parameter or local raised as a Surface operand: `program::name`
/// where its name is also a Click value (`result`, `iterations`), so it
/// lowers to the program's binding rather than that value; otherwise the
/// C expression itself. Only a caller that knows `expression` names a
/// program binding uses this: the same name can also carry the contract
/// result.
fn program_operand(expression: ProgramExpression) -> SyntaxTerm {
    match &expression {
        ProgramExpression::Variable(name) if crate::surface::is_click_value_name(name.clone()) => {
            SyntaxTerm::ProgramBinding(name.to_string())
        }
        _ => SyntaxTerm::ProgramExpression(expression),
    }
}

fn owner_field_pointer(
    base: &ProgramExpression,
    offset: impl Into<crate::kernel::LayoutOffset>,
) -> ProgramExpression {
    let offset = offset.into();
    if offset.bytes() == Some(0) {
        base.clone()
    } else {
        ProgramExpression::PointerOffsetBytes {
            pointer: Box::new(base.clone()),
            bytes: offset,
        }
    }
}

/// The address the parser lowers a written member read `base->field` to:
/// the field's place, narrowed to the field as the C frontend's member
/// address is. A raised field read lowers through this address, so it must
/// be the parser's; a pointer converted from the field's word checks its
/// complete read against it.
fn owner_member_pointer(
    base: &ProgramExpression,
    field: &crate::languages::interface::RecordField,
) -> ProgramExpression {
    let pointer = owner_field_pointer(base, field.offset_bytes());
    if field.byte_width() == 0 {
        return pointer;
    }
    ProgramExpression::Subobject {
        pointer: Box::new(pointer),
        width: field.byte_width(),
    }
}

/// A range base synthesis can name: a parameter or local by its spelling,
/// or a pointer field read through a struct-pointer parameter or local.
struct NamedRangeBase {
    lowered: ProgramExpression,
    surface: SyntaxTerm,
    pointer: crate::kernel::Pointer,
    width: u32,
}

fn range_struct_owners(
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Vec<StructOwner> {
    let mut owners: Vec<StructOwner> = Vec::new();
    for (parameter, argument) in parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
    {
        // A parameter's name spells its entry value only while its local
        // still holds that value; a loop that reassigns it holds another.
        let name = crate::surface::surface_parameter_binding(parameter.binding_name());
        if !parameter_names_its_argument(&name, argument, state) {
            continue;
        }
        if let (Some(layout), Some(base)) = (
            parameter
                .pointee_struct_layout()
                .or_else(|| parameter.struct_layout()),
            argument.pointer_literal(),
        ) && parameter_names_its_argument(
            &crate::surface::surface_parameter_binding(parameter.binding_name()),
            argument,
            state,
        ) {
            owners.push(StructOwner {
                base: ProgramExpression::Variable(name),
                pointer: base.clone(),
                layout: layout.clone(),
            });
        }
    }
    owners.extend(struct_owners(parameter_binding, state));
    owners
}

/// Spell a byte span inside a declared struct as an exact field slot. A
/// shorter span excludes the field's padding, so it needs an explicit byte
/// pointer instead; a range on the struct pointer would count whole structs.
fn synthesize_struct_loadable_segment(
    base: &Address,
    bytes: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxProposition> {
    let bytes = bytes.word32_constant()?;
    for owner in range_struct_owners(parameter_binding, state) {
        let Some(start) = base
            .shared_element_index_from_base_with_width(&owner.pointer, 1)
            .and_then(|index| index.operand_view().word32_constant())
        else {
            continue;
        };
        let Some(end) = start
            .checked_add(bytes)
            .filter(|end| *end <= owner.layout.size_bytes())
        else {
            continue;
        };
        for (name, field) in owner.layout.fields() {
            if start != field.offset_bytes() {
                continue;
            }
            let slot_end = owner
                .layout
                .fields()
                .values()
                .map(crate::languages::interface::RecordField::offset_bytes)
                .filter(|offset| *offset > field.offset_bytes())
                .min()
                .unwrap_or_else(|| owner.layout.size_bytes());
            if end != slot_end
                || field.array_shape().is_some()
                || field.struct_name().is_some()
                || field.union_name().is_some()
            {
                continue;
            }
            let width = match field.interface_type() {
                InterfaceType::Char(_) | InterfaceType::UInt8 | InterfaceType::Int8 => 1,
                InterfaceType::Int16 | InterfaceType::UInt16 => 2,
                InterfaceType::Int64(_) | InterfaceType::UInt64(_) | InterfaceType::Float64 => 8,
                _ => 4,
            };
            if !start.is_multiple_of(width) || !end.is_multiple_of(width) {
                continue;
            }
            return Some(SyntaxProposition::Loadable {
                segment: ContractSegment {
                    uninitialized: false,
                    state: ContractSegmentState::Current,
                    base: owner.base,
                    start: ProgramExpression::value(int32(start / width)),
                    end: ProgramExpression::value(int32(end / width)),
                    surface: ContractSegmentSurface::Field {
                        value_bytes: Some(width),
                        base: None,
                        name: name.clone(),
                        element_width: Some(width),
                        element_type: Some(field.interface_type().to_kernel_type()),
                    },
                },
            });
        }
        let cast = ProgramExpression::Cast {
            expression: Box::new(owner.base),
            target_type: ProgramType::UInt8Pointer,
            integer_mode: crate::kernel::IntegerCastMode::Standard,
            pointee_struct: None,
            pointee_struct_size: None,
            pointee_volatile: false,
            pointee_constant: false,
            explicit_qualification: false,
        };
        let start = ProgramExpression::value(int32(start));
        let end = ProgramExpression::value(int32(end));
        return Some(SyntaxProposition::Loadable {
            segment: ContractSegment {
                uninitialized: false,
                state: ContractSegmentState::Current,
                base: cast.clone(),
                start: start.clone(),
                end: end.clone(),
                surface: ContractSegmentSurface::Range {
                    base: SyntaxTerm::ProgramExpression(cast),
                    start: SyntaxTerm::ProgramExpression(start),
                    end: SyntaxTerm::ProgramExpression(end),
                },
            },
        });
    }
    None
}

/// Pointer-typed fields of struct-pointer parameters and locals whose cell
/// currently holds a data pointer, spelled as the field read. The struct
/// layouts come from the parameter declarations and the installed local
/// layout scope; the pointer values come from this state's memory.
fn field_pointer_bases(
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Vec<NamedRangeBase> {
    let owners = range_struct_owners(parameter_binding, state);
    let mut bases = Vec::new();
    for owner in owners {
        for (field_name, field) in owner.layout.fields() {
            let value_type = field.interface_type().to_kernel_type();
            let Some(width) = value_type.pointee_type().map(ProgramType::byte_width) else {
                continue;
            };
            if width == 0 {
                continue;
            }
            let field_pointer = owner.pointer.offset_by_bytes(field.offset_bytes());
            let loaded = match state.memory().load(&field_pointer) {
                ExpressionOutcome::Value(ProgramValue::Pointer(loaded)) => loaded,
                // Contract memory can keep a pointer field as the
                // pointer-width load of the field: the pointer it names is
                // that read.
                ExpressionOutcome::Value(ProgramValue::Int32(value)) => {
                    let Some(pointer) = Address::loaded(&value) else {
                        continue;
                    };
                    let ProgramValue::Pointer(loaded) =
                        ProgramValue::typed_pointer(pointer, value_type)
                    else {
                        continue;
                    };
                    loaded
                }
                _ => continue,
            };
            let lowered = ProgramExpression::TypedLoad {
                pointer: Box::new(owner_member_pointer(&owner.base, field)),
                value_type,
                volatile: false,
                pointee_constant: false,
                access_class: None,
                source: Default::default(),
            };
            bases.push(NamedRangeBase {
                surface: SyntaxTerm::Field {
                    pointee_struct: None,
                    base: Box::new(SyntaxTerm::ProgramExpression(owner.base.clone())),
                    field: field_name.clone(),
                    field_type: Some(field.interface_type()),
                    lowered: lowered.clone(),
                    offset_bytes: field.offset_bytes().into(),
                },
                lowered,
                pointer: loaded,
                width,
            });
        }
    }
    bases
}

fn named_range_bases(
    parameter_binding: ParameterBinding<'_>,
    state: Option<&ExecutionState>,
    full_state: &ExecutionState,
) -> Vec<NamedRangeBase> {
    let mut bases = named_pointer_bases(parameter_binding, state)
        .map(|(lowered, pointer, width)| NamedRangeBase {
            surface: SyntaxTerm::ProgramExpression(lowered.clone()),
            lowered,
            pointer,
            width,
        })
        .collect::<Vec<_>>();
    bases.extend(field_pointer_bases(parameter_binding, full_state));
    bases
}

pub(super) struct QualifiedSynthesisScope(Option<SurfacePropositionMap>);

impl QualifiedSynthesisScope {
    pub(super) fn enter(sources: &SurfacePropositionMap) -> Self {
        Self(SYNTHESIS_QUALIFIED_SOURCES.with(|slot| slot.replace(Some(sources.clone()))))
    }
}

impl Drop for QualifiedSynthesisScope {
    fn drop(&mut self) {
        SYNTHESIS_QUALIFIED_SOURCES.with(|slot| slot.replace(self.0.take()));
    }
}

struct SynthesisEntryScope(Option<ExecutionState>);
impl Drop for SynthesisEntryScope {
    fn drop(&mut self) {
        SYNTHESIS_ENTRY_STATE.with(|slot| {
            slot.replace(self.0.take());
        });
    }
}

pub(in crate::surface) fn synthesize_surface_proposition_at_entry_and_post(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    entry: &ExecutionState,
    post: &ExecutionState,
) -> Option<SyntaxProposition> {
    let _entry =
        SynthesisEntryScope(SYNTHESIS_ENTRY_STATE.with(|slot| slot.replace(Some(entry.clone()))));
    synthesize_surface_proposition(proposition, parameter_binding, post)
}

/// [`synthesize_surface_value`] at `state`, spelling a value only the
/// function's entry holds as `old(...)`.
pub(in crate::surface) fn synthesize_surface_value_at_entry_and_post(
    value: &ProgramValue,
    parameter_binding: ParameterBinding<'_>,
    entry: Option<&ExecutionState>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    let _entry = entry.map(|entry| {
        SynthesisEntryScope(SYNTHESIS_ENTRY_STATE.with(|slot| slot.replace(Some(entry.clone()))))
    });
    synthesize_surface_value(value, parameter_binding, state)
}

/// [`synthesize_surface_proposition_at_entry_and_post`] with names for
/// bound variables.
pub(in crate::surface) fn synthesize_surface_proposition_at_entry_post_with_bound_variable_names(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    entry: &ExecutionState,
    post: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let _entry =
        SynthesisEntryScope(SYNTHESIS_ENTRY_STATE.with(|slot| slot.replace(Some(entry.clone()))));
    synthesize_surface_proposition_with_bound_variable_names(
        proposition,
        parameter_binding,
        post,
        bound_variables,
    )
}

/// As above, plus one further reference state addressed by a recorded
/// program point selector. A value the current state no longer holds but the
/// state state does reads as `at(<selector>, name)`, which is the same
/// spelling loop-body premises already use, so the synthesized form lowers
/// back to exactly this term at the state the selector names.
pub(in crate::surface) fn synthesize_surface_proposition_at_entry_post_and_state(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    entry: &ExecutionState,
    post: &ExecutionState,
    retained_state: Option<(&ExecutionState, &ProgramPointSelector)>,
) -> Option<SyntaxProposition> {
    let _state = SynthesisReferenceStateScope(SYNTHESIS_REFERENCE_STATE.with(|slot| {
        slot.replace(retained_state.map(|(state, selector)| (state.clone(), selector.clone())))
    }));
    synthesize_surface_proposition_at_entry_and_post(proposition, parameter_binding, entry, post)
}

struct SynthesisReferenceStateScope(Option<(ExecutionState, ProgramPointSelector)>);
impl Drop for SynthesisReferenceStateScope {
    fn drop(&mut self) {
        SYNTHESIS_REFERENCE_STATE.with(|slot| {
            slot.replace(self.0.take());
        });
    }
}

/// Holds the raised state's mints for the outermost proposition, so every
/// part of it looks origins up on that one path.
struct SynthesisPathMintsScope(bool);

impl SynthesisPathMintsScope {
    fn enter_outermost(state: &ExecutionState) -> Self {
        Self(SYNTHESIS_PATH_MINTS.with(|slot| {
            let mut slot = slot.borrow_mut();
            slot.is_none()
                .then(|| *slot = Some(state.mint_log().clone()))
                .is_some()
        }))
    }
}

impl Drop for SynthesisPathMintsScope {
    fn drop(&mut self) {
        if self.0 {
            SYNTHESIS_PATH_MINTS.with(|slot| slot.borrow_mut().take());
        }
    }
}

/// The origin of a minted model-field value, where it was minted: one
/// lookup in the mint log of the state the outermost proposition is raised
/// against, which holds every mint the proposition names. `at(...)` changes
/// which state memory reads use, not where origins are looked up. A term
/// raised outside a proposition is its own outermost raise.
fn model_field_origin_on_path(
    variable: Variable,
    state: &ExecutionState,
) -> Option<crate::kernel::model_fields::ModelFieldOrigin> {
    SYNTHESIS_PATH_MINTS.with(|slot| match slot.borrow().as_ref() {
        Some(path) => path.origin(variable).cloned(),
        None => state.model_field_origin(variable).cloned(),
    })
}

/// Spells loads registered at the proof's recorded points while alive.
pub(in crate::surface) struct SynthesisRecordedPointsScope(Option<RecordedStates>);

impl SynthesisRecordedPointsScope {
    pub(in crate::surface) fn enter(points: &RecordedStates) -> Self {
        Self(SYNTHESIS_RECORDED_POINTS.with(|slot| slot.replace(Some(points.clone()))))
    }
}

impl Drop for SynthesisRecordedPointsScope {
    fn drop(&mut self) {
        SYNTHESIS_RECORDED_POINTS.with(|slot| {
            slot.replace(self.0.take());
        });
    }
}

/// The recorded state at a read's version point, and the read of the same
/// cell there: the point names the read, so its selector spells it.
fn recorded_point_of_load(
    read: &OldMachineTerm,
) -> Option<(ProgramPointSelector, ExecutionState, OldMachineTerm)> {
    let OldMachineTerm::MemoryLoad(point, _, _) = read else {
        return None;
    };
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        use crate::surface::proof::raise_lower_audit::note_reason;
        let slot = slot.borrow();
        let points = slot.as_ref()?;
        let Some(selector) = point.id().and_then(|id| points.point_name(id)) else {
            note_reason(|| "point read: its version point has no name".to_string());
            return None;
        };
        let Some(state) = points.get_exact(selector) else {
            note_reason(|| "point read: its named point has no recorded state".to_string());
            return None;
        };
        let load = state
            .program_point()
            .names_read_view(point)
            .then(|| scalar_read_in_state(read, state))
            .flatten();
        let Some(load) = load else {
            note_reason(|| {
                "point read: the recorded state at its point selects another version".to_string()
            });
            return None;
        };
        Some((selector.clone(), state.clone(), load))
    })
}

/// An indexed algebraic load names the value held by a local at its
/// defining write. Check the local's read before offering its spelling.
fn synthesize_point_held_value(
    ty: &crate::kernel::AlgebraicType,
    point: &crate::kernel::ProgramPoint,
    pointer: &Address,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    let raise = |selected: &ExecutionState| {
        let name = selected.locals().name_for_slot(pointer)?;
        let ProgramValue::Parameter(held) = selected.held_local_value(name)? else {
            return None;
        };
        let crate::kernel::AlgebraicTermNode::MemoryLoad {
            point: held_point,
            pointer: held_pointer,
        } = &held.node
        else {
            return None;
        };
        (&held.algebraic_type == ty && held_point == point && held_pointer.as_ref() == pointer)
            .then(|| SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.clone())))
    };
    raise(state).or_else(|| synthesize_at_program_point(point, state, raise))
}

fn synthesize_point_algebraic_read(
    ty: &crate::kernel::AlgebraicType,
    point: &crate::kernel::ProgramPoint,
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    synthesize_point_held_value(ty, point, pointer, state).or_else(|| {
        if !ty.rigid {
            return None;
        }
        synthesize_point_read(
            point,
            pointer,
            ProgramType::Parameter(crate::kernel::TypeParameterName::of(ty)),
            parameter_binding,
            state,
            bound_variables,
        )
    })
}

/// The name of the local that keeps `term` in its object at `pointer`, in
/// `state`: a borrowed Rust enum local `o` read there is spelled `o`. The
/// local's name reads its object at the point it was last written
/// ([`ExecutionState::held_local_value`]), so it spells exactly that read.
fn synthesize_held_value_local(
    term: &crate::kernel::AlgebraicTerm,
    pointer: &Address,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    let (name, _, _) = state.locals().held_value_locals().find(|(_, _, slot)| {
        crate::instrumentation::record_deterministic_work(1);
        *slot == pointer
    })?;
    matches!(state.held_local_value(name), Some(ProgramValue::Parameter(held)) if held.as_ref() == term)
        .then(|| SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.clone())))
}

/// `at(point, o)` for a read of a held-value local's object that no nearer
/// state names: the recorded point whose memory reads that version.
fn synthesize_recorded_held_value_local(
    term: &crate::kernel::AlgebraicTerm,
    pointer: &Address,
) -> Option<SyntaxTerm> {
    let crate::kernel::AlgebraicTermNode::MemoryLoad {
        point: memory,
        pointer: _address,
    } = &term.node
    else {
        return None;
    };
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let slot = slot.borrow();
        let (selector, recorded) = slot.as_ref()?.point_naming_read(memory)?;
        Some(SyntaxTerm::At {
            selector: selector.clone(),
            expression: Box::new(synthesize_held_value_local(term, pointer, recorded)?),
        })
    })
}

/// `at(point, read)` for a load variable no nearer state names.
fn synthesize_load_at_recorded_point(
    variable: &Variable,
    parameter_binding: ParameterBinding<'_>,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let read = crate::kernel::registered_load_term_for_variable(variable)?;
    synthesize_read_at_recorded_point(&read, parameter_binding, bound_variables)
}

fn synthesize_read_at_recorded_point(
    read: &OldMachineTerm,
    parameter_binding: ParameterBinding<'_>,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let (selector, state, load) = recorded_point_of_load(read)?;
    let expression =
        synthesize_surface_bitvector(&load, parameter_binding, &state, bound_variables)?;
    Some(SyntaxTerm::At {
        selector,
        expression: Box::new(expression),
    })
}

/// The `at(<selector>, name)` spelling of a term the state state's own
/// scalar local holds exactly. Only a term the current state cannot name
/// reaches this, so the state spelling never shadows a current name.
fn synthesize_state_local(term: &OldMachineTerm) -> Option<SyntaxTerm> {
    SYNTHESIS_REFERENCE_STATE.with(|slot| {
        let slot = slot.borrow();
        let (state, selector) = slot.as_ref()?;
        let name = state.locals().names_holding_integer(term).find(|name| {
            state.locals().get(*name).is_some_and(|value| {
                crate::kernel::MachineIntegerType::from_program_type(value.program_type()).is_some()
            })
        })?;
        if !has_surface_iterator_binding(name) {
            return None;
        }
        if let Some(result) = SYNTHESIS_RECORDED_POINTS.with(|slot| {
            slot.borrow().as_ref()?.call_capture_expression(
                name,
                state.locals().get(name)?,
                Some(selector),
            )
        }) {
            return Some(result);
        }
        Some(SyntaxTerm::At {
            selector: selector.clone(),
            expression: Box::new(if crate::surface::is_click_value_name(name) {
                SyntaxTerm::ProgramBinding(name.to_string())
            } else {
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(surface_local_name(name)))
            }),
        })
    })
}

/// The `at(point, name)` spelling of a term a scalar local held at a
/// recorded point: the point where the value was introduced, found in one
/// index lookup. Only a term no nearer state names reaches this.
fn synthesize_recorded_local(term: &OldMachineTerm) -> Option<SyntaxTerm> {
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let slot = slot.borrow();
        let points = slot.as_ref()?;
        let (selector, name, state) = points.point_naming_integer(term)?;
        if !has_surface_iterator_binding(name) {
            return None;
        }
        if let Some(result) = state
            .locals()
            .get(name)
            .and_then(|value| points.call_capture_expression(name, value, Some(selector)))
        {
            return Some(result);
        }
        Some(SyntaxTerm::At {
            selector: selector.clone(),
            expression: Box::new(if crate::surface::is_click_value_name(name) {
                SyntaxTerm::ProgramBinding(name.to_string())
            } else {
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(surface_local_name(name)))
            }),
        })
    })
}

/// `at(point, e)` for a term a memory cell held at a recorded point, where
/// `e` spells it in that point's state: the field or element it is there.
/// The recorded points are cleared for the inner spelling, so it never
/// nests.
fn synthesize_recorded_cell_value(
    term: &OldMachineTerm,
    parameter_binding: ParameterBinding<'_>,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let candidates = SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let slot = slot.borrow();
        Some(
            slot.as_ref()?
                .points_holding_cell_integer(term)
                .map(|(selector, state)| (selector.clone(), state.clone()))
                .collect::<Vec<_>>(),
        )
    })?;
    if candidates.is_empty() {
        return None;
    }
    let points = SYNTHESIS_RECORDED_POINTS.with(|slot| slot.replace(None));
    let spelled = candidates.into_iter().find_map(|(selector, state)| {
        Some(SyntaxTerm::At {
            selector,
            expression: Box::new(synthesize_surface_bitvector(
                term,
                parameter_binding,
                &state,
                bound_variables,
            )?),
        })
    });
    SYNTHESIS_RECORDED_POINTS.with(|slot| slot.replace(points));
    spelled
}

struct SurfaceSynthesisScope(Option<SurfaceSynthesisBudget>);

impl SurfaceSynthesisScope {
    fn enter() -> Self {
        LAST_SURFACE_SYNTHESIS_EXHAUSTION.with(|last| last.set(None));
        let previous = SURFACE_SYNTHESIS_BUDGET.with(|slot| {
            slot.replace(Some(SurfaceSynthesisBudget {
                remaining_work: SURFACE_SYNTHESIS_WORK_LIMIT,
                depth: 0,
                exhausted_category: None,
            }))
        });
        Self(previous)
    }
}

impl Drop for SurfaceSynthesisScope {
    fn drop(&mut self) {
        let exhausted = SURFACE_SYNTHESIS_BUDGET.with(|slot| {
            let current = slot.replace(self.0.take());
            current.and_then(|budget| budget.exhausted_category)
        });
        if exhausted.is_some() {
            LAST_SURFACE_SYNTHESIS_EXHAUSTION.with(|last| last.set(exhausted));
        }
    }
}

struct SurfaceSynthesisFrame {
    counted: bool,
}

// Spelling an offset may ask for the address currently being spelled.
// Reject that candidate edge; another local can still name the pointer.
#[derive(Clone, Eq, PartialEq, Hash)]
struct PointerSynthesisKey {
    pointer: Address,
    state: usize,
    parameters: usize,
    arguments: usize,
    bound_variables: usize,
}

struct SurfacePointerFrame(PointerSynthesisKey);

impl SurfacePointerFrame {
    fn enter(
        pointer: &Address,
        parameter_binding: ParameterBinding<'_>,
        state: &ExecutionState,
        bound_variables: &BTreeMap<Variable, SurfaceBinder>,
    ) -> Option<Self> {
        // All borrowed inputs remain live for this frame. Their addresses
        // distinguish state and binder environments without cloning or
        // structurally hashing the surrounding proof state.
        crate::instrumentation::record_deterministic_work(1);
        let key = PointerSynthesisKey {
            pointer: pointer.clone(),
            state: state as *const _ as usize,
            parameters: parameter_binding.parameters.as_ptr() as usize,
            arguments: parameter_binding.arguments.as_ptr() as usize,
            bound_variables: bound_variables as *const _ as usize,
        };
        SYNTHESIS_ACTIVE_POINTERS
            .with(|active| active.borrow_mut().insert(key.clone()).then(|| Self(key)))
    }
}

impl Drop for SurfacePointerFrame {
    fn drop(&mut self) {
        SYNTHESIS_ACTIVE_POINTERS.with(|active| {
            active.borrow_mut().remove(&self.0);
        });
    }
}

struct SurfaceBitvectorFrame {
    outermost: bool,
}

impl SurfaceBitvectorFrame {
    fn enter() -> Self {
        let outermost = SURFACE_SYNTHESIS_BITVECTOR_NESTING.with(|depth| {
            let outermost = depth.get() == 0;
            depth.set(depth.get() + 1);
            outermost
        });
        Self { outermost }
    }

    fn is_outermost(&self) -> bool {
        self.outermost
    }
}

impl Drop for SurfaceBitvectorFrame {
    fn drop(&mut self) {
        SURFACE_SYNTHESIS_BITVECTOR_NESTING.with(|depth| {
            depth.set(depth.get().saturating_sub(1));
        });
    }
}

impl SurfaceSynthesisFrame {
    fn enter(category: &'static str) -> Option<Self> {
        let counted = SURFACE_SYNTHESIS_BUDGET.with(|slot| {
            let mut slot = slot.borrow_mut();
            let Some(budget) = slot.as_mut() else {
                return Some(false);
            };
            if budget.remaining_work == 0 || budget.depth >= SURFACE_SYNTHESIS_DEPTH_LIMIT {
                budget.exhausted_category.get_or_insert(category);
                return None;
            }
            budget.remaining_work -= 1;
            budget.depth += 1;
            Some(true)
        })?;
        Some(Self { counted })
    }
}

impl Drop for SurfaceSynthesisFrame {
    fn drop(&mut self) {
        if self.counted {
            SURFACE_SYNTHESIS_BUDGET.with(|slot| {
                if let Some(budget) = slot.borrow_mut().as_mut() {
                    budget.depth = budget.depth.saturating_sub(1);
                }
            });
        }
    }
}

fn consume_surface_synthesis_work(category: &'static str) -> bool {
    SURFACE_SYNTHESIS_BUDGET.with(|slot| {
        let mut slot = slot.borrow_mut();
        let Some(budget) = slot.as_mut() else {
            return true;
        };
        if budget.remaining_work == 0 {
            budget.exhausted_category.get_or_insert(category);
            return false;
        }
        budget.remaining_work -= 1;
        true
    })
}

fn record_surface_synthesis_exhaustion(category: &'static str) {
    SURFACE_SYNTHESIS_BUDGET.with(|slot| {
        if let Some(budget) = slot.borrow_mut().as_mut() {
            budget.exhausted_category.get_or_insert(category);
        }
    });
}

fn bitvector_term_exceeds_depth_limit(root: &OldMachineTerm) -> bool {
    BitvectorDepth::default().written_depth(root, 0).is_none()
}

#[derive(Default)]
struct BitvectorDepth {
    // A subtree's height is independent of the path that reached it.
    heights: std::collections::HashMap<u64, usize>,
}

impl BitvectorDepth {
    fn scaled_index_depth(
        &mut self,
        offset: &impl crate::kernel::OffsetTree,
        parent_depth: usize,
    ) -> Option<usize> {
        match offset.view() {
            OffsetView::Int32Scaled { index, .. } | OffsetView::Int64Scaled { index, .. } => {
                let depth = parent_depth + 1;
                match index.shared_operand() {
                    Some(root) => self.shared_depth(root, depth),
                    None => self.written_depth(index.structural_value(), depth),
                }
            }
            _ => Some(parent_depth),
        }
    }

    fn shared_depth(&mut self, root: &crate::kernel::KernelTerm, depth: usize) -> Option<usize> {
        use crate::kernel::KernelTermNode as N;

        let limit = SURFACE_SYNTHESIS_DEPTH_LIMIT - 1;
        if depth >= limit {
            return None;
        }
        if let Some(height) = self.heights.get(&root.id()) {
            let deepest = depth + height;
            return (deepest < limit).then_some(deepest);
        }
        crate::instrumentation::record_deterministic_work(1);
        // This guard bounds machine-word synthesis. Conditions and mathematical
        // Integers have their own synthesis frames, as they do for written words.
        let children: &[_] = match root.node() {
            N::MachineIf { arguments } => &arguments[1..],
            N::MachineCast { operand, .. }
            | N::MachineUnary { operand, .. }
            | N::FloatConvert { operand, .. }
            | N::FloatNegate { operand } => std::slice::from_ref(operand),
            N::MachineBinary { arguments, .. } | N::FloatBinary { arguments, .. } => arguments,
            N::Fold(fold) => &fold.arguments,
            N::MachineWordCall { arguments, .. } => arguments,
            N::BoolCast { .. }
            | N::IntegerToMachine { .. }
            | N::ApplicationCount(_)
            | N::ThreadHandle(_)
            | N::Variable(_)
            | N::MachineLiteral(_)
            | N::Call { .. }
            | N::Match(_) => &[],
            _ => {
                let deepest = match root.node() {
                    N::MemoryLoad { address, .. } | N::IntegerAddress { address, .. } => {
                        self.scaled_index_depth(address.offset(), depth)?
                    }
                    N::FloatRead(read) => {
                        self.scaled_index_depth(read.parts().1.offset(), depth)?
                    }
                    N::MachineObservation { operand, .. } => self.shared_depth(operand, depth)?,
                    _ => match root
                        .retained_machine_input()
                        .or_else(|| root.written_machine_input())
                    {
                        Some(word) => self.written_depth(word, depth)?,
                        None => depth,
                    },
                };
                self.heights.insert(root.id(), deepest - depth);
                return Some(deepest);
            }
        };
        let mut deepest = depth;
        for child in children {
            deepest = deepest.max(self.shared_depth(child, depth + 1)?);
        }
        self.heights.insert(root.id(), deepest - depth);
        Some(deepest)
    }

    fn written_depth(&mut self, root: &OldMachineTerm, depth: usize) -> Option<usize> {
        let mut deepest = depth;
        let mut pending = vec![(root, depth)];
        while let Some((term, depth)) = pending.pop() {
            if depth >= SURFACE_SYNTHESIS_DEPTH_LIMIT.saturating_sub(1) {
                return None;
            }
            deepest = deepest.max(depth);
            match term {
                OldMachineTerm::SharedLeaf(_) | OldMachineTerm::PureApplicationCount(_) => {}
                crate::kernel::binary_machine_term!(left, right) => {
                    pending.push((left, depth + 1));
                    pending.push((right, depth + 1));
                }
                OldMachineTerm::FloatArithmetic(operation) => {
                    for child in operation.operands() {
                        deepest = deepest.max(self.shared_depth(child, depth + 1)?);
                    }
                }
                term @ (crate::kernel::OldMachineTerm::Cast { .. }
                | crate::kernel::OldMachineTerm::RetainedUnary(_)) => {
                    let (_, value) = term.as_unary().expect("unary word operand");
                    pending.push((value, depth + 1));
                }
                OldMachineTerm::If {
                    then_term,
                    else_term,
                    ..
                } => {
                    pending.push((then_term, depth + 1));
                    pending.push((else_term, depth + 1));
                }
                OldMachineTerm::RangeFold {
                    start,
                    end,
                    initial,
                    body,
                    ..
                } => {
                    pending.push((start, depth + 1));
                    pending.push((end, depth + 1));
                    pending.push((initial, depth + 1));
                    pending.push((body, depth + 1));
                }
                OldMachineTerm::PureFunctionApplication { arguments, .. } => {
                    pending.extend(arguments.iter().map(|argument| (argument, depth + 1)));
                }
                OldMachineTerm::ClickFunctionApplication { .. }
                | OldMachineTerm::AlgebraicMatch { .. }
                | OldMachineTerm::IntegerToMachine { .. }
                | OldMachineTerm::BoolCast { .. } => {}
                OldMachineTerm::MemoryLoad(_, pointer, _) => {
                    deepest = deepest.max(self.scaled_index_depth(&pointer.offset, depth)?);
                }
                OldMachineTerm::IntegerAddress(pointer, _) => {
                    deepest = deepest.max(self.scaled_index_depth(&pointer.offset, depth)?);
                }
                OldMachineTerm::RetainedLiteral(_) | OldMachineTerm::RetainedVariable(_) => {}
            }
        }
        Some(deepest)
    }
}

pub(in crate::surface) fn synthesize_surface_proposition(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxProposition> {
    let _scope = SurfaceSynthesisScope::enter();
    synthesize_surface_proposition_with_guard_fallback(
        proposition,
        parameter_binding,
        state,
        &BTreeMap::new(),
    )
}

/// Spell a checked case guard without relying on how one state's native
/// operands happen to lower. An Integer comparison must stay Integer when
/// the case is replayed using its recorded program point.
pub(super) fn synthesize_surface_case_condition(
    condition: &crate::kernel::StoredConditionTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxProposition> {
    if let Some((operator, [left, right])) =
        crate::kernel::machine_integer::comparison::written_integer_comparison(
            condition.operand_view(),
        )
    {
        let _scope = SurfaceSynthesisScope::enter();
        return integer_observation_comparison(
            &left,
            operator.into(),
            &right,
            true,
            parameter_binding,
            state,
            &BTreeMap::new(),
        );
    }
    synthesize_surface_proposition(
        &Proposition::condition_is(condition.clone(), true),
        parameter_binding,
        state,
    )
}

/// A load's address case, `&loc[0] == &loc[u]`: the comparison of the two
/// addresses its producer compared. Its condition keeps only their offsets
/// within the one block, which name no place on their own, so the case is
/// spelled from the retained addresses.
pub(super) fn synthesize_surface_address_equality(
    left: &Address,
    right: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxProposition> {
    let _scope = SurfaceSynthesisScope::enter();
    let bound_variables = BTreeMap::new();
    let spell = |address: &Address| {
        if matches!(address.base, AddressBase::AutomaticLocal { .. }) {
            return synthesize_local_array_element_address(
                address,
                parameter_binding,
                state,
                &bound_variables,
            );
        }
        synthesize_surface_pointer_expression(address, parameter_binding, state, &bound_variables)
    };
    Some(SyntaxProposition::Comparison {
        left: spell(left)?,
        operator: ComparisonOperator::Equal,
        right: spell(right)?,
    })
}

/// `&loc[i]`: an element address of the automatic local array whose storage
/// block the address is in, found through the locals' slot index, with its
/// element index read from the address's offset at the array's element width.
fn synthesize_local_array_element_address(
    address: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let [(name, element_type, slot)] = state
        .locals()
        .array_objects_with_slot_in(&address.base)
        .try_into()
        .ok()?;
    let index =
        address.shared_element_index_from_base_with_width(slot, element_type.byte_width())?;
    let index = contract_expression_to_program_expression(&pointer_indices::raise(
        index.operand_view(),
        parameter_binding,
        state,
        bound_variables,
    )?)?;
    Some(SyntaxTerm::ProgramExpression(ProgramExpression::AddressOf(
        Box::new(ProgramExpression::Index(
            Box::new(ProgramExpression::Variable(surface_local_name(name))),
            Box::new(index),
        )),
    )))
}

/// The disequality of two array element indices a store compares (or a
/// pointer disequality's two element addresses differ by), spelled as a
/// comparison of the index words: `((m - 1) as int32) != 0` for `int32`
/// indices, `((n - 1u64) as uint64) != 0u64` or `j != 0u64` for `uint64`
/// ones. Each word keeps its written producer;
/// a word that spells as arithmetic is converted to its format with `as`,
/// since Click arithmetic on C operands is Integer arithmetic and the store
/// compares the wrapped word. The caller states it for the kernel comparison
/// it built from the same two words; the requirement's round trip checks the
/// lowering.
pub(in crate::surface) fn synthesize_store_index_disequality(
    store_index: MachineOperandView<'_>,
    cell_index: MachineOperandView<'_>,
    format: MachineIntegerType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let _scope = SurfaceSynthesisScope::enter();
    let word = |operand| {
        let expression = raise_written_word(operand, parameter_binding, state, bound_variables)?;
        let ctype = match format {
            MachineIntegerType::Int32 => ProgramType::Int32,
            MachineIntegerType::Int64 => ProgramType::Int64,
            MachineIntegerType::UInt64 => ProgramType::UInt64,
            _ => return None,
        };
        if matches!(
            expression,
            SyntaxTerm::Add(..) | SyntaxTerm::Subtract(..) | SyntaxTerm::Multiply(..)
        ) {
            synthesize_observation_operand(expression, ctype)
        } else {
            Some(expression)
        }
    };
    // Both words are spelled before either refusal is read: synthesis
    // charges work.
    let left = word(store_index);
    let right = word(cell_index);
    Some(SyntaxProposition::Comparison {
        left: left?,
        operator: ComparisonOperator::NotEqual,
        right: right?,
    })
}

/// The source spelling of one machine term, for a diagnostic that has to name
/// the written subterm a generated condition came from.
///
/// This is the same bounded reconstruction [`synthesize_surface_proposition`]
/// performs on a proposition's operands, exposed so a message can print
/// `hi - 1` instead of `v2 - 1`. It is read-only: nothing here is offered to a
/// proof step, so no candidate needs validating against a kernel form.
pub(in crate::surface) fn synthesize_surface_machine_expression(
    term: &OldMachineTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    synthesize_surface_machine_operand_expression(term.into(), parameter_binding, state)
}

pub(super) fn synthesize_surface_machine_operand_expression(
    operand: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    let _scope = SurfaceSynthesisScope::enter();
    raise_written_word(operand, parameter_binding, state, &BTreeMap::new())
}

thread_local! {
    /// The kernel variables the proof's own binders (`let`, `choose`,
    /// `obtain`, `unfold`) name. A C local or parameter holding the same
    /// value is spelled first, since it carries its declared type; these
    /// name what no C name holds.
    static PROOF_BINDER_NAMES: std::cell::RefCell<std::sync::Arc<BTreeMap<Variable, SurfaceBinder>>> =
        std::cell::RefCell::new(std::sync::Arc::default());
}

/// Runs `operation` with `names` as the proof binders' names; see
/// `PROOF_BINDER_NAMES`.
pub(in crate::surface) fn with_proof_binder_names<R>(
    names: std::sync::Arc<BTreeMap<Variable, SurfaceBinder>>,
    operation: impl FnOnce() -> R,
) -> R {
    struct Restore(std::sync::Arc<BTreeMap<Variable, SurfaceBinder>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let previous = std::mem::take(&mut self.0);
            PROOF_BINDER_NAMES.with(|names| *names.borrow_mut() = previous);
        }
    }
    let _restore = Restore(PROOF_BINDER_NAMES.with(|current| current.replace(names)));
    operation()
}

thread_local! {
    static PROOF_BINDING_NAMES: std::cell::RefCell<(
        super::proof_object::binding_names::BindingNames,
        PersistentBinderMap<SyntaxTerm>,
    )> = std::cell::RefCell::new((
        super::proof_object::binding_names::BindingNames::default(),
        PersistentBinderMap::default(),
    ));
}

pub(super) struct ProofBindingNamesScope(
    super::proof_object::binding_names::BindingNames,
    PersistentBinderMap<SyntaxTerm>,
);
impl ProofBindingNamesScope {
    pub(super) fn enter(
        names: super::proof_object::binding_names::BindingNames,
        shadows: PersistentBinderMap<SyntaxTerm>,
    ) -> Self {
        let (names, shadows) = PROOF_BINDING_NAMES.with(|slot| slot.replace((names, shadows)));
        Self(names, shadows)
    }
}
impl Drop for ProofBindingNamesScope {
    fn drop(&mut self) {
        PROOF_BINDING_NAMES.with(|slot| {
            slot.replace((std::mem::take(&mut self.0), std::mem::take(&mut self.1)));
        });
    }
}

fn proof_binder_name(variable: Variable) -> Option<SurfaceBinder> {
    PROOF_BINDER_NAMES
        .with(|names| names.borrow().get(&variable).cloned())
        .or_else(|| {
            PROOF_BINDING_NAMES.with(|slot| {
                let (names, shadows) = &*slot.borrow();
                let name = names.name(variable)?;
                // An intro may shadow a proof-local name. Its selected binding,
                // rather than an ambient alias search, decides whether it is live.
                if shadows.get(name).is_some_and(|expression| {
                    super::proof_object::binding_names::variable(expression) != Some(variable)
                }) {
                    return None;
                }
                Some(name.to_owned())
            })
        })
}

thread_local! {
    static PROOF_LOCAL_VALUE_NAMES: std::cell::RefCell<Vec<pointer_names::NamedValue>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// Runs `operation` with the proof locals that name C values, such as an
/// unfold's named witnesses, in scope for [`synthesize_surface_value`].
pub(in crate::surface) fn with_proof_local_value_names<R>(
    names: Vec<(impl Into<crate::kernel::StoredProgramValue>, SurfaceBinder)>,
    operation: impl FnOnce() -> R,
) -> R {
    struct Restore(Vec<pointer_names::NamedValue>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let previous = std::mem::take(&mut self.0);
            PROOF_LOCAL_VALUE_NAMES.with(|names| *names.borrow_mut() = previous);
        }
    }
    let names = names
        .into_iter()
        .map(pointer_names::NamedValue::new)
        .collect();
    let _restore = Restore(PROOF_LOCAL_VALUE_NAMES.with(|current| current.replace(names)));
    operation()
}

pub(in crate::surface) fn synthesize_stored_surface_value(
    value: &crate::kernel::StoredProgramValue,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    let root = value.producer_root();
    if let Some(root) = root.as_ref()
        && root.ty() == &crate::kernel::KernelType::Bool
    {
        let _scope = SurfaceSynthesisScope::enter();
        return raise_kernel_term(root, parameter_binding, state, &BTreeMap::new());
    }
    let Some(root) = root.filter(|root| {
        matches!(root.ty(), crate::kernel::KernelType::Program(ty)
            if MachineIntegerType::from_program_type(*ty).is_some()
                || crate::kernel::KernelFloatType::from_program_type(*ty).is_some())
    }) else {
        return synthesize_surface_value(value.old_form(), parameter_binding, state);
    };
    if let Some(name) = pointer_names::stored_name(value) {
        return Some(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            name.into(),
        )));
    }
    if let Some(region) = SYNTHESIS_RECORDED_POINTS.with(|points| {
        points
            .borrow()
            .as_ref()?
            .read_event_naming_stored_value(value)
    }) {
        return Some(SyntaxTerm::RegionResult(region));
    }
    if let Some(region) = SYNTHESIS_RECORDED_POINTS
        .with(|points| points.borrow().as_ref()?.call_result_naming_machine(value))
    {
        return Some(SyntaxTerm::RegionResult(region));
    }
    let _scope = SurfaceSynthesisScope::enter();
    raise_kernel_term(&root, parameter_binding, state, &BTreeMap::new())
}

pub(in crate::surface) fn synthesize_surface_value(
    value: &ProgramValue,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    if let ProgramValue::Pointer(pointer) = value
        && is_materialized_address(pointer.address())
    {
        return synthesize_materialized_result(pointer.address());
    }
    if matches!(value, ProgramValue::Pointer(pointer) if matches!(pointer.address().base, AddressBase::ContractResult | AddressBase::ContractException | AddressBase::AggregateReturn { .. } | AddressBase::StringLiteral { .. } | AddressBase::AutomaticLocal { .. } | AddressBase::ReferenceCarrier { .. } | AddressBase::StaticObject { .. }))
    {
        return Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
            value.clone(),
        )));
    }
    if let Some(name) = pointer_names::native_name(value) {
        return Some(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            (name).into(),
        )));
    }
    if let Some(region) = SYNTHESIS_RECORDED_POINTS
        .with(|points| points.borrow().as_ref()?.read_event_naming_value(value))
    {
        return Some(SyntaxTerm::RegionResult(region));
    }
    let _scope = SurfaceSynthesisScope::enter();
    if crate::surface::diagnostics::exact_float_literal_spelling(value).is_some() {
        return Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
            value.clone(),
        )));
    }
    let operand = match value {
        ProgramValue::Bool(word) | ProgramValue::Float32(word) | ProgramValue::Float64(word) => {
            Some(MachineOperandView::Old(word))
        }
        _ => value.written_integer_operand().map(|(_, word)| word),
    };
    if let Some(MachineOperandView::Shared(root)) = operand
        && matches!(root.node(), crate::kernel::KernelTermNode::Match(_))
    {
        return raise_kernel_term(root, parameter_binding, state, &BTreeMap::new());
    }
    if let Some(MachineOperandView::Old(word @ OldMachineTerm::AlgebraicMatch { .. })) = operand {
        let mut import = crate::kernel::KernelTermImport::for_exact_field_inputs();
        let ty = value.program_type();
        let root = if let Some(format) = MachineIntegerType::from_program_type(ty) {
            import.machine(format, word)
        } else if let Some(format) = crate::kernel::KernelFloatType::from_program_type(ty) {
            import.float(format, word)
        } else {
            import.boolean_word_match(word)
        };
        return raise_kernel_term(&root, parameter_binding, state, &BTreeMap::new());
    }
    match value {
        ProgramValue::Pointer(pointer) if pointer.is_wide() => {
            slices::raise_slice(pointer, parameter_binding, state, &BTreeMap::new())
        }
        ProgramValue::Pointer(pointer) => {
            raise_whole_pointer(pointer, parameter_binding, state, &BTreeMap::new())
        }

        ProgramValue::Int32(term) | ProgramValue::UInt32(term) => {
            synthesize_surface_bitvector(term, parameter_binding, state, &BTreeMap::new())
        }
        _ => None,
    }
}

pub(in crate::surface) fn synthesize_surface_proposition_with_bound_variable_names(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let _scope = SurfaceSynthesisScope::enter();
    synthesize_surface_proposition_with_guard_fallback(
        proposition,
        parameter_binding,
        state,
        bound_variables,
    )
}

/// Reconstruct one checked chosen-body leaf. The exact external byte-range
/// spelling is available only at this source-identified projection boundary;
/// ordinary synthesis must not gain a new global search candidate from it.
pub(in crate::surface::proof) fn synthesize_source_projection_proposition_with_bound_variable_names(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let _scope = SurfaceSynthesisScope::enter();
    if let Proposition::MemoryLoadable { base, bytes, .. } = proposition {
        match synthesize_exact_external_zero_based_byte_range(
            base,
            bytes.operand_view(),
            parameter_binding,
            state,
            bound_variables,
        ) {
            Ok(Some(surface)) => return Some(surface),
            Ok(None) => {}
            Err(()) => return None,
        }
    }
    synthesize_surface_proposition_with_guard_fallback(
        proposition,
        parameter_binding,
        state,
        bound_variables,
    )
}

/// The Surface spelling of `proposition` where each of `names` spells its
/// variable: a proof binder's kernel value.
pub(in crate::surface) fn synthesize_surface_proposition_with_names(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    names: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let _scope = SurfaceSynthesisScope::enter();
    synthesize_surface_proposition_with_bound_variables(
        proposition,
        parameter_binding,
        state,
        names,
    )
}

fn synthesize_surface_proposition_with_guard_fallback(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let literal = synthesize_surface_proposition_with_bound_variables(
        proposition,
        parameter_binding,
        state,
        bound_variables,
    )?;
    // A proposition body passed with external binder names does not carry
    // enough context to validate a rebuilt Surface candidate independently.
    // The complete quantified proposition still takes the ordinary literal
    // path in that case; this keeps the fallback conservative.
    if !bound_variables.is_empty() {
        return Some(literal);
    }
    let Some(candidate) = omit_leading_definedness_spellings(proposition, &literal) else {
        return Some(literal);
    };
    synthesized_surface_matches_proposition(&candidate, proposition, parameter_binding, state)
        .then_some(candidate)
        .or(Some(literal))
}

#[inline(never)]
fn synthesize_surface_proposition_with_bound_variables(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    crate::surface::proof::raise_lower_audit::spelling(
        || {
            format!(
                "proposition {}",
                super::raise_lower_census::kind(proposition)
            )
        },
        || {
            synthesize_surface_proposition_with_bound_variables_unaudited(
                proposition,
                parameter_binding,
                state,
                bound_variables,
            )
        },
    )
}

fn synthesize_surface_proposition_with_bound_variables_unaudited(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let _frame = SurfaceSynthesisFrame::enter("proposition")?;
    let _path_mints = SynthesisPathMintsScope::enter_outermost(state);
    match proposition {
        Proposition::And(left, right)
        | Proposition::Or(left, right)
        | Proposition::Implies(left, right) => {
            let construct: fn(Box<SyntaxProposition>, Box<SyntaxProposition>) -> SyntaxProposition =
                match proposition {
                    Proposition::And(..) => SyntaxProposition::And,
                    Proposition::Or(..) => SyntaxProposition::Or,
                    Proposition::Implies(..) => SyntaxProposition::Implies,
                    _ => unreachable!(),
                };
            let synthesized_left = synthesize_surface_proposition_with_bound_variables(
                left,
                parameter_binding,
                state,
                bound_variables,
            )?;
            let synthesized_right = synthesize_surface_proposition_with_bound_variables(
                right,
                parameter_binding,
                state,
                bound_variables,
            )?;
            Some(construct(
                Box::new(synthesized_left),
                Box::new(synthesized_right),
            ))
        }
        Proposition::ForAll { .. } | Proposition::Exists { .. } => {
            synthesize_surface_quantified_proposition(
                proposition,
                parameter_binding,
                state,
                bound_variables,
            )
        }
        _ => synthesize_surface_atomic_proposition(
            proposition,
            parameter_binding,
            state,
            bound_variables,
        ),
    }
}

/// Whether a kernel conjunction's leading child is the explicit
/// definedness fact generated for a signed C `int32` addition.  The
/// proposition shape, rather than a surface spelling heuristic, identifies
/// the only guard this synthesis fallback may omit.
fn is_leading_add_definedness_guard(proposition: &Proposition) -> bool {
    matches!(
        crate::kernel::proof::arithmetic_special::signed_definedness_query(proposition),
        Some((crate::kernel::SignedDefinedWidth::Int32, _, false))
    )
}

/// Remove only leading Surface spellings of kernel add-definedness guards.
/// The walk follows a quantified wrapper once and strips a contiguous prefix
/// of `And` children, rebuilding each wrapper once on the way back. It does
/// not inspect facts or infer a guard from a convenient-looking expression;
/// the caller validates the one resulting candidate against the complete
/// kernel proposition.
fn omit_leading_definedness_spellings(
    proposition: &Proposition,
    surface: &SyntaxProposition,
) -> Option<SyntaxProposition> {
    match (proposition, surface) {
        (
            Proposition::ForAll { body, .. },
            SyntaxProposition::ForAll {
                body: surface_body, ..
            },
        ) => {
            let body = omit_leading_definedness_spellings(body, surface_body)?;
            let SyntaxProposition::ForAll {
                click_type, name, ..
            } = surface
            else {
                unreachable!("surface universal matched above");
            };
            Some(SyntaxProposition::ForAll {
                click_type: click_type.clone(),
                name: name.clone(),
                written_name: None,
                body: Box::new(body),
            })
        }
        (
            Proposition::Exists { body, .. },
            SyntaxProposition::Exists {
                body: surface_body, ..
            },
        ) => {
            let body = omit_leading_definedness_spellings(body, surface_body)?;
            let SyntaxProposition::Exists {
                click_type, name, ..
            } = surface
            else {
                unreachable!("surface existential matched above");
            };
            Some(SyntaxProposition::Exists {
                click_type: click_type.clone(),
                name: name.clone(),
                written_name: None,
                body: Box::new(body),
            })
        }
        (Proposition::And(_, _), SyntaxProposition::And(_, _)) => {
            let mut proposition = proposition;
            let mut surface = surface;
            let mut omitted = false;
            while let Proposition::And(left, right) = proposition {
                if !is_leading_add_definedness_guard(left)
                    || !matches!(surface, SyntaxProposition::And(..))
                {
                    break;
                }
                let SyntaxProposition::And(_, surface_right) = surface else {
                    unreachable!("surface conjunction matched above");
                };
                proposition = right;
                surface = surface_right;
                omitted = true;
            }
            omitted.then(|| surface.clone())
        }
        _ => None,
    }
}

/// Re-lower one candidate through the ordinary fixed-state path and require
/// the complete proposition to retain its shared alpha/load identity.  This
/// is intentionally a small, context-free validation used only for the
/// arithmetic guard fallback; callers with state- or proof-local context
/// still perform their own authoritative re-lowering.
fn synthesized_surface_matches_proposition(
    candidate: &SyntaxProposition,
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> bool {
    // A retained call requirement may carry a caller variable as the
    // selected pointer argument. The normal contract environment builder
    // expects already-evaluated call values, so resolve only this exact
    // pointer variable through the current state's indexed local binding for
    // the round-trip check. Other expressions remain rejected.
    let resolved_arguments = parameter_binding
        .arguments
        .iter()
        .map(|argument| match argument {
            ProgramExpression::Variable(name) => match state.locals().get(name) {
                Some(value) if value.pointer().is_some() => ProgramExpression::value(value.clone()),
                _ => argument.clone(),
            },
            _ => argument.clone(),
        })
        .collect::<Vec<_>>();
    let Ok(parameter_values) = parameter_values(ParameterBinding::new(
        parameter_binding.parameters,
        &resolved_arguments,
    )) else {
        return false;
    };
    let array_refs = array_refs_for_parameters(
        parameter_binding.parameters,
        &parameter_values,
        &state.program_point(),
    );
    let (values, array_refs) = contract_environment_at_state(&parameter_values, &array_refs, state);
    let pointer_element_widths =
        crate::surface::lowering::parameter_pointer_element_widths(parameter_binding.parameters);
    let lowered = super::execution_planning::without_open_obligation_probe(|| {
        crate::surface::proof::fixed_state_proofs::lower_fixed_state_proposition_through_kernel_with(
            candidate,
            &PureFactContext::new(),
            ContractEnvironment::new(&values, &array_refs).with_parameters(parameter_binding),
            FixedStateFrame::new(state, state, None, &RecordedStates::default()),
            SpecDefinitions::without_structs(
                &PredicateEnvironment::new(&[]),
                &ClickFunctionEnvironment::new(&[]),
            ),
            FixedStateLoweringOptions {
                pointer_element_widths,
                ..Default::default()
            },
        )
    });
    lowered.is_ok_and(|lowered| {
        crate::kernel::proof::propositions_are_alpha_equal(&lowered, proposition)
    })
}

#[inline(never)]
fn synthesize_surface_quantified_proposition(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    match proposition {
        Proposition::ForAll {
            var, sort, body, ..
        }
        | Proposition::Exists {
            var, sort, body, ..
        } => {
            // A machine integer binder, or a slice binder, which names its
            // slice, its data pointer and its count
            // (`design/rust-slice-values.md`, step 2b-iii-b-i).
            let slice_element = match sort.pointer_type() {
                Some(ProgramType::SlicePointer(element)) => Some(element),
                _ => None,
            };
            // An Integer or algebraic binder raises at its own type and is
            // named in its own carrier's namespace.
            let (click_type, carrier) = match sort {
                Sort::Integer => (ClickType::Integer, folds::BinderCarrier::Integer),
                Sort::Algebraic(algebraic_type) => (
                    ClickType::Algebraic(surface_algebraic_type(algebraic_type)?),
                    folds::BinderCarrier::Algebraic,
                ),
                _ => {
                    let binder_type = match slice_element {
                        Some(element) => ProgramType::SlicePointer(element),
                        None => sort.machine_integer_type()?.program_type(),
                    };
                    (
                        ClickType::Program(
                            crate::surface::generics::interface_type_from_program_type(binder_type),
                        ),
                        folds::BinderCarrier::Program,
                    )
                }
            };
            // The binder keeps the name it was written with when nothing the
            // body can name is spelled the same; otherwise a generated
            // binder, which never captures a source name.
            let written = match proposition {
                Proposition::ForAll { name, .. } => name.as_str(),
                Proposition::Exists { name, .. } => Some(name.as_str()),
                _ => None,
            }
            .filter(|name| {
                quantifier_name_is_free(name, parameter_binding, state, bound_variables)
            });
            let name = written
                .map(|name| SurfaceBinder::Written(name.to_string()))
                .unwrap_or_else(SurfaceBinder::fresh);
            let _binder = folds::Binding::enter((carrier, **var), name.clone());
            let _slice_binder =
                slice_element.map(|element| folds::SliceBinding::enter(**var, element));
            let body = Box::new(synthesize_surface_proposition_with_bound_variables(
                body,
                parameter_binding,
                state,
                bound_variables,
            )?);
            Some(match proposition {
                Proposition::ForAll { .. } => SyntaxProposition::ForAll {
                    click_type: click_type.clone(),
                    name,
                    written_name: None,
                    body,
                },
                Proposition::Exists { .. } => SyntaxProposition::Exists {
                    click_type: click_type.clone(),
                    name,
                    written_name: None,
                    body,
                },
                _ => unreachable!(),
            })
        }
        _ => unreachable!("non-quantified proposition dispatched to binder synthesis"),
    }
}

/// Whether a quantifier written `name` can keep that name when raised: no
/// parameter, local, given or proof binder, or enclosing binder is spelled
/// the same, so the new binder shadows nothing its body names.
fn quantifier_name_is_free(
    name: &str,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> bool {
    !name.is_empty()
        && !name.starts_with("__")
        && !parameter_binding
            .parameters
            .iter()
            .any(|parameter| parameter.name() == name)
        && state.locals().get(name).is_none()
        && !bound_variables
            .values()
            .any(|binder| binder.written() == Some(name))
        && !PROOF_BINDER_NAMES.with(|names| {
            names
                .borrow()
                .values()
                .any(|binder| binder.written() == Some(name))
        })
        && !folds::written_name_in_scope(name)
}

fn raise_written_word(
    operand: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    match operand {
        crate::kernel::MachineOperandView::Shared(root) => {
            // The predicate can read a literal at a different format than it
            // was written, such as an unsigned word in a signed guard.
            if let crate::kernel::KernelTermNode::MachineLiteral(literal) = root.node()
                && let (format, _) = literal.written_bits()
                && root.ty() != &crate::kernel::KernelType::Program(format.program_type())
            {
                return Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                    literal.value_at(format)?,
                )));
            }
            raise_kernel_term(root, parameter_binding, state, bound_variables)
        }
        crate::kernel::MachineOperandView::Old(term) => {
            synthesize_surface_bitvector(term, parameter_binding, state, bound_variables)
        }
    }
}

/// The range a viewable fact covers, spelled with `state`'s names.
fn synthesize_viewable_segment(
    base: &Address,
    bytes: MachineOperandView<'_>,
    wide: bool,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    if wide {
        synthesize_wide_zero_based_loadable_segment(
            base,
            bytes,
            parameter_binding,
            state,
            bound_variables,
        )
    } else {
        synthesize_zero_based_loadable_segment(
            base,
            bytes,
            parameter_binding,
            state,
            bound_variables,
        )
    }
    .or_else(|| {
        if wide {
            return None;
        }
        synthesize_named_range_loadable_segment(
            base,
            bytes,
            parameter_binding,
            state,
            bound_variables,
        )
    })
    .or_else(|| {
        synthesize_loaded_base_viewable_segment(
            base,
            bytes,
            parameter_binding,
            state,
            bound_variables,
        )
    })
}

/// `loadable(<base>[0..n])`: the whole named region, its byte count a
/// multiple of the `int32` cell the segment counts in. The start index is
/// zero, so the pointer's own offset is folded into the printed base.
fn synthesize_zero_based_loadable_segment(
    base: &Address,
    bytes: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    // A displaced pointer may encode the start of a named range. Prefer that
    // faithful spelling when a folded byte count still identifies the named
    // pointer; otherwise retain the ordinary zero-based fallback for pointer
    // expressions whose offset has no recoverable written range.
    if bytes.word32_constant().is_some()
        && let Some(named) = synthesize_named_range_loadable_segment(
            base,
            bytes,
            parameter_binding,
            state,
            bound_variables,
        )
    {
        return Some(named);
    }
    let (element_count, element_pointer_type) = if let Some(byte_count) = bytes.word32_constant() {
        // A count that is not a whole number of four-byte units is a byte
        // span, spelled over the base viewed as bytes.
        if !byte_count.is_multiple_of(4) {
            (
                ProgramExpression::value(int32(byte_count)),
                ProgramType::UInt8Pointer,
            )
        } else {
            (
                ProgramExpression::value(int32(byte_count / 4)),
                ProgramType::Int32Pointer,
            )
        }
    } else if let Some((MachineIntegerType::Int32, MachineBinaryOp::Multiply, [left, right])) =
        bytes.binary()
    {
        let elements = if right.word32_constant() == Some(4) {
            left
        } else if left.word32_constant() == Some(4) {
            right
        } else {
            return None;
        };
        // A scaled difference is the byte count of a written named range.
        // Its nonzero start must remain in the surface spelling; treating the
        // difference as a zero-based element count would lose that endpoint
        // and can accidentally attribute it to an unrelated index.
        if let Some((MachineIntegerType::Int32, MachineBinaryOp::Subtract, [_, start])) =
            elements.binary()
            && start.word32_constant() != Some(0)
        {
            return None;
        }
        (
            contract_expression_to_program_expression(&raise_written_word(
                elements,
                parameter_binding,
                state,
                bound_variables,
            )?)?,
            ProgramType::Int32Pointer,
        )
    } else if !matches!(
        bytes.binary(),
        Some((MachineIntegerType::Int32, MachineBinaryOp::Subtract, _))
    ) {
        // A byte span remains unscaled over an explicit byte pointer.
        (
            contract_expression_to_program_expression(&raise_written_word(
                bytes,
                parameter_binding,
                state,
                bound_variables,
            )?)?,
            ProgramType::UInt8Pointer,
        )
    } else {
        return None;
    };
    // A named pointer whose elements are already these units names the base
    // itself, as the source wrote `p[0..n]`; no cast is needed.
    let width = if element_pointer_type == ProgramType::UInt8Pointer {
        1
    } else {
        4
    };
    if let Some(named) = named_range_bases(parameter_binding, Some(state), state)
        .into_iter()
        .find(|named| {
            named.width == width
                && base
                    .shared_element_index_from_base_with_width(&named.pointer, width)
                    .is_some_and(|start| start.operand_view().word32_constant() == Some(0))
        })
    {
        return Some(SyntaxProposition::Loadable {
            segment: ContractSegment {
                uninitialized: false,
                state: ContractSegmentState::Current,
                base: named.lowered,
                start: ProgramExpression::value(int32(0)),
                end: element_count.clone(),
                surface: ContractSegmentSurface::Range {
                    base: named.surface,
                    start: SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(0))),
                    end: SyntaxTerm::ProgramExpression(element_count),
                },
            },
        });
    }
    let semantic_base = synthesize_surface_pointer(base, parameter_binding, state, bound_variables)
        .or_else(|| {
            // Preserve the declaration that already names the origin.
            // A captured struct pointer may have no whole-element spelling
            // for this byte displacement.
            let (AddressBase::Symbolic(_), OffsetView::Constant(bytes)) =
                (&base.base, base.offset.view())
            else {
                return None;
            };
            let bytes = u32::try_from(bytes).ok().filter(|bytes| *bytes != 0)?;
            let origin = base.with_offset(AddressOffset::constant(0));
            let pointer =
                synthesize_surface_pointer(&origin, parameter_binding, state, bound_variables)?;
            if !matches!(pointer, ProgramExpression::Variable(_)) {
                return None;
            }
            Some(ProgramExpression::PointerOffsetBytes {
                pointer: Box::new(pointer),
                bytes: bytes.into(),
            })
        })?;
    // These counts use scalar units, regardless of the named pointer's
    // pointee (including a struct-valued proof binder). Spell those units
    // explicitly instead of relying on its historical four-byte carrier.
    let semantic_base = ProgramExpression::Cast {
        expression: Box::new(semantic_base),
        target_type: element_pointer_type,
        integer_mode: crate::kernel::IntegerCastMode::Standard,
        pointee_struct: None,
        pointee_struct_size: None,
        pointee_volatile: false,
        pointee_constant: false,
        explicit_qualification: false,
    };
    let surface_base = SyntaxTerm::ProgramExpression(semantic_base.clone());
    Some(SyntaxProposition::Loadable {
        segment: ContractSegment {
            uninitialized: false,
            state: ContractSegmentState::Current,
            base: semantic_base,
            start: ProgramExpression::value(int32(0)),
            end: element_count.clone(),
            surface: ContractSegmentSurface::Range {
                base: surface_base,
                start: SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(0))),
                end: SyntaxTerm::ProgramExpression(element_count),
            },
        },
    })
}

/// `viewable(p[0..n])` with a 64-bit count, from a named pointer the range
/// starts at exactly: the count is the byte count over the pointer's
/// element width, read as written.
fn synthesize_wide_zero_based_loadable_segment(
    base: &Address,
    bytes: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let named = named_range_bases(parameter_binding, Some(state), state)
        .into_iter()
        .find(|named| {
            base.shared_element_index_from_base_with_width(&named.pointer, named.width)
                .is_some_and(|start| start.operand_view().word32_constant() == Some(0))
        })?;
    let count = if named.width == 1 {
        bytes
    } else {
        match bytes.binary()? {
            (MachineIntegerType::UInt64, MachineBinaryOp::Multiply, [left, right])
                if right.uint64_constant() == Some(u64::from(named.width)) =>
            {
                left
            }
            (MachineIntegerType::UInt64, MachineBinaryOp::Multiply, [left, right])
                if left.uint64_constant() == Some(u64::from(named.width)) =>
            {
                right
            }
            _ => return None,
        }
    };
    let end = contract_expression_to_program_expression(&raise_written_word(
        count,
        parameter_binding,
        state,
        bound_variables,
    )?)?;
    let start = ProgramExpression::value(crate::kernel::uint64(
        crate::kernel::OldMachineTerm::uint64_constant(0),
    ));
    Some(SyntaxProposition::Loadable {
        segment: ContractSegment {
            uninitialized: false,
            state: ContractSegmentState::Current,
            base: named.lowered,
            start: start.clone(),
            end: end.clone(),
            surface: ContractSegmentSurface::Range {
                base: named.surface,
                start: SyntaxTerm::ProgramExpression(start),
                end: SyntaxTerm::ProgramExpression(end),
            },
        },
    })
}

fn synthesize_loaded_base_viewable_segment(
    base: &Address,
    bytes: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let read = base.as_loaded_value()?;
    if !read.identity.is_point_named()
        || !matches!(read.displacement.view(), OffsetView::Constant(0))
    {
        return None;
    }
    let byte_count = bytes.word32_constant()?;
    let (element_count, element_pointer_type) = if byte_count.is_multiple_of(4) {
        (byte_count / 4, ProgramType::Int32Pointer)
    } else {
        (byte_count, ProgramType::UInt8Pointer)
    };
    let (pointer, _) = synthesize_spelled_point_read(
        &read.point,
        &read.defining_address,
        ProgramType::Pointer,
        parameter_binding,
        state,
        bound_variables,
    )?;
    // The saved-memory spelling keeps the pointer read's selector inside
    // the range base. An outer selector names the loadability state.
    Some(SyntaxProposition::ResourceViewable {
        resource: ResourceSubject::SavedMemory {
            base: synthesize_observation_operand(pointer, element_pointer_type)?,
            start: SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(0))),
            end: Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                int32(element_count),
            ))),
        },
    })
}

/// `loadable(bytes[0..n])` for one exact external byte-pointer parameter.
///
/// External argument pointers may carry a symbolic allocation offset, so the
/// general pointer synthesizer cannot treat that offset as a range index. If
/// the load starts at the exact pointer value supplied for a declared byte
/// parameter, the byte count is already the written element count. Require a
/// unique exact parameter match: an aliased parameter is not enough source
/// information to choose one spelling over another.
fn synthesize_exact_external_zero_based_byte_range(
    base: &Address,
    bytes: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Result<Option<SyntaxProposition>, ()> {
    if base.base != AddressBase::ExternalArgument {
        return Ok(None);
    }
    let mut matches = parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
        .filter_map(|(parameter, argument)| {
            if parameter
                .interface_type()
                .pointee_type()?
                .to_kernel_type()
                .byte_width()
                != 1
            {
                return None;
            }
            let pointer = match argument {
                ProgramExpression::Value(literal_value)
                    if let Some(pointer) = literal_value.value().pointer() =>
                {
                    pointer
                }
                ProgramExpression::Variable(name) => state.locals().get(name)?.pointer()?,
                _ => return None,
            };
            (pointer.address() == base && pointer.program_type().pointee_type()?.byte_width() == 1)
                .then(|| crate::surface::surface_parameter_binding(parameter.binding_name()))
        });
    let Some(name) = matches.next() else {
        return Ok(None);
    };
    if matches.next().is_some() {
        return Err(());
    }
    let end = raise_written_word(bytes, parameter_binding, state, bound_variables)
        .and_then(|end| contract_expression_to_program_expression(&end))
        .ok_or(())?;
    let named = ProgramExpression::Variable(name);
    let start = ProgramExpression::value(int32(0));
    Ok(Some(SyntaxProposition::Loadable {
        segment: ContractSegment {
            uninitialized: false,
            state: ContractSegmentState::Current,
            base: named.clone(),
            start: start.clone(),
            end: end.clone(),
            surface: ContractSegmentSurface::Range {
                base: SyntaxTerm::ProgramExpression(named),
                start: SyntaxTerm::ProgramExpression(start),
                end: SyntaxTerm::ProgramExpression(end),
            },
        },
    }))
}

/// `loadable(p[a..b])`: a range of one named pointer, the form a contract
/// writes when neither end of the range is the object's own start.
///
/// A call requirement lowered from such a clause keeps the written ends: its
/// byte count is `(b - a)` scaled by the element, and its base pointer is
/// `p` displaced by `a` elements. Both survive only if the range is spelled
/// back over the same named pointer, so this reads `a` out of the pointer
/// offset rather than folding it into the base as the zero-based form does.
/// A spelling whose ends differ re-lowers to a different byte count, which
/// is exactly what the caller's round-trip check rejects.
fn synthesize_named_range_loadable_segment(
    base: &Address,
    bytes: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    if let Some(segment) = synthesize_struct_loadable_segment(base, bytes, parameter_binding, state)
    {
        return Some(segment);
    }
    // A one-element byte range is either the producer's folded representation
    // of `bytes[index..index + 1]` or its exact constant byte count. Handle it
    // before the historical folded-range paths so the source index comes from
    // the exact external parameter displacement rather than a same-block
    // inference.
    if base.base == AddressBase::ExternalArgument
        && is_one_element_byte_count(bytes)
        && let Some(special) = synthesize_external_symbolic_element_range(
            base,
            bytes,
            parameter_binding,
            state,
            bound_variables,
        )
    {
        return Some(special);
    }
    let named_pointer_state =
        if base.base == AddressBase::ExternalArgument && is_reduced_one_element_byte_count(bytes) {
            None
        } else {
            Some(state)
        };
    if let Some(byte_count) = bytes.word32_constant() {
        let (named, start) = named_range_bases(parameter_binding, named_pointer_state, state)
            .into_iter()
            .find_map(|named| {
                if matches!(named.pointer.offset.view(), OffsetView::Constant(0))
                    || !byte_count.is_multiple_of(named.width)
                {
                    return None;
                }
                let start =
                    base.shared_element_index_from_base_with_width(&named.pointer, named.width)?;
                (start.operand_view().word32_constant()? != 0).then_some((named, start))
            })?;
        let format = MachineIntegerType::Int32;
        let start_root = KernelTerm::retained_machine_operand(format, start.operand_view());
        let length = KernelTerm::int32_literal(byte_count / named.width);
        let operands = [start_root, length];
        let sum = KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, operands.clone());
        let end =
            crate::kernel::proof::equality_rewrite::rebuild_selected_machine_node(&sum, &operands)?;
        let raise = |operand| {
            contract_expression_to_program_expression(&raise_written_word(
                operand,
                parameter_binding,
                state,
                bound_variables,
            )?)
        };
        let start = raise(start.operand_view())?;
        let end = raise(MachineOperandView::Shared(&end))?;
        return Some(SyntaxProposition::Loadable {
            segment: ContractSegment {
                uninitialized: false,
                state: ContractSegmentState::Current,
                base: named.lowered,
                start: start.clone(),
                end: end.clone(),
                surface: ContractSegmentSurface::Range {
                    base: named.surface,
                    start: SyntaxTerm::ProgramExpression(start),
                    end: SyntaxTerm::ProgramExpression(end),
                },
            },
        });
    }
    // The byte count as the segment lowering builds it: the element span,
    // scaled by the element width when that is not one byte.
    let (span, scale) = match bytes.binary() {
        Some((MachineIntegerType::Int32, MachineBinaryOp::Multiply, [left, right])) => {
            match (left.word32_constant(), right.word32_constant()) {
                (_, Some(scale)) => (left, scale),
                (Some(scale), _) => (right, scale),
                _ => return None,
            }
        }
        _ => (bytes, 1),
    };
    let Some((MachineIntegerType::Int32, MachineBinaryOp::Subtract, [end, start])) = span.binary()
    else {
        return None;
    };
    // The named pointer this range starts from, and the element index the
    // requirement's base pointer sits at within it.
    let named = named_range_bases(parameter_binding, named_pointer_state, state)
        .into_iter()
        .find(|named| {
            named.width == scale
                && base
                    .shared_element_index_from_base_with_width(&named.pointer, named.width)
                    .is_some_and(|index| {
                        crate::kernel::machine_operand_syntax_cmp(index.operand_view(), start)
                            .is_eq()
                    })
        })?;
    let start = contract_expression_to_program_expression(&raise_written_word(
        start,
        parameter_binding,
        state,
        bound_variables,
    )?)?;
    let end = contract_expression_to_program_expression(&raise_written_word(
        end,
        parameter_binding,
        state,
        bound_variables,
    )?)?;
    Some(SyntaxProposition::Loadable {
        segment: ContractSegment {
            uninitialized: false,
            state: ContractSegmentState::Current,
            base: named.lowered,
            start: start.clone(),
            end: end.clone(),
            surface: ContractSegmentSurface::Range {
                base: named.surface,
                start: SyntaxTerm::ProgramExpression(start),
                end: SyntaxTerm::ProgramExpression(end),
            },
        },
    })
}

/// Recover the written range for a one-element byte load emitted by
/// `loadable(bytes[index..index + 1])`. This is deliberately narrower than
/// `Address::element_index_from_base_with_width`: only a declared external
/// parameter, an exact direct displacement from that parameter's pointer, and
/// a one-byte element are authoritative enough to reconstruct the spelling.
/// The producer may retain either the exact constant `1` or the unreduced
/// `(index + 1) - index` form.
fn synthesize_external_symbolic_element_range(
    base: &Address,
    bytes: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let (name, index) = parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
        .find_map(|(parameter, argument)| {
            let named_base = match argument {
                ProgramExpression::Value(literal_value)
                    if let Some(pointer) = literal_value.value().pointer() =>
                {
                    pointer
                }
                // Call-site arguments normally have already been evaluated
                // to values, but a retained call requirement can carry the
                // caller's exact variable expression instead. Resolve only
                // that selected name through the current state's indexed
                // local binding; do not infer a pointer from ambient facts.
                ProgramExpression::Variable(name) => state.locals().get(name)?.pointer()?,
                _ => return None,
            };
            if parameter
                .interface_type()
                .pointee_type()?
                .to_kernel_type()
                .byte_width()
                != 1
                || named_base.program_type().pointee_type()?.byte_width() != 1
                || named_base.address().base != AddressBase::ExternalArgument
                || base.base != AddressBase::ExternalArgument
            {
                return None;
            }
            let index = match base.offset.view() {
                OffsetView::Add(left, right) if left == &named_base.address().offset => {
                    int32_scaled_value(right, 1)?
                }
                OffsetView::Add(left, right) if right == &named_base.address().offset => {
                    int32_scaled_value(left, 1)?
                }
                // `bytes` itself can be at offset zero, in which case the
                // canonical pointer offset drops the zero-valued add.
                _ if matches!(named_base.address().offset.view(), OffsetView::Constant(0)) => {
                    int32_scaled_value(&base.offset, 1)?
                }
                _ => return None,
            };
            if bytes.written_word32_bits() != Some(1) {
                let (
                    MachineIntegerType::Int32,
                    crate::kernel::MachineBinaryOp::Subtract,
                    [end, start],
                ) = bytes.binary()?
                else {
                    return None;
                };
                if !crate::kernel::machine_operand_syntax_cmp(start, index.operand_view()).is_eq()
                    || !end.is_int32_successor_of(index.operand_view())
                {
                    return None;
                }
            }
            index.operand_view().written_word32().is_none().then_some((
                crate::surface::surface_parameter_binding(parameter.binding_name()),
                index,
            ))
        })?;
    if bytes.written_word32_bits() == Some(1) {
        // Keep the byte count constant in the re-lowered proposition by
        // moving the symbolic index into the named pointer expression and
        // spelling a zero-based one-byte range over that displaced pointer.
        let semantic_base =
            synthesize_surface_pointer(base, parameter_binding, state, bound_variables)?;
        let surface_base = SyntaxTerm::ProgramExpression(semantic_base.clone());
        let start = ProgramExpression::value(int32(0));
        let end = ProgramExpression::value(int32(1));
        return Some(SyntaxProposition::Loadable {
            segment: ContractSegment {
                uninitialized: false,
                state: ContractSegmentState::Current,
                base: semantic_base,
                start: start.clone(),
                end: end.clone(),
                surface: ContractSegmentSurface::Range {
                    base: surface_base,
                    start: SyntaxTerm::ProgramExpression(start),
                    end: SyntaxTerm::ProgramExpression(end),
                },
            },
        });
    }
    let start = contract_expression_to_program_expression(&raise_written_word(
        index.operand_view(),
        parameter_binding,
        state,
        bound_variables,
    )?)?;
    let (_, _, [end, _]) = bytes.binary()?;
    let end = contract_expression_to_program_expression(&raise_written_word(
        end,
        parameter_binding,
        state,
        bound_variables,
    )?)?;
    let named = ProgramExpression::Variable(surface_local_name(name));
    Some(SyntaxProposition::Loadable {
        segment: ContractSegment {
            uninitialized: false,
            state: ContractSegmentState::Current,
            base: named.clone(),
            start: start.clone(),
            end: end.clone(),
            surface: ContractSegmentSurface::Range {
                base: SyntaxTerm::ProgramExpression(named),
                start: SyntaxTerm::ProgramExpression(start),
                end: SyntaxTerm::ProgramExpression(end),
            },
        },
    })
}

fn is_reduced_one_element_byte_count(bytes: MachineOperandView<'_>) -> bool {
    let Some((MachineIntegerType::Int32, MachineBinaryOp::Subtract, [end, start])) = bytes.binary()
    else {
        return false;
    };
    end.is_int32_successor_of(start)
}

fn is_one_element_byte_count(bytes: MachineOperandView<'_>) -> bool {
    bytes.written_word32_bits() == Some(1) || is_reduced_one_element_byte_count(bytes)
}

fn int32_scaled_value(
    offset: &AddressOffset,
    width: i64,
) -> Option<crate::kernel::SharedMachineIntegerTerm> {
    match offset.view() {
        OffsetView::Int32Scaled { index, byte_width } if byte_width == width => Some(index),
        _ => None,
    }
}

/// The struct a pointer parameter points at, recorded on the parameter as
/// `range_struct_owners` reads it.
fn pointer_parameter_struct(
    parameter: &crate::languages::interface::ImportedParameter,
) -> Option<&crate::languages::interface::RecordLayout> {
    parameter
        .pointee_struct_layout()
        .or_else(|| parameter.struct_layout())
}

/// Every pointer this proof context can name, with the element width its
/// declared type steps by: the call's own parameters first, then the state's
/// pointer locals. The walk is over those two named lists only.
/// The pointers parameters and locals name, each with its element width: a
/// pointer itself, or a Rust slice's data pointer, `s.as_ptr()`
/// (`design/rust-slice-values.md`, step 3b).
fn named_pointer_bases<'a>(
    parameter_binding: ParameterBinding<'a>,
    state: Option<&'a ExecutionState>,
) -> impl Iterator<Item = (ProgramExpression, crate::kernel::Pointer, u32)> + 'a {
    let named = |name: crate::kernel::BindingName, base: &crate::kernel::Pointer| {
        let name = ProgramExpression::Variable(name);
        if base.is_wide() {
            let crate::kernel::ProgramType::SlicePointer(element) = base.program_type() else {
                return None;
            };
            let width = element.thin_pointer_type().pointee_type()?.byte_width();
            return Some((
                ProgramExpression::SliceData(Box::new(name)),
                base.as_ptr(),
                width,
            ));
        }
        let width = base.program_type().pointee_type()?.byte_width();
        Some((name, base.clone(), width))
    };
    // A struct pointer's range counts whole structs, as lowering counts
    // `p[a..b]`; its four-byte carrier type is not its element.
    let parameter_structs = parameter_binding
        .parameters
        .iter()
        .filter_map(|parameter| {
            parameter.interface_type().pointee_type()?;
            Some((
                parameter.binding_name(),
                pointer_parameter_struct(parameter)?.size(),
            ))
        })
        .collect::<BTreeMap<_, _>>();
    let parameter_structs = std::rc::Rc::new(parameter_structs);
    let struct_width = |size: crate::kernel::LayoutSize| match size {
        crate::kernel::LayoutSize::Bytes(size) => Some(size),
        crate::kernel::LayoutSize::Of(_) => None,
    };
    parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
        .filter_map(move |(parameter, argument)| {
            let base = argument.pointer_literal()?;
            let name = crate::surface::surface_parameter_binding(parameter.binding_name());
            // A reassigned parameter's name no longer spells its entry value.
            if state.is_some_and(|state| !parameter_names_its_argument(&name, argument, state)) {
                return None;
            }
            if base.is_wide() {
                return named(name, base);
            }
            let pointee = parameter.interface_type().pointee_type()?;
            let width = match pointer_parameter_struct(parameter) {
                Some(layout) => struct_width(layout.size())?,
                None => pointee.to_kernel_type().byte_width(),
            };
            Some((ProgramExpression::Variable(name), base.clone(), width))
        })
        .chain(state.into_iter().flat_map(move |state| {
            let parameter_structs = parameter_structs.clone();
            state
                .locals()
                .object_values()
                .filter_map(move |(name, value)| {
                    let (surface, base, width) = named(surface_local_name(name), value.pointer()?)?;
                    // A parameter is a local of the frame too; its declared
                    // struct comes from the signature.
                    let size = SYNTHESIS_STRUCT_OWNERS
                        .with(|slot| {
                            slot.borrow()
                                .as_ref()
                                .and_then(|owners| owners.locals.get(name))
                                .map(crate::languages::interface::RecordLayout::size)
                        })
                        .or_else(|| parameter_structs.get(name).copied());
                    let width = match size {
                        Some(size) => struct_width(size)?,
                        None => width,
                    };
                    Some((surface, base, width))
                })
        }))
}

/// Synthesize the internal equation emitted when a memory read is assigned a
/// registered load identity. The variable is not a source-level identifier;
/// spell both sides through the registered pointer, anchored at the state
/// named by the load.  Keeping this separate from ordinary bitvector
/// synthesis is important: the latter may deliberately resolve a load to a
/// current-state value, while this equation must retain its memory version.
fn synthesize_load_defining_equation(
    variable: &Variable,
    point: &crate::kernel::ProgramPoint,
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let (registered_point, registered_pointer) =
        crate::kernel::registered_load_point_for_variable(variable)?;
    // The defining equation carries the canonical state that was recorded
    // with this variable. A merely equivalent load from another memory would
    // erase the epoch the equation is required to preserve.
    if registered_point != *point || registered_pointer != *pointer {
        return None;
    }

    let synthesize_at = |retained_state: &ExecutionState| {
        let load = registered_load_in_state(variable, retained_state)?;
        // Let the ordinary load spelling select a qualified source, an exact
        // local cell, a field, or the pointer/load fallback. It receives the
        // state-specific load above, so the selected source cannot drift
        // to another epoch while the defining equation is presented.
        let left = synthesize_surface_bitvector(
            &OldMachineTerm::var(*variable),
            parameter_binding,
            retained_state,
            bound_variables,
        )?;
        let right = synthesize_surface_bitvector(
            &load,
            parameter_binding,
            retained_state,
            bound_variables,
        )?;
        Some(SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::Equal,
            right,
        })
    };

    if registered_load_in_state(variable, state).is_some() {
        return synthesize_at(state);
    }
    if let Some(entry) = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())
        && registered_load_in_state(variable, &entry).is_some()
    {
        return synthesize_at(&entry).map(|proposition| SyntaxProposition::At {
            selector: ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region: CodeRegionRef::Function,
                kind: ProgramPointKind::Entry,
            }),
            proposition: Box::new(proposition),
        });
    }
    SYNTHESIS_REFERENCE_STATE
        .with(|slot| {
            let slot = slot.borrow();
            let (retained_state, selector) = slot.as_ref()?;
            registered_load_in_state(variable, retained_state)?;
            synthesize_at(retained_state).map(|proposition| SyntaxProposition::At {
                selector: selector.clone(),
                proposition: Box::new(proposition),
            })
        })
        .or_else(|| {
            let read = crate::kernel::registered_load_term_for_variable(variable)?;
            let (selector, retained_state, _) = recorded_point_of_load(&read)?;
            synthesize_at(&retained_state).map(|proposition| SyntaxProposition::At {
                selector,
                proposition: Box::new(proposition),
            })
        })
}

/// The canonical Boolean cell read is an unsigned byte tested against zero.
/// Use its Boolean load spelling when the read's memory identifies a Boolean
/// object. The same comparison over arbitrary bytes keeps its comparison
/// spelling, since it can be valid where a typed Boolean access is refused.
fn synthesize_boolean_cell_read(
    zero_test: crate::kernel::BooleanOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let crate::kernel::BooleanOperandView::Shared(root) = zero_test;
    let crate::kernel::KernelTermNode::BoolCompare {
        format: MachineIntegerType::UInt8,
        relation: CompareRelation::Equal,
        arguments,
    } = root.node()
    else {
        return None;
    };
    let [left, right] = arguments.each_ref().map(MachineOperandView::Shared);
    if right.written_leaf()?
        != crate::kernel::WrittenMachineLeaf::Literal(MachineIntegerType::UInt8, 0)
    {
        return None;
    }
    let (point, address, crate::kernel::LoadKind::UInt8) = left.written_read_point()? else {
        return None;
    };
    if point.read_version_id().is_some() {
        return synthesize_point_read(
            point,
            &address,
            ProgramType::Bool,
            parameter_binding,
            state,
            bound_variables,
        );
    }
    if !point.seen_memory().memory().has_boolean_cell_type(&address) {
        return None;
    }
    // A snapshot read can use a typed Boolean spelling only where lowering
    // still uses a detached view. A certified point gives the spelling its
    // own point-keyed read.
    let selects_read = |state: &ExecutionState| {
        crate::kernel::intern_memory_ref(state.memory()) == point.seen_memory()
            && !state.program_point().has_certified_read_view()
    };
    let expression = |state: &ExecutionState| {
        Some(synthesize_typed_load(
            synthesize_surface_pointer_expression(
                &address,
                parameter_binding,
                state,
                bound_variables,
            )?,
            ProgramType::Bool,
        ))
    };
    if selects_read(state) {
        return expression(state);
    }
    if let Some(entry) = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())
        && selects_read(&entry)
    {
        return Some(SyntaxTerm::Old(Box::new(expression(&entry)?)));
    }
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let slot = slot.borrow();
        let (selector, recorded) = slot.as_ref()?.point_reading_memory(&point.seen_memory())?;
        selects_read(recorded).then_some(())?;
        Some(SyntaxTerm::At {
            selector: selector.clone(),
            expression: Box::new(expression(recorded)?),
        })
    })
}

/// A Boolean argument may already own the logical call or connective that
/// produced its word. Raise that root with its own argument descriptors.
fn synthesize_bool_word(
    word: &OldMachineTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    if let Some(condition) = word.bool_cast_operand() {
        if let Some(root) = condition.root()
            && condition.operand_view().is_bool_value_form()
        {
            return raise_kernel_term(root, parameter_binding, state, bound_variables);
        }
        return synthesize_surface_bool(
            condition.producer_view(),
            parameter_binding,
            state,
            bound_variables,
        );
    }
    synthesize_surface_bool(
        crate::kernel::StoredConditionTerm::truth_of_bool_word(word).producer_view(),
        parameter_binding,
        state,
        bound_variables,
    )
}

// Large leaf temporaries must not occupy every recursive connective frame.
#[inline(never)]
/// Spell a logical Bool by its structure, including Bool operands of calls.
fn synthesize_surface_bool(
    view: crate::kernel::BooleanOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    crate::surface::proof::raise_lower_audit::spelling(
        || crate::surface::proof::raise_lower_audit::term_head("bool", &view),
        || synthesize_surface_bool_unaudited(view, parameter_binding, state, bound_variables),
    )
}

fn synthesize_surface_bool_unaudited(
    view: crate::kernel::BooleanOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let _frame = SurfaceSynthesisFrame::enter("bool")?;
    crate::instrumentation::record_deterministic_work(1);
    if let Some(value) = view.constant() {
        return Some(bool_literal(value));
    }
    let operand = |child| synthesize_surface_bool(child, parameter_binding, state, bound_variables);
    if let Some([guard, yes, no]) = view.conditional() {
        if yes.constant() == Some(false)
            && no.constant() == Some(true)
            && let Some(read) =
                synthesize_boolean_cell_read(guard, parameter_binding, state, bound_variables)
        {
            return Some(read);
        }
        return Some(SyntaxTerm::If {
            condition: Box::new(bool_truth(operand(guard)?)),
            then_branch: Box::new(operand(yes)?),
            else_branch: Box::new(operand(no)?),
        });
    }
    if let Some([left, right]) = view.equality() {
        return proposition_bool_value(SyntaxProposition::Comparison {
            left: operand(left)?,
            operator: ComparisonOperator::Equal,
            right: operand(right)?,
        })
        .ok();
    }
    if let Some(application) = view.written_call() {
        return synthesize_surface_call(
            application.name(),
            application.arguments(),
            parameter_binding,
            state,
            bound_variables,
        );
    }
    if let Some(variable) = view.variable() {
        if let Some(name) =
            folds::binder_name(false, *variable).or_else(|| bound_variables.get(variable).cloned())
        {
            return Some(name.reference());
        }
        return synthesize_surface_bitvector(
            &OldMachineTerm::bool_cast_stored(
                MachineIntegerType::UInt8,
                crate::kernel::StoredConditionTerm::variable(*variable),
            ),
            parameter_binding,
            state,
            bound_variables,
        );
    }
    if let Some((format, operation, operands)) = view.overflow() {
        return synthesize_written_overflow_bool(
            format,
            operation,
            operands,
            parameter_binding,
            state,
            bound_variables,
        );
    }
    if let crate::kernel::BooleanOperandView::Shared(root) = view
        && view.float_predicate().is_some()
    {
        return raise_kernel_term(root, parameter_binding, state, bound_variables);
    }
    proposition_bool_value(synthesize_surface_atomic_proposition(
        &Proposition::condition_is(view.stored_field(), true),
        parameter_binding,
        state,
        bound_variables,
    )?)
    .ok()
}

/// Whether `expression` reads a `bool` local of `state`, or reads one at a
/// recorded point.
fn names_bool_local(expression: &SyntaxTerm, state: &ExecutionState) -> bool {
    match expression {
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) => state
            .locals()
            .get(name)
            .is_some_and(|value| value.program_type() == ProgramType::Bool),
        SyntaxTerm::ProgramBinding(name) => state
            .locals()
            .get(name)
            .is_some_and(|value| value.program_type() == ProgramType::Bool),
        SyntaxTerm::At { expression, .. } => names_bool_local(expression, state),
        _ => false,
    }
}

fn raise_narrow_literal_comparison(
    format: MachineIntegerType,
    relation: CompareRelation,
    [left, right]: [MachineOperandView<'_>; 2],
    truth: bool,
) -> Option<SyntaxProposition> {
    if !matches!(format.format().bits(), 8 | 16) {
        return None;
    }
    let operand = |term: MachineOperandView<'_>| {
        // Narrow suffixes require a Rust sidecar. An int32 literal under
        // this explicit cast preserves the carrier in all sidecars.
        let value: i32 = term
            .written_literal()?
            .constant_at(format)?
            .to_integer()
            .try_into()
            .expect("a narrow value fits int32");
        synthesize_observation_operand(
            SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(value as u32))),
            format.program_type(),
        )
    };
    let comparison = SyntaxProposition::Comparison {
        left: operand(left)?,
        operator: match relation {
            CompareRelation::Equal => ComparisonOperator::Equal,
            CompareRelation::LessThan => ComparisonOperator::LessThan,
            CompareRelation::LessEqual => ComparisonOperator::LessEqual,
            CompareRelation::GreaterThan => ComparisonOperator::GreaterThan,
            CompareRelation::GreaterEqual => ComparisonOperator::GreaterEqual,
        },
        right: operand(right)?,
    };
    Some(if truth {
        comparison
    } else {
        SyntaxProposition::Not(Box::new(comparison))
    })
}

fn synthesize_surface_atomic_proposition(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    if let Proposition::ConditionIs(condition, zero) = proposition
        && let Some(read) = synthesize_boolean_cell_read(
            condition.operand_view(),
            parameter_binding,
            state,
            bound_variables,
        )
    {
        return Some(SyntaxProposition::Comparison {
            left: read,
            operator: ComparisonOperator::Equal,
            right: bool_literal(!*zero),
        });
    }
    if let Proposition::ConditionIs(condition, value) = proposition {
        let operand = condition.operand_view();
        let equality = if *value {
            ComparisonOperator::Equal
        } else {
            ComparisonOperator::NotEqual
        };
        if let Some((format, operation, arguments)) = operand.overflow() {
            return synthesize_overflow_proposition(
                format,
                operation,
                arguments,
                *value,
                parameter_binding,
                state,
                bound_variables,
            );
        }
        if let Some(pair) = condition.pointer_equality() {
            return synthesize_pointer_equality_proposition(
                pair,
                equality,
                parameter_binding,
                state,
                bound_variables,
            );
        }
        if let Some([left, right]) = operand.algebraic_equality() {
            return Some(SyntaxProposition::Comparison {
                left: raise_kernel_term(&left, parameter_binding, state, bound_variables)?,
                operator: equality,
                right: raise_kernel_term(&right, parameter_binding, state, bound_variables)?,
            });
        }
        // A comparison of Bool literals must lower to the written comparison.
        if let Some([left, right]) = operand.equality()
            && let (Some(left), Some(right)) = (left.constant(), right.constant())
        {
            return Some(SyntaxProposition::Comparison {
                left: bool_literal(left),
                operator: equality,
                right: bool_literal(right),
            });
        }
        if let crate::kernel::KernelTermNode::BoolCompare {
            format,
            relation,
            arguments,
        } = operand.root().node()
            && let Some(comparison) = raise_narrow_literal_comparison(
                *format,
                *relation,
                arguments.each_ref().map(MachineOperandView::Shared),
                *value,
            )
        {
            return Some(comparison);
        }
        if operand.variable().is_some() || operand.is_bool_value_form() {
            let term =
                raise_kernel_term(operand.root(), parameter_binding, state, bound_variables)?;
            let claim = bool_truth(term);
            return Some(if *value {
                claim
            } else {
                SyntaxProposition::Not(Box::new(claim))
            });
        }
    }
    if let Proposition::ConditionIs(condition, value) = proposition
        && let Some((operator, operands)) =
            crate::kernel::machine_integer::comparison::written_integer_comparison(
                condition.operand_view(),
            )
    {
        return raise_integer_comparison(
            operator,
            &operands,
            *value,
            parameter_binding,
            state,
            bound_variables,
        );
    }
    if let Proposition::ConditionIs(condition, polarity) = proposition
        && let Some((format, relation, operands)) = condition.producer_view().comparison()
        && let Some((observed, operator)) =
            comparison_observation_format(format, relation, operands)
    {
        let [left, right] = operands;
        return integer_observation_comparison(
            &left.observe(observed)?.into(),
            operator,
            &right.observe(observed)?.into(),
            *polarity,
            parameter_binding,
            state,
            bound_variables,
        );
    }
    if let Proposition::ConditionIs(condition, true) = proposition
        && let Some((
            MachineIntegerType::Int32 | MachineIntegerType::UInt32,
            CompareRelation::Equal,
            [left, right],
        )) = condition.producer_view().comparison()
        && let Some(variable) = left.written_input_view().variable()
        && crate::kernel::is_load_variable(variable)
        && let Some((point, pointer, kind)) = right.written_read_parts()
        && crate::kernel::registered_load_kind_for_variable(variable) == Some(kind)
    {
        return synthesize_load_defining_equation(
            variable,
            point,
            pointer,
            parameter_binding,
            state,
            bound_variables,
        );
    }
    let machine_comparison = proposition.written_machine_comparison();
    // A `bool` local's truth, C's test `w != 0` at `uint8` of its carrier:
    // the claim on the local, `w` or `not w`, which is what a claim on it
    // lowers to. Compared with an integer, as `w != 0`, it would not lower.
    if let Some((MachineIntegerType::UInt8, CompareRelation::Equal, [left, right], value)) =
        machine_comparison
        && right.bool_constant_value() == Some(false)
        && let Some(word) =
            synthesize_surface_bitvector(left, parameter_binding, state, bound_variables)
        && names_bool_local(&word, state)
    {
        let claim = crate::surface::bool_truth(word);
        return Some(if value {
            SyntaxProposition::Not(Box::new(claim))
        } else {
            claim
        });
    }
    if let Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) = proposition {
        let raise = |value: &crate::kernel::StoredAlgebraicTerm| match value.root() {
            Some(root) => raise_kernel_term(root, parameter_binding, state, bound_variables),
            None => synthesize_surface_algebraic(
                value.old_form(),
                parameter_binding,
                state,
                bound_variables,
            ),
        };
        return Some(SyntaxProposition::Comparison {
            left: raise(left)?,
            operator: ComparisonOperator::Equal,
            right: raise(right)?,
        });
    }
    if let Proposition::Equal(Term::Sequence(left), Term::Sequence(right)) = proposition {
        return Some(SyntaxProposition::Comparison {
            left: synthesize_surface_sequence(left, parameter_binding, state, bound_variables)?,
            operator: ComparisonOperator::Equal,
            right: synthesize_surface_sequence(right, parameter_binding, state, bound_variables)?,
        });
    }
    if let Proposition::SequenceMembership { element, sequence } = proposition {
        let element = synthesize_retained_sequence_element(
            element.retained(),
            parameter_binding,
            state,
            bound_variables,
        )?;
        return Some(SyntaxProposition::Comparison {
            left: element,
            operator: ComparisonOperator::In,
            right: synthesize_surface_sequence(
                sequence,
                parameter_binding,
                state,
                bound_variables,
            )?,
        });
    }
    // The hidden resource-state argument has no written spelling. A
    // predicate's array source point is followed by its pointer, so each
    // argument can be raised at its own recorded point.
    if let Proposition::Predicate {
        name,
        arguments: kernel_arguments,
    } = proposition
    {
        if let Some(surface) = super::program_termination::predicate_spelling(name) {
            return Some(surface);
        }
        // Type evidence about a pointer is `is_a<T>(p)`. Its class is the one
        // the pointer's evidence carries, and names this exact fact.
        if crate::kernel::is_object_type_predicate_name(name) {
            let [Term::ProgramValue(argument)] = kernel_arguments.as_slice() else {
                return None;
            };
            let pointer = argument.pointer()?;
            let class = pointer.object_class()?;
            if crate::kernel::object_type_predicate_name(&class) != *name {
                return None;
            }
            return Some(SyntaxProposition::IsA {
                class,
                pointer: synthesize_surface_pointer_expression(
                    pointer,
                    parameter_binding,
                    state,
                    bound_variables,
                )?,
            });
        }
        let mut call_arguments = Vec::new();
        let mut index = usize::from(matches!(
            kernel_arguments.first(),
            Some(Term::ExecutionState(_))
        ));
        while index < kernel_arguments.len() {
            match &kernel_arguments[index] {
                Term::ArrayReadPoint(point) => {
                    let Term::ProgramValue(value) = kernel_arguments.get(index + 1)? else {
                        return None;
                    };
                    let pointer = value.pointer()?;
                    call_arguments.push(synthesize_at_read_origin(point, state, |selected| {
                        raise_predicate_pointer_argument(
                            pointer,
                            parameter_binding,
                            selected,
                            bound_variables,
                        )
                    })?);
                    index += 2;
                }
                Term::ProgramValue(value) => {
                    let expression = if let Some(pointer) = value.pointer() {
                        raise_predicate_pointer_argument(
                            pointer,
                            parameter_binding,
                            state,
                            bound_variables,
                        )?
                    } else {
                        MachineIntegerType::from_program_type(value.program_type())?;
                        if let Some(root) = value.producer_root() {
                            raise_kernel_term(&root, parameter_binding, state, bound_variables)?
                        } else {
                            let (_, MachineOperandView::Old(word)) =
                                value.value().written_machine()?
                            else {
                                return None;
                            };
                            synthesize_surface_bitvector(
                                word,
                                parameter_binding,
                                state,
                                bound_variables,
                            )?
                        }
                    };
                    call_arguments.push(expression);
                    index += 1;
                }
                _ => return None,
            }
        }
        return Some(SyntaxProposition::PredicateCall {
            name: crate::kernel::predicate_source_name(name)?.to_string(),
            arguments: call_arguments,
        });
    }
    if let Proposition::ResourceViewable {
        memory, resource, ..
    } = proposition
    {
        let viewable = SyntaxProposition::ResourceViewable {
            resource: synthesize_surface_resource_subject(
                resource,
                parameter_binding,
                state,
                bound_variables,
            )?,
        };
        if state.memory() == memory {
            return Some(viewable);
        }
        let selector = if SYNTHESIS_ENTRY_STATE.with(|slot| {
            slot.borrow()
                .as_ref()
                .is_some_and(|entry| entry.memory() == memory)
        }) {
            ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region: CodeRegionRef::Function,
                kind: ProgramPointKind::Entry,
            })
        } else {
            SYNTHESIS_REFERENCE_STATE.with(|slot| {
                let slot = slot.borrow();
                let (retained_state, selector) = slot.as_ref()?;
                (retained_state.memory() == memory).then(|| selector.clone())
            })?
        };
        return Some(SyntaxProposition::At {
            selector,
            proposition: Box::new(viewable),
        });
    }
    if let Proposition::ResourceContains { parent, child } = proposition {
        return Some(SyntaxProposition::Contains {
            parent: synthesize_surface_resource_subject(
                parent,
                parameter_binding,
                state,
                bound_variables,
            )?,
            child: synthesize_surface_resource_subject(
                child,
                parameter_binding,
                state,
                bound_variables,
            )?,
        });
    }
    if let Proposition::ResourceSeparate { left, right } = proposition {
        return Some(SyntaxProposition::Separate {
            left: synthesize_surface_resource_subject(
                left,
                parameter_binding,
                state,
                bound_variables,
            )?,
            right: synthesize_surface_resource_subject(
                right,
                parameter_binding,
                state,
                bound_variables,
            )?,
        });
    }
    if let Proposition::MemoryReadDefined {
        at,
        memory,
        pointer,
        value_type,
        ..
    } = proposition
    {
        let matches_point = |candidate: &ExecutionState| match at {
            Some(id) => candidate.observation_point_id() == Some(*id),
            None => candidate.memory() == memory,
        };
        let historical = if matches_point(state) {
            None
        } else {
            Some(
                SYNTHESIS_ENTRY_STATE
                    .with(|slot| {
                        let slot = slot.borrow();
                        let entry = slot.as_ref().filter(|entry| matches_point(entry))?;
                        Some((
                            ProgramPointSelector::ProgramPoint(ProgramPointRef {
                                region: CodeRegionRef::Function,
                                kind: ProgramPointKind::Entry,
                            }),
                            entry.clone(),
                        ))
                    })
                    .or_else(|| {
                        SYNTHESIS_REFERENCE_STATE.with(|slot| {
                            let slot = slot.borrow();
                            let (retained, selector) = slot.as_ref()?;
                            matches_point(retained).then(|| (selector.clone(), retained.clone()))
                        })
                    })
                    .or_else(|| {
                        SYNTHESIS_RECORDED_POINTS.with(|slot| {
                            let slot = slot.borrow();
                            let points = slot.as_ref()?;
                            let selector = points.point_name((*at)?)?;
                            let recorded = points.get_exact(selector)?;
                            matches_point(recorded).then(|| (selector.clone(), recorded.clone()))
                        })
                    })?,
            )
        };
        let read_state = historical.as_ref().map_or(state, |(_, state)| state);
        let pointer = synthesize_surface_pointer_expression(
            pointer,
            parameter_binding,
            read_state,
            bound_variables,
        )?;
        let validity = SyntaxProposition::Defined {
            expression: synthesize_typed_load(pointer, *value_type),
        };
        return Some(match historical {
            Some((selector, _)) => SyntaxProposition::At {
                selector,
                proposition: Box::new(validity),
            },
            None => validity,
        });
    }
    if let Proposition::MemoryLoadable {
        memory,
        point,
        base,
        bytes,
        wide,
    } = proposition
    {
        // A loadability fact names the point whose state it reads; its
        // memory is that point's own (`Proposition::memory_loadable`). A
        // fact at this state's point is the bare range; one at another
        // recorded point is spelled there, `at(point, viewable(..))`. A
        // point with no recorded name has no spelling here.
        let current_point = point.id().is_some() && point.id() == state.memory_point().id();
        let entry_memory = SYNTHESIS_ENTRY_STATE.with(|slot| {
            slot.borrow()
                .as_ref()
                .is_some_and(|entry| entry.memory() == memory)
        });
        let reference_memory = SYNTHESIS_REFERENCE_STATE.with(|slot| {
            slot.borrow()
                .as_ref()
                .is_some_and(|(retained_state, _)| retained_state.memory() == memory)
        });
        if !current_point && state.memory() != memory && !entry_memory && !reference_memory {
            let (selector, recorded) = SYNTHESIS_RECORDED_POINTS.with(|slot| {
                let slot = slot.borrow();
                let (selector, recorded) = slot.as_ref()?.recorded_point_holding(point.id()?)?;
                Some((selector.clone(), recorded.clone()))
            })?;
            let loadable = synthesize_viewable_segment(
                base,
                bytes.operand_view(),
                *wide,
                parameter_binding,
                &recorded,
                bound_variables,
            )?;
            return Some(SyntaxProposition::At {
                selector,
                proposition: Box::new(loadable),
            });
        }
        let loadable = synthesize_viewable_segment(
            base,
            bytes.operand_view(),
            *wide,
            parameter_binding,
            state,
            bound_variables,
        )?;
        if current_point || state.memory() == memory {
            return Some(loadable);
        }
        if entry_memory {
            return Some(SyntaxProposition::At {
                selector: ProgramPointSelector::ProgramPoint(ProgramPointRef {
                    region: CodeRegionRef::Function,
                    kind: ProgramPointKind::Entry,
                }),
                proposition: Box::new(loadable),
            });
        }
        let selector = SYNTHESIS_REFERENCE_STATE
            .with(|slot| slot.borrow().as_ref().map(|(_, selector)| selector.clone()))?;
        return Some(SyntaxProposition::At {
            selector,
            proposition: Box::new(loadable),
        });
    }
    if let Proposition::Not(body) = proposition {
        return Some(SyntaxProposition::Not(Box::new(
            synthesize_surface_proposition_with_bound_variables(
                body,
                parameter_binding,
                state,
                bound_variables,
            )?,
        )));
    }
    let Proposition::ConditionIs(condition, value) = proposition else {
        return None;
    };
    let raise_float = |operand: crate::kernel::FloatOperandView<'_>| {
        let imported;
        let root = match operand {
            crate::kernel::FloatOperandView::Shared(root) => root,
            crate::kernel::FloatOperandView::Native(format, term) => {
                imported = crate::kernel::KernelTermImport::default().float(format, term);
                &imported
            }
        };
        let raised = raise_kernel_term(root, parameter_binding, state, bound_variables)?;
        // A comparison otherwise reads a written sum as Integer arithmetic.
        if operand.binary().is_some() || operand.negate().is_some() {
            synthesize_observation_operand(raised, operand.format().program_type())
        } else {
            Some(raised)
        }
    };
    let float_predicate =
        if let Some((_, operator, [left, right])) = condition.operand_view().float_comparison() {
            Some(SyntaxProposition::Comparison {
                left: raise_float(left)?,
                operator: surface_float_comparison_operator(operator),
                right: raise_float(right)?,
            })
        } else if let Some((_, classification, operand)) =
            condition.operand_view().float_classification()
        {
            Some(SyntaxProposition::FloatClassification {
                expression: raise_float(operand)?,
                classification: surface_float_classification(classification),
            })
        } else {
            None
        };
    if let Some(predicate) = float_predicate {
        // Opposite order operators are not equivalent under IEEE NaN semantics.
        return Some(if *value {
            predicate
        } else {
            SyntaxProposition::Not(Box::new(predicate))
        });
    }
    if let Some(condition) = condition.operand_view().constant() {
        // The `bool` literal lowers to exactly this constant condition. A
        // closed comparison such as `0 == 1` does not: lowering retains it.
        let literal = SyntaxProposition::Value(crate::surface::bool_literal(condition));
        return Some(if *value {
            literal
        } else {
            SyntaxProposition::Not(Box::new(literal))
        });
    }
    let (format, relation, operands @ [left, right], _) = machine_comparison?;
    let operator = match relation {
        CompareRelation::Equal => ComparisonOperator::Equal,
        CompareRelation::LessThan => ComparisonOperator::LessThan,
        CompareRelation::LessEqual => ComparisonOperator::LessEqual,
        CompareRelation::GreaterThan => ComparisonOperator::GreaterThan,
        CompareRelation::GreaterEqual => ComparisonOperator::GreaterEqual,
    };
    if let Some([left, right]) =
        crate::kernel::machine_integer::comparison::int32_fold_equality_operands(
            format,
            relation,
            operands.map(MachineOperandView::Old),
        )
    {
        let observe = |term: crate::kernel::MachineOperandView<'_>| -> Option<crate::kernel::SharedIntegerTerm> {
            term.observe(MachineIntegerType::Int32).map(Into::into)
        };
        return integer_observation_comparison(
            &observe(left)?,
            if *value {
                ComparisonOperator::Equal
            } else {
                ComparisonOperator::NotEqual
            },
            &observe(right)?,
            true,
            parameter_binding,
            state,
            bound_variables,
        );
    }
    if format == MachineIntegerType::UInt32 && relation != CompareRelation::Equal {
        let comparison = synthesize_unsigned_comparison(
            operator,
            operands,
            parameter_binding,
            state,
            bound_variables,
        )?;
        return Some(if *value {
            comparison
        } else {
            SyntaxProposition::Not(Box::new(comparison))
        });
    }
    // Keep the narrow interpretation even when rewriting removed the last
    // symbolic operand. Observing a literal as Integer would discard its type.
    if matches!(
        format,
        MachineIntegerType::Int8
            | MachineIntegerType::UInt8
            | MachineIntegerType::Int16
            | MachineIntegerType::UInt16
    ) {
        if let Some(comparison) = raise_narrow_literal_comparison(
            format,
            relation,
            operands.map(MachineOperandView::Old),
            *value,
        ) {
            return Some(comparison);
        }
        // Symbolic observations retain their established Integer spelling.
        let observe = |term: &OldMachineTerm| -> Option<crate::kernel::SharedIntegerTerm> {
            crate::kernel::IntegerTerm::from_machine(format, term.clone()).map(Into::into)
        };
        use crate::kernel::IntegerComparisonOperator as Op;
        let operator = match relation {
            CompareRelation::LessThan => Op::LessThan,
            CompareRelation::LessEqual => Op::LessEqual,
            CompareRelation::GreaterThan => Op::GreaterThan,
            CompareRelation::GreaterEqual => Op::GreaterEqual,
            CompareRelation::Equal => Op::Equal,
        };
        return raise_integer_comparison(
            operator,
            &[observe(left)?, observe(right)?],
            *value,
            parameter_binding,
            state,
            bound_variables,
        );
    }
    let direct_format = if relation == CompareRelation::Equal {
        matches!(
            format,
            MachineIntegerType::Int32 | MachineIntegerType::UInt32 | MachineIntegerType::Int64
        )
    } else {
        matches!(
            format,
            MachineIntegerType::Int32 | MachineIntegerType::Int64 | MachineIntegerType::UInt64
        )
    };
    if !direct_format {
        return None;
    }
    // An `int32` order reads its operands' words as `int32`. An operand
    // spelled in `uint32` (a `uint32` local or parameter whose word a sign
    // cast compared signed) would make the spelled comparison unsigned, a
    // different fact, so it is written converted, as `u as int32 < 0`.
    let signed_word = format == MachineIntegerType::Int32;
    let signed_order = signed_word && relation != CompareRelation::Equal;
    let unsigned_word_equality =
        format == MachineIntegerType::UInt32 && relation == CompareRelation::Equal;
    // A 64-bit equality the source wrote between a 64-bit word and a 32-bit
    // one holds the narrow operand widened. Writing that widening as a cast
    // gives two operands of one format, which lower to a different
    // comparison; the narrow operand is written as the source had it and
    // lowering widens it again. Against a constant the cast stays: lowering
    // decides or narrows a widened word compared with a literal, so only the
    // one-format comparison keeps it.
    fn widened(term: &OldMachineTerm) -> Option<(&OldMachineTerm, bool)> {
        match term {
            cast_term!(Int64From32, value) | cast_term!(UInt64FromInt32, value) => {
                Some((value.as_ref(), false))
            }
            cast_term!(Int64FromUInt32, value) | cast_term!(UInt64From32, value) => {
                Some((value.as_ref(), true))
            }
            _ => None,
        }
    }
    let wide_constant =
        |term: &OldMachineTerm| term.int64_as_const().is_some() || term.uint64_as_const().is_some();
    let narrow_operand = (format == MachineIntegerType::Int64
        && relation == CompareRelation::Equal)
        .then(|| match (widened(left), widened(right)) {
            (Some(narrow), None) if !wide_constant(right) => Some((left, narrow)),
            (None, Some(narrow)) if !wide_constant(left) => Some((right, narrow)),
            _ => None,
        })
        .flatten();
    // A 64-bit equality the source wrote between `unsigned long` reads is
    // spelled unsigned throughout; see [`wide_equality_is_unsigned`].
    let wide_equality = format == MachineIntegerType::Int64
        && relation == CompareRelation::Equal
        && narrow_operand.is_none();
    // A variable is classified by the spelling that names it, and that same
    // spelling is the operand an unsigned equality writes.
    let named = [left, right].map(|term| {
        wide_equality
            .then(|| named_wide_variable(term, parameter_binding, state, bound_variables))
            .flatten()
    });
    let unsigned_equality = wide_equality
        && wide_equality_is_unsigned([0, 1].map(|index| {
            named[index].as_ref().map_or_else(
                || wide_operand_sign([left, right][index], parameter_binding, state),
                |(_, sign)| *sign,
            )
        }));
    let observed = std::cell::Cell::new(false);
    let operand = |term: &OldMachineTerm| {
        if let Some((widening, (narrow, unsigned))) = narrow_operand
            && std::ptr::eq(widening, term)
        {
            let narrow =
                synthesize_surface_bitvector(narrow, parameter_binding, state, bound_variables)?;
            return if unsigned {
                synthesize_uint32_operand(narrow)
            } else {
                synthesize_int32_operand(narrow)
            };
        }
        // A `uint32` equality's constant whose word reads negative as an
        // `int32` is written as its `uint32` value: the word it compares is
        // the same either way, but `-56` beside a `uint32` value would read
        // as a claim it cannot satisfy. A smaller constant reads alike beside
        // a `uint32` expression, which gives it that type; beside another
        // literal nothing does, so it keeps its suffix: `0u32 != 4000000000u32`,
        // not `0 != 4000000000u32`.
        let sibling = if std::ptr::eq(term, left) {
            right
        } else {
            left
        };
        if unsigned_word_equality
            && let Some(bits) = term.constant32()
            && (bits >= 1 << 31 || sibling.constant32().is_some())
        {
            return Some(SyntaxTerm::ProgramExpression(
                crate::kernel::program_expression::uint32_literal(bits),
            ));
        }
        // Wide comparisons retain signedness at each read and operation.
        // Reconstruct their shared operands rather than defaulting a Bits64
        // read to int64 before an unsigned operation consumes it.
        let expression = if matches!(
            format,
            MachineIntegerType::Int64 | MachineIntegerType::UInt64
        ) {
            let root = crate::kernel::KernelTermImport::default().machine(format, term);
            match root.node() {
                // A 64-bit equality reads both words at its own format,
                // so a call there is the call as declared: lowering
                // `x == f(..)` reads `f`'s word at the equality's format
                // itself. A narrower call would be a widening cast here,
                // not a bare call, so no width changes. Casting the call
                // to the format would lower to a cast node instead.
                crate::kernel::KernelTermNode::Call { name, arguments }
                    if relation == CompareRelation::Equal =>
                {
                    raise_call(name, arguments, parameter_binding, state, bound_variables)?
                }
                // A read there is likewise the read as written, `s.value`,
                // and not a typed word read at the equality's signedness
                // (`load<int64>(&s)`), which lowers to a different read.
                crate::kernel::KernelTermNode::MemoryLoad { .. }
                    if relation == CompareRelation::Equal
                        && let Some(read) = synthesize_surface_bitvector(
                            term,
                            parameter_binding,
                            state,
                            bound_variables,
                        ) =>
                {
                    read
                }
                _ => raise_kernel_term(&root, parameter_binding, state, bound_variables)?,
            }
        } else {
            synthesize_surface_bitvector(term, parameter_binding, state, bound_variables)?
        };
        let mut expression = expression;
        if signed_word {
            spell_signed_low_word_operand(MachineOperandView::Old(term), &mut expression);
        }
        // A bare arithmetic expression in a reparsed equality can become Integer arithmetic.
        // Give the generated uint32 word expression an explicit machine context.
        if unsigned_word_equality
            && matches!(
                term,
                OldMachineTerm::RetainedBinary {
                    format: MachineIntegerType::Int32 | MachineIntegerType::UInt32,
                    op: MachineBinaryOp::Add
                        | MachineBinaryOp::Subtract
                        | MachineBinaryOp::Multiply,
                    ..
                }
            )
            && matches!(
                expression,
                SyntaxTerm::Add(..) | SyntaxTerm::Subtract(..) | SyntaxTerm::Multiply(..)
            )
        {
            synthesize_uint32_operand(expression)
        } else if (matches!(
            term,
            OldMachineTerm::RetainedBinary {
                format: operand_format,
                op: MachineBinaryOp::Add
                    | MachineBinaryOp::Subtract
                    | MachineBinaryOp::Multiply
                    | MachineBinaryOp::Divide,
                ..
            } if *operand_format == format
        ) || matches!(term, OldMachineTerm::Cast { to, .. } if *to == format))
            // A machine comparison over C arithmetic, or over a conversion,
            // at its own format lowers as an Integer comparison of
            // observations, so it raises as one: both sides become
            // `to_integer(..)` below. The kernel term decides, not its
            // spelling: arithmetic the store now holds under a variable's
            // name raises as that name, and `i <= n` would lower to an
            // Integer comparison of the names. `>` and `>=` keep their
            // spelling, whose Integer form lowers with its operands swapped.
            && !matches!(
                relation,
                CompareRelation::GreaterThan | CompareRelation::GreaterEqual
            )
            && !bitvector_spells_uint32(term, parameter_binding, state, bound_variables)
        {
            observed.set(true);
            Some(SyntaxTerm::Call {
                name: "to_integer".into(),
                arguments: vec![expression],
            })
        } else if (signed_word && is_signed_variable_arithmetic32(term, &expression))
            || (signed_order
                && (bitvector_spells_uint32(term, parameter_binding, state, bound_variables)
                    || matches!(
                        expression,
                        SyntaxTerm::Add(..) | SyntaxTerm::Subtract(..) | SyntaxTerm::Multiply(..)
                    )))
        {
            synthesize_int32_operand(expression)
        } else {
            Some(expression)
        }
    };
    // Both operands are synthesized before either refusal is read, as
    // they were before the conversion: synthesis charges work.
    let (surface_left, surface_right) = if unsigned_equality {
        let [named_left, named_right] = named;
        let unsigned = |term, named: Option<(SyntaxTerm, WideOperandSign)>| match named {
            Some((spelled, _)) => Some(spelled),
            None => {
                synthesize_unsigned_wide_operand(term, parameter_binding, state, bound_variables)
            }
        };
        (unsigned(left, named_left), unsigned(right, named_right))
    } else {
        (operand(left), operand(right))
    };
    let (mut surface_left, mut surface_right) = (surface_left?, surface_right?);
    if observed.get() {
        for expression in [&mut surface_left, &mut surface_right] {
            if !is_integer_observation(expression) {
                *expression = SyntaxTerm::Call {
                    name: "to_integer".into(),
                    arguments: vec![expression.clone()],
                };
            }
        }
    }
    // A comparison with an arithmetic operand reads as exact Integer
    // arithmetic of its observations (`docs/reference/language/index.md`). A 64-bit
    // comparison raised without observation keeps its C meaning written with
    // each arithmetic operand converted to its own type: the conversion is
    // the identity, so it lowers to the same word, and its text reparses as
    // a machine comparison.
    if !observed.get()
        && narrow_operand.is_none()
        && matches!(
            format,
            MachineIntegerType::Int64 | MachineIntegerType::UInt64
        )
    {
        let own = if unsigned_equality || format == MachineIntegerType::UInt64 {
            ProgramType::UInt64
        } else {
            ProgramType::Int64
        };
        for expression in [&mut surface_left, &mut surface_right] {
            if crate::surface::parser::has_arithmetic_spine(expression) {
                *expression = synthesize_observation_operand(expression.clone(), own)?;
            }
        }
    }
    let comparison = SyntaxProposition::Comparison {
        left: surface_left,
        operator,
        right: surface_right,
    };
    if *value {
        Some(comparison)
    } else if operator == ComparisonOperator::Equal {
        let SyntaxProposition::Comparison { left, right, .. } = comparison else {
            unreachable!()
        };
        Some(SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::NotEqual,
            right,
        })
    } else {
        Some(SyntaxProposition::Not(Box::new(comparison)))
    }
}

fn is_signed_variable_arithmetic32(term: &OldMachineTerm, expression: &SyntaxTerm) -> bool {
    matches!(
        term,
        OldMachineTerm::RetainedBinary {
            format: MachineIntegerType::Int32,
            op: MachineBinaryOp::Add | MachineBinaryOp::Subtract | MachineBinaryOp::Multiply,
            left,
            right,
        } if matches!((left.as_ref(), right.as_ref()), (OldMachineTerm::RetainedVariable(_), OldMachineTerm::RetainedVariable(_)))
    ) && matches!(
        expression,
        SyntaxTerm::Add(..) | SyntaxTerm::Subtract(..) | SyntaxTerm::Multiply(..)
    )
}

/// Surface Integer observations can lower to a raw machine comparison. The
/// conditional arms or the packed address operands supply its unsigned width.
fn comparison_observation_format(
    format: MachineIntegerType,
    relation: CompareRelation,
    operands: [MachineOperandView<'_>; 2],
) -> Option<(MachineIntegerType, ComparisonOperator)> {
    if !matches!(format.format().bits(), 32 | 64) {
        return None;
    }
    let operator = match relation {
        CompareRelation::LessThan => ComparisonOperator::LessThan,
        CompareRelation::LessEqual => ComparisonOperator::LessEqual,
        CompareRelation::Equal => ComparisonOperator::Equal,
        _ => return None,
    };
    if format == MachineIntegerType::Int64
        && relation == CompareRelation::Equal
        && compares_unsigned_bits_to_address(operands)
    {
        return Some((MachineIntegerType::UInt64, operator));
    }
    let conditional = |term: MachineOperandView<'_>, observed| {
        term.conditional_view().is_some_and(|(_, arms)| {
            arms.into_iter()
                .any(|arm| arm.integer_conversion_destination() == Some(observed))
        })
    };
    let observed = if format == MachineIntegerType::Int64
        && relation == CompareRelation::Equal
        && operands
            .into_iter()
            .any(|term| conditional(term, MachineIntegerType::UInt64))
    {
        MachineIntegerType::UInt64
    } else {
        format
    };
    (operands.into_iter().any(|term| conditional(term, observed))
        && operands.into_iter().all(|term| {
            conditional(term, observed)
                || term.integer_conversion_destination() == Some(observed)
                || term.variable().is_some()
                || term
                    .literal()
                    .is_some_and(|word| observed.constant_from_term(&word).is_some())
        }))
    .then_some((observed, operator))
}

/// The low-word node carries no destination signedness. Retarget its cast
/// in a signed comparison or its immediate conditional arms.
fn spell_signed_low_word_operand(term: MachineOperandView<'_>, expression: &mut SyntaxTerm) {
    let low_word = |term: MachineOperandView<'_>, expression: &mut SyntaxTerm| {
        if matches!(term.cast(), Some((MachineCastSpelling::UInt32From64, ..)))
            && let SyntaxTerm::CUnary {
                lowered: ProgramExpression::Cast { target_type, .. },
                ..
            } = expression
            && *target_type == ProgramType::UInt32
        {
            *target_type = ProgramType::Int32;
        }
    };
    if let (
        Some((_, [then_term, else_term])),
        SyntaxTerm::If {
            then_branch,
            else_branch,
            ..
        },
    ) = (term.conditional_view(), &mut *expression)
    {
        low_word(then_term, then_branch);
        low_word(else_term, else_branch);
    } else {
        low_word(term, expression);
    }
}

/// Preserve the Integer context without introducing a lexical binding.
pub(super) fn integer_typed_expression(value: SyntaxTerm) -> SyntaxTerm {
    SyntaxTerm::IntegerContext(Box::new(value))
}

/// Spell compound word comparisons as Integer observations in an arm label.
/// Written arithmetic can otherwise be elaborated as mathematical arithmetic
/// before the comparison sees its native operand type.
pub(super) fn spell_conjunct_observations(goal: &Proposition, surface: &mut SyntaxProposition) {
    match (goal, surface) {
        (Proposition::And(a, b), SyntaxProposition::And(left, right))
        | (Proposition::Or(a, b), SyntaxProposition::Or(left, right))
        | (Proposition::Implies(a, b), SyntaxProposition::Implies(left, right)) => {
            spell_conjunct_observations(a, left);
            spell_conjunct_observations(b, right);
        }
        (Proposition::Not(body), SyntaxProposition::Not(surface_body))
        | (
            Proposition::ForAll { body, .. },
            SyntaxProposition::ForAll {
                body: surface_body, ..
            },
        )
        | (
            Proposition::Exists { body, .. },
            SyntaxProposition::Exists {
                body: surface_body, ..
            },
        ) => {
            spell_conjunct_observations(body, surface_body);
        }
        (goal @ Proposition::ConditionIs(..), SyntaxProposition::Not(surface_body)) => {
            spell_conjunct_observations(goal, surface_body);
        }
        (goal, SyntaxProposition::Comparison { left, right, .. }) => {
            if let Proposition::ConditionIs(condition, _) = goal
                && let Some((format, _, operands)) = condition.operand_view().comparison()
                && matches!(
                    format,
                    MachineIntegerType::Int32 | MachineIntegerType::Int64
                )
                && operands.iter().any(|operand| {
                    matches!(
                        operand.binary(),
                        Some((
                            _,
                            MachineBinaryOp::Add
                                | MachineBinaryOp::Subtract
                                | MachineBinaryOp::Multiply,
                            _
                        ))
                    )
                })
            {
                // A side the comparison raiser already spelled as an
                // Integer observation keeps it: observing it again lowers
                // to the same fact but reads as a second conversion.
                for expression in [left, right] {
                    if !is_integer_observation(expression) {
                        *expression = SyntaxTerm::Call {
                            name: "to_integer".into(),
                            arguments: vec![expression.clone()],
                        };
                    }
                }
            }
        }
        _ => {}
    }
}

/// An operand already spelled as the Integer observation `to_integer(e)`.
fn is_integer_observation(expression: &SyntaxTerm) -> bool {
    matches!(expression, SyntaxTerm::Call { name, arguments } if name == "to_integer" && arguments.len() == 1)
}

/// A packed unsigned word compared with the numeric address of a pointer.
fn compares_unsigned_bits_to_address(operands: [MachineOperandView<'_>; 2]) -> bool {
    operands.iter().any(|word| word.integer_address().is_some())
        && operands.iter().any(|word| {
            matches!(
                word.binary(),
                Some((
                    MachineIntegerType::UInt64,
                    MachineBinaryOp::BitwiseAnd
                        | MachineBinaryOp::BitwiseOr
                        | MachineBinaryOp::BitwiseXor,
                    _
                ))
            )
        })
}

/// Opaque specification applications retain their source boundary.

fn raise_integer_comparison(
    operator: crate::kernel::IntegerComparisonOperator,
    operands: &[crate::kernel::SharedIntegerTerm; 2],
    value: bool,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    integer_observation_comparison(
        &operands[0],
        operator.into(),
        &operands[1],
        value,
        parameter_binding,
        state,
        bound_variables,
    )
}

/// An Integer comparison of two Integer terms, printed by
/// `print_comparison`: an Integer marking appears only when neither raised
/// operand spells an Integer, such as `3 == n` after a rewrite removed the
/// last observation.
#[allow(clippy::too_many_arguments)]
fn integer_observation_comparison(
    left: &crate::kernel::SharedIntegerTerm,
    operator: ComparisonOperator,
    right: &crate::kernel::SharedIntegerTerm,
    value: bool,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let integer_calls = integer_call_names([left, right]);
    let comparison = crate::surface::print_comparison(
        crate::surface::ComparisonKind::Integer,
        synthesize_surface_integer(left, parameter_binding, state, bound_variables)?,
        operator,
        synthesize_surface_integer(right, parameter_binding, state, bound_variables)?,
        &|name| integer_calls.contains(name),
    );
    Some(if value {
        comparison
    } else {
        SyntaxProposition::Not(Box::new(comparison))
    })
}

/// The names of the Integer-valued calls on the arithmetic spine of these
/// Integer terms: the calls their raised Syntax can show where
/// `spells_integer` looks. A call is Integer by its declaration, which the
/// kernel call node's type records. One visit per spine node.
fn integer_call_names<'t>(
    terms: impl IntoIterator<Item = &'t crate::kernel::SharedIntegerTerm>,
) -> BTreeSet<String> {
    use crate::kernel::KernelTermNode as N;
    let mut import = crate::kernel::KernelTermImport::default();
    let mut pending = terms
        .into_iter()
        .map(|term| import.integer(term))
        .collect::<Vec<_>>();
    let mut names = BTreeSet::new();
    while let Some(root) = pending.pop() {
        match root.node() {
            N::Call { name, .. } if matches!(root.ty(), crate::kernel::KernelType::Integer) => {
                names.insert(name.to_string());
            }
            N::IntegerOperation { arguments, .. } => pending.extend(arguments.iter().cloned()),
            _ => {}
        }
    }
    names
}

fn synthesize_surface_integer(
    term: &crate::kernel::SharedIntegerTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    crate::surface::proof::raise_lower_audit::spelling(
        || crate::surface::proof::raise_lower_audit::term_head("integer", &term),
        || synthesize_surface_integer_unaudited(term, parameter_binding, state, bound_variables),
    )
}

fn synthesize_surface_integer_unaudited(
    term: &crate::kernel::SharedIntegerTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    // Keep the carrier's bridge identity: a native clone and re-intern here
    // discards the caller's shared handoff before reaching the common renderer.
    let term = crate::kernel::KernelTermImport::default().integer(term);
    raise_kernel_term(&term, parameter_binding, state, bound_variables)
}

/// Bare machine syntax and explicit Integer observations can lower to
/// different comparisons of the same read. Choose the source form for the
/// stored guard before embedding it in the machine conditional.
fn raise_machine_comparison_guard(
    guard: &crate::kernel::KernelTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let view = crate::kernel::BooleanOperandView::Shared(guard);
    if let Some((operator, operands)) =
        crate::kernel::machine_integer::comparison::written_integer_comparison(view)
    {
        return raise_integer_comparison(
            operator,
            &operands,
            true,
            parameter_binding,
            state,
            bound_variables,
        );
    }
    None
}

// The comparison renderer spells a proposition used as a Bool via
// `if guard { true } else { false }`. An Integer or algebraic `if` expects a
// proposition directly, so recover the comparison instead of wrapping it.
fn raise_value_if_guard(
    guard: &crate::kernel::KernelTerm,
    expression: SyntaxTerm,
) -> SyntaxProposition {
    use crate::kernel::KernelTermNode as Node;
    match (guard.node(), expression) {
        (Node::BoolLiteral(_), literal) => SyntaxProposition::Value(literal),
        (
            Node::BoolCompare { .. } | Node::IntegerCompare { .. },
            SyntaxTerm::If {
                condition,
                then_branch,
                else_branch,
            },
        ) if bool_literal_value(&then_branch) == Some(true)
            && bool_literal_value(&else_branch) == Some(false) =>
        {
            *condition
        }
        (_, expression) => bool_truth(expression),
    }
}

// Keep this construction outside the recursive general dispatch frame.
fn raise_algebraic_if<'a>(
    arguments: &'a [crate::kernel::KernelTerm; 3],
    mut raise: impl FnMut(&'a crate::kernel::KernelTerm) -> Option<SyntaxTerm>,
) -> Option<SyntaxTerm> {
    Some(SyntaxTerm::If {
        condition: Box::new(raise_value_if_guard(&arguments[0], raise(&arguments[0])?)),
        then_branch: Box::new(raise(&arguments[1])?),
        else_branch: Box::new(raise(&arguments[2])?),
    })
}

// Complete pointer call arguments use their exact proof-local source name,
// just as native arguments do. General pointer-expression synthesis can pick
// an address spelling with different producer metadata; it is not this
// argument boundary's policy.
fn raise_call_argument(
    term: &crate::kernel::KernelTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    use crate::kernel::KernelTermNode as Node;
    match term.node() {
        Node::ObservedPointer(value) => {
            raise_call_argument(value.source(), parameter_binding, state, bound_variables)
        }
        // A pointer a proof name holds is spelled by that name; any other
        // pointer argument is spelled as the pointer itself.
        Node::Pointer(value)
        | Node::PointerRead { value, .. }
        | Node::PointerArithmetic { value, .. }
        | Node::PointerCall { value, .. }
            if let Some(name) = pointer_names::shared_name(value) =>
        {
            Some(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                name.into(),
            )))
        }
        // A null pointer argument is the literal `0` the parameter's type
        // reads, as source writes it; an `int32` zero would not fit it.
        Node::Pointer(_) | Node::PointerRead { .. } | Node::PointerArithmetic { .. }
            if matches!(
                term.old_pointer_value(),
                Some(ProgramValue::Pointer(pointer)) if pointer.address() == &Address::null()
            ) =>
        {
            Some(SyntaxTerm::IntegerLiteral("0".into()))
        }
        _ => raise_kernel_term(term, parameter_binding, state, bound_variables),
    }
}

fn raise_call(
    name: &str,
    arguments: &[crate::kernel::KernelTerm],
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    Some(SyntaxTerm::Call {
        name: generic_instance_source_name(name).into(),
        arguments: arguments
            .iter()
            .map(|argument| {
                raise_call_argument(argument, parameter_binding, state, bound_variables)
            })
            .collect::<Option<Vec<_>>>()?,
    })
}

fn surface_float_classification(
    classification: crate::kernel::FloatClassification,
) -> syntax::CFloatClassification {
    use crate::kernel::FloatClassification as C;
    match classification {
        C::Finite => syntax::CFloatClassification::Finite,
        C::Infinite => syntax::CFloatClassification::Infinite,
        C::Zero => syntax::CFloatClassification::Zero,
        C::Subnormal => syntax::CFloatClassification::Subnormal,
        C::Nan => syntax::CFloatClassification::Nan,
    }
}

fn surface_float_comparison_operator(
    operator: crate::kernel::ComparisonOperator,
) -> ComparisonOperator {
    use crate::kernel::ComparisonOperator as C;
    match operator {
        C::Equal => ComparisonOperator::Equal,
        C::NotEqual => ComparisonOperator::NotEqual,
        C::LessThan => ComparisonOperator::LessThan,
        C::LessEqual => ComparisonOperator::LessEqual,
        C::GreaterThan => ComparisonOperator::GreaterThan,
        C::GreaterEqual => ComparisonOperator::GreaterEqual,
    }
}

// Keep float-only temporaries out of the recursive shared renderer's frame.
fn raise_float_expression(
    term: &crate::kernel::KernelTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    use crate::kernel::KernelTermNode as Node;
    let recurse = |term| raise_kernel_term(term, parameter_binding, state, bound_variables);
    Some(match term.node() {
        Node::FloatConvert {
            destination,
            operand,
            ..
        } => synthesize_observation_operand(recurse(operand)?, *destination)?,
        Node::FloatNegate { operand } => SyntaxTerm::Negate(Box::new(recurse(operand)?)),
        Node::FloatBinary {
            operator,
            arguments,
        } => {
            let left = Box::new(recurse(&arguments[0])?);
            let right = Box::new(recurse(&arguments[1])?);
            match operator {
                crate::kernel::FloatBinaryOperator::Add => SyntaxTerm::Add(left, right),
                crate::kernel::FloatBinaryOperator::Subtract => SyntaxTerm::Subtract(left, right),
                crate::kernel::FloatBinaryOperator::Multiply => SyntaxTerm::Multiply(left, right),
                crate::kernel::FloatBinaryOperator::Divide => SyntaxTerm::Divide(left, right),
            }
        }
        Node::FloatCall(call) => raise_call(
            &call.name,
            &call.arguments,
            parameter_binding,
            state,
            bound_variables,
        )?,
        Node::FloatCompare {
            operator,
            arguments,
            ..
        } => proposition_bool_value(SyntaxProposition::Comparison {
            left: recurse(&arguments[0])?,
            operator: surface_float_comparison_operator(*operator),
            right: recurse(&arguments[1])?,
        })
        .ok()?,
        Node::FloatClassify {
            classification,
            operand,
            ..
        } => proposition_bool_value(SyntaxProposition::FloatClassification {
            expression: recurse(operand)?,
            classification: surface_float_classification(*classification),
        })
        .ok()?,
        _ => unreachable!("float expression dispatch"),
    })
}

/// The shared term-to-surface boundary. Arithmetic and calls have common
/// children; the legacy leaf dispatch is temporary and never projects away
/// part of a value. Fold bodies retain their typed lexical scope.
pub(super) fn raise_kernel_term(
    term: &crate::kernel::KernelTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    crate::surface::proof::raise_lower_audit::spelling(
        || crate::surface::proof::raise_lower_audit::term_head("term", &term.node()),
        || raise_kernel_term_unaudited(term, parameter_binding, state, bound_variables),
    )
}

fn raise_kernel_term_unaudited(
    term: &crate::kernel::KernelTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    use crate::kernel::{KernelTermNode as Node, KernelType};
    // A program parameter changes the argument carrier, not its spelling.
    // Peel that envelope without another recursive renderer frame.
    let term = match term.node() {
        Node::ProgramParameter { operand } => operand,
        _ => term,
    };
    let category = if term.ty() == &KernelType::Integer {
        "integer"
    } else {
        "function-call"
    };
    let _frame = SurfaceSynthesisFrame::enter(category)?;
    if let Node::BoolIf {
        arguments: [zero_test, if_true, if_false],
    } = term.node()
        && matches!(if_true.node(), Node::BoolLiteral(false))
        && matches!(if_false.node(), Node::BoolLiteral(true))
        && let Some(read) = synthesize_boolean_cell_read(
            crate::kernel::BooleanOperandView::Shared(zero_test),
            parameter_binding,
            state,
            bound_variables,
        )
    {
        return Some(read);
    }
    // The general renderer has large temporaries for unrelated Surface forms.
    // Keep them out of each recursive integer-operation frame, so the existing
    // depth budget can refuse a shared DAG before the thread stack runs out.
    if let Node::IntegerOperation {
        operator,
        arguments,
    } = term.node()
    {
        return raise_integer_operation(
            *operator,
            arguments,
            parameter_binding,
            state,
            bound_variables,
        );
    }
    if matches!(
        term.node(),
        Node::MachineBinary { .. }
            | Node::MachineUnary { .. }
            | Node::MachineCast { .. }
            | Node::MachineIf { .. }
    ) && let Some(named) =
        synthesize_named_integer_local(state, state.locals().names_holding_kernel_integer(term))
    {
        return Some(named);
    }
    if let Node::MachineBinary {
        format,
        operator,
        arguments,
    } = term.node()
    {
        return raise_machine_binary(*format, *operator, arguments, |child| {
            raise_kernel_term(child, parameter_binding, state, bound_variables)
        });
    }
    raise_kernel_term_dispatch(term, parameter_binding, state, bound_variables)
}

// Pointer-value equality can name full pointers even when their addresses
// coincide. Address and offset comparisons retain their own operand types.
fn synthesize_pointer_equality_proposition(
    pair: crate::kernel::PointerEquality<'_>,
    operator: ComparisonOperator,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    use crate::kernel::PointerEquality;

    fn operands<T>(
        [left, right]: &[T; 2],
        raise: impl Fn(&T) -> Option<SyntaxTerm>,
    ) -> Option<[SyntaxTerm; 2]> {
        Some([raise(left)?, raise(right)?])
    }

    let [left, right] = match pair {
        PointerEquality::Address(pair) => operands(pair, |address| {
            synthesize_surface_pointer_expression(
                &address.export().ok()?,
                parameter_binding,
                state,
                bound_variables,
            )
        }),
        PointerEquality::Offset(pair) => {
            // Each scaled offset raises as its index, so the comparison of the
            // indices is the offsets' equality only at one common stride.
            let stride = |offset| match AddressOffset::try_from_ref(offset).ok()?.view() {
                OffsetView::Int32Scaled { byte_width, .. }
                | OffsetView::Int64Scaled { byte_width, .. } => Some(byte_width),
                _ => None,
            };
            if let [Some(left), Some(right)] = pair.each_ref().map(|offset| stride(offset))
                && left != right
            {
                crate::surface::proof::raise_lower_audit::note_reason(|| {
                    format!(
                        "offset equality: its indices have strides {left} and {right}, so \
                         their comparison is not the offsets' equality"
                    )
                });
                return None;
            }
            operands(pair, |offset| {
                synthesize_surface_pointer_offset(
                    AddressOffset::try_from_ref(offset).ok()?,
                    parameter_binding,
                    state,
                    bound_variables,
                )
            })
        }
        PointerEquality::Pointer(pair) => operands(pair, |pointer| {
            synthesize_pointer_equality_operand(
                &pointer.export().ok()?,
                parameter_binding,
                state,
                bound_variables,
            )
        }),
    }?;
    Some(SyntaxProposition::Comparison {
        left,
        operator,
        right,
    })
}

fn raise_pointer_comparison(
    term: &crate::kernel::KernelTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    use crate::kernel::KernelTermNode as Node;
    let pair = match term.node() {
        Node::PointerEqual(pair) => {
            let [left, right] = pair.arguments();
            let shared_address =
                left.node().address == right.node().address && !left.same_source_payload(right);
            let operand = |value: &crate::kernel::SharedPointer| {
                if let Some(name) = pointer_names::shared_name(value) {
                    return Some(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                        name.into(),
                    )));
                }
                if shared_address || value.node().address.integer_address_operand().is_some() {
                    return synthesize_pointer_equality_operand(
                        &value.export().ok()?,
                        parameter_binding,
                        state,
                        bound_variables,
                    );
                }
                synthesize_pointer_equality_address(
                    &value.node().address.export().ok()?,
                    value.node().program_type,
                    parameter_binding,
                    state,
                    bound_variables,
                )
            };
            let left = operand(left)?;
            let right = operand(right)?;
            if shared_address && left == right {
                crate::surface::proof::raise_lower_audit::note_reason(|| {
                    "pointer equality: its operands share an address but have no distinct names"
                        .to_string()
                });
                return None;
            }
            return proposition_bool_value(SyntaxProposition::Comparison {
                left,
                operator: ComparisonOperator::Equal,
                right,
            })
            .ok();
        }
        Node::AddressEqual { arguments, .. } => crate::kernel::PointerEquality::Address(arguments),
        Node::AddressOffsetEqual { arguments } => crate::kernel::PointerEquality::Offset(arguments),
        _ => return None,
    };
    proposition_bool_value(synthesize_pointer_equality_proposition(
        pair,
        ComparisonOperator::Equal,
        parameter_binding,
        state,
        bound_variables,
    )?)
    .ok()
}

// Definedness names the written operation, even when a local holds its
// result. Keep its children shared and preserve the supported overflow profile.
fn synthesize_overflow_proposition(
    format: MachineIntegerType,
    operation: OverflowOperation,
    arguments: [crate::kernel::MachineOperandView<'_>; 2],
    overflowed: bool,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    if !matches!(
        format,
        MachineIntegerType::Int32 | MachineIntegerType::Int64
    ) {
        return None;
    }
    let operation = match operation {
        OverflowOperation::Add => SyntaxTerm::Add,
        OverflowOperation::Subtract => SyntaxTerm::Subtract,
        OverflowOperation::Multiply => SyntaxTerm::Multiply,
        _ => return None,
    };
    let raise = |operand| raise_written_word(operand, parameter_binding, state, bound_variables);
    let [left, right] = arguments;
    let left = Box::new(raise(left)?);
    let right = Box::new(raise(right)?);
    let defined = SyntaxProposition::Defined {
        expression: operation(left, right),
    };
    Some(if overflowed {
        SyntaxProposition::Not(Box::new(defined))
    } else {
        defined
    })
}

// Keep the temporary proposition out of unrelated recursive term frames.
#[inline(never)]
fn synthesize_written_overflow_bool(
    format: MachineIntegerType,
    operation: OverflowOperation,
    operands: [crate::kernel::MachineOperandView<'_>; 2],
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    use crate::kernel::MachineOperandView;
    proposition_bool_value(synthesize_overflow_proposition(
        format,
        operation,
        operands.map(MachineOperandView::written_input_view),
        true,
        parameter_binding,
        state,
        bound_variables,
    )?)
    .ok()
}

#[inline(never)]
fn raise_shared_overflow(
    format: MachineIntegerType,
    operation: OverflowOperation,
    arguments: &[crate::kernel::KernelTerm; 2],
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let proposition = synthesize_overflow_proposition(
        format,
        operation,
        arguments
            .each_ref()
            .map(crate::kernel::MachineOperandView::Shared),
        true,
        parameter_binding,
        state,
        bound_variables,
    )?;
    proposition_bool_value(proposition).ok()
}

// Read spelling keeps the native boundary's selection order and state
// equality, but compares the common address without exporting its index DAG.
fn raise_algebraic_read(
    term: &crate::kernel::KernelTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    use crate::kernel::{AlgebraicTermNode, KernelTermNode, KernelType};
    let (KernelType::Algebraic(ty), KernelTermNode::AlgebraicRead(read)) = (term.ty(), term.node())
    else {
        return None;
    };
    let (point, address) = read.parts();
    if point.read_version_id().is_some() {
        return synthesize_point_algebraic_read(
            ty,
            point,
            &address.export().ok()?,
            parameter_binding,
            state,
            bound_variables,
        );
    }
    let memory = point.seen_memory();
    let same_address = |pointer: &Address| address.syntax_equal(pointer.shared());
    if let Some((parameter, _)) = parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
        .find(|(_, argument)| {
            argument
                .pointer_literal()
                .is_some_and(|value| same_address(value.address()))
        })
    {
        return Some(SyntaxTerm::ProgramExpression(ProgramExpression::Load(
            Box::new(ProgramExpression::Variable(
                crate::surface::surface_parameter_binding(parameter.binding_name()),
            )),
        )));
    }
    let held_at = |state: &ExecutionState| {
        let (name, _, _) = state.locals().held_value_locals().find(|(_, _, slot)| {
            crate::instrumentation::record_deterministic_work(1);
            same_address(slot)
        })?;
        let Some(ProgramValue::Parameter(held)) = state.held_local_value(name) else {
            return None;
        };
        let AlgebraicTermNode::MemoryLoad {
            point: held_memory,
            pointer,
        } = &held.node
        else {
            return None;
        };
        (ty == &held.algebraic_type && memory == held_memory.seen_memory() && same_address(pointer))
            .then(|| SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.clone())))
    };
    held_at(state).or_else(|| {
        SYNTHESIS_RECORDED_POINTS.with(|slot| {
            let slot = slot.borrow();
            let points = slot.as_ref()?;
            let (selector, recorded) = if point.id().is_some() {
                points.point_naming_read(point)
            } else {
                points
                    .point_reading_memory(&memory)
                    .or_else(|| points.point_naming_read(point))
            }?;
            Some(SyntaxTerm::At {
                selector: selector.clone(),
                expression: Box::new(held_at(recorded)?),
            })
        })
    })
}

// Constructor fields retain their existing spelling policy independently of
// call arguments: pointer fields can need a root-view cast, and non-int32
// scalar fields currently require a named variable.
fn raise_constructor_field(
    term: &crate::kernel::KernelTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    use crate::kernel::{KernelTermNode as Node, KernelType};
    let term = match term.node() {
        Node::ProgramParameter { operand } => operand,
        _ => term,
    };
    if matches!(term.node(), Node::MachineLiteral(_))
        || term.ty() == &KernelType::Bool
            && matches!(term.node(), Node::Variable(_) | Node::BoolLiteral(_))
    {
        return raise_kernel_term(term, parameter_binding, state, bound_variables);
    }
    if matches!(term.ty(), KernelType::Algebraic(_)) {
        return raise_kernel_term(term, parameter_binding, state, bound_variables);
    }
    if let Some(ProgramValue::Pointer(pointer)) = term.old_pointer_value() {
        if pointer.is_wide() {
            return slices::raise_slice(pointer, parameter_binding, state, bound_variables);
        }
        // A null pointer field is the literal `0` the field's pointer type
        // reads, as source writes it and as a null call argument raises; an
        // `int32` zero value does not fit the field.
        if pointer.address() == &Address::null() {
            return Some(SyntaxTerm::IntegerLiteral("0".into()));
        }
        return raise_constructor_pointer(pointer, parameter_binding, state, bound_variables);
    }
    if term.ty() == &KernelType::Integer {
        return raise_kernel_term(term, parameter_binding, state, bound_variables)
            .map(integer_typed_expression);
    }
    // A machine integer field of any format raises as its own term: a byte
    // read, a widening cast or a variable alike.
    if let KernelType::Program(ty) = term.ty()
        && MachineIntegerType::from_program_type(*ty).is_some()
    {
        return raise_kernel_term(term, parameter_binding, state, bound_variables);
    }
    let ProgramValue::Bool(OldMachineTerm::RetainedVariable(variable)) =
        term.old_boolean_value()?
    else {
        return None;
    };
    synthesize_surface_bitvector(
        &OldMachineTerm::var(*variable.variable()),
        parameter_binding,
        state,
        bound_variables,
    )
}

/// A pointer at a proof binder's address, such as a match arm's payload,
/// classified by its retained provenance.
enum BinderAddressed {
    /// The binder's own value: its address with the binder as provenance.
    /// It is spelled by the binder, ahead of any C local holding a pointer
    /// into the binder's block, which can share the address while carrying
    /// the provenance of the read that produced it.
    Own(ProgramExpression),
    /// Another value at the binder's address, such as a read the binder's
    /// address was recovered for. The binder's name would lower to the
    /// binder's own pointer, so it is spelled from its retained form or not
    /// at all.
    Foreign,
    /// An algebraic binder's own value with no live name, such as a binder
    /// whose only binding now holds a read at its address. No other name's
    /// address route spells it, since that name can carry another
    /// provenance.
    UnnamedOwn,
}

fn binder_addressed_pointer(
    pointer: &crate::kernel::Pointer,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<BinderAddressed> {
    binder_addressed_pointer_at_address(
        pointer.address(),
        || pointer.provenance() == pointer.address(),
        bound_variables,
    )
}

fn binder_addressed_pointer_at_address(
    address: &Address,
    address_is_provenance: impl FnOnce() -> bool,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<BinderAddressed> {
    let (AddressBase::Symbolic(variable), OffsetView::Constant(0)) =
        (&address.base, address.offset.view())
    else {
        return None;
    };
    let name = folds::binder_name(false, *variable)
        .or_else(|| bound_variables.get(variable).cloned())
        .or_else(|| proof_binder_name(*variable));
    let own = address_is_provenance();
    Some(match name {
        Some(name) if own => BinderAddressed::Own(ProgramExpression::Variable(name.into())),
        Some(_) => BinderAddressed::Foreign,
        None if own && variable.algebraic_binder_index().is_some() => BinderAddressed::UnnamedOwn,
        None => return None,
    })
}

/// A whole pointer: a binder's own value by the binder, another value at a
/// binder's address from its retained form, and any other pointer through
/// the address routes.
/// A predicate's pointer argument, at the view the kernel passed.
fn raise_predicate_pointer_argument(
    pointer: &crate::kernel::Pointer,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let expression =
        synthesize_surface_pointer_expression(pointer, parameter_binding, state, bound_variables)?;
    spelled_at_character_view(expression, pointer.program_type())
}

/// `expression`, an address route's spelling, at the pointer type `view`.
/// The address routes name an allocation by its region, which lowers at the
/// pointer type that region recorded; a character view of it, such as C's
/// `(unsigned char *)(void *)p`, is spelled through `void *`, whose
/// conversion to a character pointer keeps the value (C11 6.3.2.3p7).
fn spelled_at_character_view(expression: SyntaxTerm, view: ProgramType) -> Option<SyntaxTerm> {
    let SyntaxTerm::RegionAllocation(region) = &expression else {
        return Some(expression);
    };
    if !view.is_character_pointer() {
        return Some(expression);
    }
    let recorded = SYNTHESIS_RECORDED_POINTS.with(|points| {
        Some(
            points
                .borrow()
                .as_ref()?
                .region_allocation(region)
                .ok()?
                .program_type(),
        )
    })?;
    if recorded == view {
        return Some(expression);
    }
    synthesize_observation_operand(
        synthesize_observation_operand(expression, ProgramType::VoidPointer)?,
        view,
    )
}

fn raise_whole_pointer(
    pointer: &crate::kernel::Pointer,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    match binder_addressed_pointer(pointer, bound_variables) {
        Some(BinderAddressed::Own(binder)) => Some(SyntaxTerm::ProgramExpression(binder)),
        Some(BinderAddressed::Foreign | BinderAddressed::UnnamedOwn) => {
            synthesize_pointer_equality_operand(pointer, parameter_binding, state, bound_variables)
        }
        None => exact_pointer_holder(pointer, state)
            .map(SyntaxTerm::ProgramExpression)
            .or_else(|| {
                synthesize_surface_pointer_expression(
                    pointer.address(),
                    parameter_binding,
                    state,
                    bound_variables,
                )
            }),
    }
}

/// A C local that holds exactly this pointer names it. Several locals can
/// hold pointers at one address, such as `rb` and a `container_of` result
/// converted to another struct type with other bounds. The address routes
/// name a pointer by its address alone, so they could pick a local whose
/// name lowers to that other pointer. One probe of the held-address index.
fn exact_pointer_holder(
    value: &crate::kernel::Pointer,
    state: &ExecutionState,
) -> Option<ProgramExpression> {
    state
        .locals()
        .pointer_objects_at(value.address())
        .find_map(|(name, held)| {
            crate::instrumentation::record_deterministic_work(1);
            (held == value
                && held.program_type() == value.program_type()
                && has_surface_iterator_binding(name))
            .then(|| ProgramExpression::Variable(surface_local_name(name)))
        })
}

fn raise_constructor_pointer(
    pointer: &crate::kernel::Pointer,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    raise_whole_pointer(pointer, parameter_binding, state, bound_variables)
        .or_else(|| synthesize_loaded_pointer_value(pointer, parameter_binding, state))
        .map(|expression| {
            // Constructors implicitly retag object pointers
            // without widening their views. A checked root view
            // is the byte view a character conversion forms
            // (C11 6.3.2.3p7), retagged to `void *`; adding it to
            // a saved narrow view would change the value.
            if pointer.program_type() == ProgramType::VoidPointer
                && pointer.bounds_are_known()
                && pointer.bounds().is_none()
            {
                let cast = |operand: SyntaxTerm, target_type| SyntaxTerm::CUnary {
                    lowered: ProgramExpression::Cast {
                        expression: Box::new(ProgramExpression::value(ProgramValue::Pointer(
                            pointer.clone(),
                        ))),
                        target_type,
                        integer_mode: crate::kernel::IntegerCastMode::Standard,
                        pointee_struct: None,
                        pointee_struct_size: None,
                        pointee_volatile: false,
                        pointee_constant: false,
                        explicit_qualification: false,
                    },
                    operand: Box::new(operand),
                };
                cast(
                    cast(expression, ProgramType::UInt8Pointer),
                    ProgramType::VoidPointer,
                )
            } else {
                expression
            }
        })
}

// Keep recursive machine arithmetic out of the general Surface renderer’s
// stack frame. The caller applies the same depth budget to each child.
fn raise_machine_binary(
    format: MachineIntegerType,
    operator: MachineBinaryOp,
    [left, right]: &[crate::kernel::KernelTerm; 2],
    raise: impl Fn(&crate::kernel::KernelTerm) -> Option<SyntaxTerm>,
) -> Option<SyntaxTerm> {
    let left = Box::new(raise(left)?);
    let right = raise(right)?;
    let right = Box::new(
        if format == MachineIntegerType::UInt32
            && matches!(
                operator,
                MachineBinaryOp::Divide | MachineBinaryOp::Remainder
            )
        {
            synthesize_uint32_operand(right)?
        } else {
            right
        },
    );
    Some(match operator {
        MachineBinaryOp::Add => SyntaxTerm::Add(left, right),
        MachineBinaryOp::Subtract => SyntaxTerm::Subtract(left, right),
        MachineBinaryOp::Multiply => SyntaxTerm::Multiply(left, right),
        MachineBinaryOp::Divide => SyntaxTerm::Divide(left, right),
        MachineBinaryOp::Remainder => SyntaxTerm::Remainder(left, right),
        MachineBinaryOp::ShiftLeft => SyntaxTerm::ShiftLeft(left, right),
        MachineBinaryOp::ShiftRight => SyntaxTerm::ShiftRight(left, right),
        MachineBinaryOp::BitwiseAnd => SyntaxTerm::BitwiseAnd(left, right),
        MachineBinaryOp::BitwiseOr => SyntaxTerm::BitwiseOr(left, right),
        MachineBinaryOp::BitwiseXor => SyntaxTerm::BitwiseXor(left, right),
    })
}

fn raise_integer_operation(
    operator: crate::kernel::KernelIntegerOperator,
    arguments: &[crate::kernel::KernelTerm],
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    use crate::kernel::KernelIntegerOperator as Op;
    let recurse = |term| raise_kernel_term(term, parameter_binding, state, bound_variables);
    let mut arguments = arguments
        .iter()
        .map(recurse)
        .collect::<Option<Vec<_>>>()?
        .into_iter();
    let left = arguments.next()?;
    Some(match operator {
        Op::Negate => SyntaxTerm::Negate(Box::new(integer_typed_expression(left))),
        Op::Add => SyntaxTerm::Add(Box::new(left), Box::new(arguments.next()?)),
        Op::Subtract => SyntaxTerm::Subtract(Box::new(left), Box::new(arguments.next()?)),
        Op::Multiply => SyntaxTerm::Multiply(Box::new(left), Box::new(arguments.next()?)),
        Op::TruncatingQuotient | Op::TruncatingRemainder => SyntaxTerm::Call {
            name: if operator == Op::TruncatingQuotient {
                "truncating_quotient"
            } else {
                "truncating_remainder"
            }
            .into(),
            arguments: vec![left, arguments.next()?],
        },
    })
}

// A printed comparison operand or conditional arm can reparse arithmetic as
// Integer. Keep the machine context of the bounded operation there.
fn spell_bounded_wide_arithmetic_operand(
    term: &crate::kernel::KernelTerm,
    expression: SyntaxTerm,
) -> Option<SyntaxTerm> {
    use crate::kernel::KernelTermNode as Node;
    if let Node::MachineBinary {
        format: format @ (MachineIntegerType::Int64 | MachineIntegerType::UInt64),
        operator,
        arguments,
    } = term.node()
        && match operator {
            MachineBinaryOp::Add | MachineBinaryOp::Subtract | MachineBinaryOp::Multiply => {
                matches!(
                    arguments.each_ref().map(|child| child.node()),
                    [
                        Node::Variable(_),
                        Node::Variable(_) | Node::MachineLiteral(_)
                    ] | [Node::MachineLiteral(_), Node::Variable(_)]
                ) && (*format == MachineIntegerType::UInt64
                    || arguments
                        .iter()
                        .all(|child| matches!(child.node(), Node::Variable(_))))
            }
            MachineBinaryOp::Divide | MachineBinaryOp::Remainder => {
                *format == MachineIntegerType::UInt64
                    && matches!(arguments[0].node(), Node::Variable(_))
                    && (matches!(arguments[1].node(), Node::Variable(_))
                        || crate::kernel::MachineOperandView::Shared(&arguments[1])
                            .uint64_constant()
                            .is_some_and(|divisor| divisor != 0))
            }
            _ => false,
        }
        && matches!(
            expression,
            SyntaxTerm::Add(..)
                | SyntaxTerm::Subtract(..)
                | SyntaxTerm::Multiply(..)
                | SyntaxTerm::Divide(..)
                | SyntaxTerm::Remainder(..)
        )
    {
        synthesize_observation_operand(expression, format.program_type())
    } else {
        Some(expression)
    }
}

fn raise_machine_word_call(
    call: crate::kernel::MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    use crate::kernel::MachineOperandView;
    let (name, words) = call.word_call()?;
    if crate::kernel::layout_term_spelling(name, words.len()).is_some() {
        // A layout query lowers to this exact nullary UInt64 program value.
        let format = MachineIntegerType::UInt64;
        let root = match call {
            MachineOperandView::Shared(root) => root.with_machine_observation_type(format),
            MachineOperandView::Old(word) => {
                crate::kernel::KernelTermImport::default().machine(format, word)
            }
        };
        return Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
            crate::kernel::ExecutionValue::Shared(root),
        )));
    }
    raise_machine_word_arguments(name, words, parameter_binding, state, bound_variables)
}

fn raise_machine_word_arguments(
    name: &str,
    words: crate::kernel::MachineCallWords<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    use crate::kernel::MachineOperandView;
    let arguments = (0..words.len())
        .map(|index| {
            if let Some((nested, children)) = words.retained_untyped_call(index)
                && crate::kernel::layout_term_spelling(nested, children.len()).is_none()
            {
                let _frame = SurfaceSynthesisFrame::enter("function-call")?;
                return raise_machine_word_arguments(
                    nested,
                    children,
                    parameter_binding,
                    state,
                    bound_variables,
                );
            }
            if let Some(mixed) = words.retained_untyped_mixed_call(index) {
                return synthesize_surface_call_with_inputs(
                    mixed.name(),
                    0..mixed.arity(),
                    |import, index| mixed.argument(index, import),
                    parameter_binding,
                    state,
                    bound_variables,
                );
            }
            match words.get(index)? {
                MachineOperandView::Shared(root) => {
                    raise_kernel_term(root, parameter_binding, state, bound_variables)
                }
                MachineOperandView::Old(word) => {
                    synthesize_surface_bitvector(word, parameter_binding, state, bound_variables)
                }
            }
        })
        .collect::<Option<_>>()?;
    Some(SyntaxTerm::Call {
        name: name.into(),
        arguments,
    })
}

fn raise_kernel_term_dispatch(
    term: &crate::kernel::KernelTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    use crate::kernel::{KernelTermNode as Node, KernelType};
    let recurse = |term| raise_kernel_term(term, parameter_binding, state, bound_variables);
    Some(match term.node() {
        Node::ApplicationCount(count) => slices::raise_application_count(
            &count.application,
            parameter_binding,
            state,
            bound_variables,
        )?,
        Node::Fold(fold) => folds::raise_fold(fold, parameter_binding, state, bound_variables)?,
        Node::Match(matched) => {
            matches::raise_match(matched, parameter_binding, state, bound_variables)?
        }
        Node::Constructor(constructor) => SyntaxTerm::AlgebraicConstructor {
            algebraic_type: surface_algebraic_type(&constructor.algebraic_type)?,
            variant: constructor.variant.clone(),
            arguments: constructor
                .fields
                .iter()
                .map(|field| {
                    raise_constructor_field(field, parameter_binding, state, bound_variables)
                })
                .collect::<Option<Vec<_>>>()?,
        },
        Node::AlgebraicRead(_) => {
            raise_algebraic_read(term, parameter_binding, state, bound_variables)?
        }
        Node::Variable(_) if matches!(term.ty(), KernelType::Algebraic(_)) => {
            // Variable naming uses a bounded typed descriptor, not a tree export.
            synthesize_surface_algebraic(
                term.algebraic_native_term()?,
                parameter_binding,
                state,
                bound_variables,
            )?
        }
        Node::IntegerLiteral(value) if value.sign() == num_bigint::Sign::Minus => {
            SyntaxTerm::Negate(Box::new(SyntaxTerm::IntegerLiteral((-value).to_string())))
        }
        Node::IntegerLiteral(value) => SyntaxTerm::IntegerLiteral(value.to_string()),
        Node::Variable(variable) if term.ty() == &KernelType::Integer => {
            match folds::binder_name(true, *variable)
                .or_else(|| bound_variables.get(variable).cloned())
                .or_else(|| proof_binder_name(*variable))
                // A name the loop phase gives a variable it binds, such as
                // the head's pass count `iterations`.
                .or_else(|| {
                    SYNTHESIS_BINDER_NAMES.with(|slot| {
                        slot.borrow()
                            .as_ref()
                            .and_then(|names| names.get(variable).cloned())
                    })
                }) {
                Some(name) => name.reference(),
                // A loop's pass count past the loop.
                None => SyntaxTerm::Binding(crate::surface::loop_iterations_spelling(
                    SYNTHESIS_RECORDED_POINTS
                        .with(|slot| slot.borrow().as_ref()?.loop_naming_iterations(*variable))?,
                )),
            }
        }
        Node::AlgebraicIf { arguments } => raise_algebraic_if(arguments, recurse)?,
        Node::IntegerIf { arguments } => SyntaxTerm::If {
            condition: Box::new(raise_value_if_guard(&arguments[0], recurse(&arguments[0])?)),
            then_branch: Box::new(integer_typed_expression(recurse(&arguments[1])?)),
            else_branch: Box::new(integer_typed_expression(recurse(&arguments[2])?)),
        },
        Node::IntegerOperation { .. } => unreachable!("integer operation dispatch"),
        Node::AlgebraicCall(call) => raise_call(
            &call.name,
            &call.arguments,
            parameter_binding,
            state,
            bound_variables,
        )?,
        Node::MachineWordCall { .. } => raise_machine_word_call(
            crate::kernel::MachineOperandView::Shared(term),
            parameter_binding,
            state,
            bound_variables,
        )?,
        Node::Call { name, arguments } => {
            let call = raise_call(name, arguments, parameter_binding, state, bound_variables)?;
            // The root may read a call's word at the other signedness. Its
            // declaration alone cannot recover that selected interpretation.
            // Native 128-bit calls refuse even identity casts, so their
            // unchanged declaration remains the supported spelling.
            if let KernelType::Program(ty) = term.ty()
                && MachineIntegerType::from_program_type(*ty)
                    .is_some_and(|format| format.format().bits() <= 64)
            {
                synthesize_observation_operand(call, *ty)?
            } else {
                call
            }
        }
        Node::BoolLiteral(value) => bool_literal(*value),
        Node::BoolIf { arguments } | Node::MachineIf { arguments } => {
            let arm = |index: usize| {
                let term = &arguments[index];
                // Lowering joins the two arms at one format. A literal arm
                // filed at a format its sibling arm's spelling does not lower
                // at is spelled at that format, so the arms join again. A
                // machine operation's spelling lowers at its own format,
                // whatever format the conditional files it at.
                let sibling = &arguments[3 - index];
                let sibling_format = match sibling.node() {
                    Node::MachineBinary { format, .. } => Some(*format),
                    _ => match sibling.ty() {
                        KernelType::Program(sibling_type) => {
                            MachineIntegerType::from_program_type(*sibling_type)
                        }
                        _ => None,
                    },
                };
                if let Node::MachineLiteral(literal) = term.node()
                    && let Some(format) = sibling_format
                    && term.ty() != &KernelType::Program(format.program_type())
                {
                    return Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                        literal.value_at(format)?,
                    )));
                }
                let expression = spell_bounded_wide_arithmetic_operand(term, recurse(term)?)?;
                // The signed 64-bit reading of an unsigned variable retains
                // the word, so its name needs the arm's type on the surface.
                if term.ty() == &KernelType::Program(ProgramType::Int64)
                    && let Node::Variable(variable) = term.node()
                    && !bound_variables.contains_key(variable)
                    && folds::binder_name(false, *variable).is_none()
                    && variable_spells_uint64(*variable, parameter_binding, state)
                {
                    synthesize_observation_operand(expression, ProgramType::Int64)
                } else {
                    Some(expression)
                }
            };
            let condition = if matches!(term.node(), Node::MachineIf { .. })
                && let Some(condition) = raise_machine_comparison_guard(
                    &arguments[0],
                    parameter_binding,
                    state,
                    bound_variables,
                ) {
                condition
            } else if matches!(arguments[0].node(), Node::BoolLiteral(_)) {
                // A literal guard stays a retained comparison, `true == true`:
                // bare `true` would lower to its selected arm alone.
                bool_truth(recurse(&arguments[0])?)
            } else {
                raise_value_if_guard(&arguments[0], recurse(&arguments[0])?)
            };
            SyntaxTerm::If {
                condition: Box::new(condition),
                then_branch: Box::new(arm(1)?),
                else_branch: Box::new(arm(2)?),
            }
        }
        Node::BoolEqual { arguments } => proposition_bool_value(SyntaxProposition::Comparison {
            left: recurse(&arguments[0])?,
            operator: ComparisonOperator::Equal,
            right: recurse(&arguments[1])?,
        })
        .ok()?,
        Node::IntegerCompare {
            operator,
            arguments,
        } => {
            use crate::kernel::IntegerComparisonOperator as C;
            proposition_bool_value(SyntaxProposition::Comparison {
                left: integer_typed_expression(recurse(&arguments[0])?),
                operator: match operator {
                    C::Equal => ComparisonOperator::Equal,
                    C::NotEqual => ComparisonOperator::NotEqual,
                    C::LessThan => ComparisonOperator::LessThan,
                    C::LessEqual => ComparisonOperator::LessEqual,
                    C::GreaterThan => ComparisonOperator::GreaterThan,
                    C::GreaterEqual => ComparisonOperator::GreaterEqual,
                },
                right: recurse(&arguments[1])?,
            })
            .ok()?
        }
        Node::BoolCompare {
            format,
            relation,
            arguments,
        } => {
            // Wide equality reads unsigned literals as the same words. Keep
            // their payloads even beside a variable: signed casts change literals.
            use crate::kernel::MachineOperandView as V;
            let wide_equality = *relation == CompareRelation::Equal && format.format().bits() == 64;
            let unsigned_literal = wide_equality
                && arguments.iter().any(|term| {
                    V::Shared(term)
                        .literal()
                        .is_some_and(|value| value.uint64_as_const().is_some())
                });
            let unsigned_cast = |operand: V<'_>| {
                operand.cast().is_some_and(|(spelling, _, _, child)| {
                    matches!(
                        spelling,
                        MachineCastSpelling::UInt64FromInt32 | MachineCastSpelling::UInt64From32
                    ) && (child.variable().is_some() || child.literal().is_some())
                        || (spelling == MachineCastSpelling::UInt64FromInt64
                            && child.variable().is_some())
                })
            };
            let operands = arguments.each_ref().map(V::Shared);
            // Equality compares bits. Casting to the Int64 filing type
            // would change or erase the unsigned cast.
            let unsigned_word = wide_equality
                && operands.iter().copied().any(unsigned_cast)
                && operands
                    .iter()
                    .copied()
                    .all(|operand| unsigned_cast(operand) || operand.variable().is_some());
            let operand = |term| {
                let expression = spell_bounded_wide_arithmetic_operand(term, recurse(term)?)?;
                if unsigned_literal || (unsigned_word && unsigned_cast(V::Shared(term))) {
                    Some(expression)
                } else {
                    let ty = if unsigned_word {
                        ProgramType::UInt64
                    } else {
                        format.program_type()
                    };
                    synthesize_observation_operand(expression, ty)
                }
            };
            // As in the condition raiser: an equality between `unsigned long`
            // reads and operands that read alike at either signedness is
            // spelled unsigned, decided before spelling
            // ([`wide_equality_is_unsigned`]).
            let unsigned_equality = wide_equality
                && arguments
                    .iter()
                    .all(|term| term.machine_read_leaf().is_some() || unsigned_literal_term(term))
                && wide_equality_is_unsigned(arguments.each_ref().map(|term| {
                    match term.machine_read_leaf() {
                        Some(read) => wide_operand_sign(read, parameter_binding, state),
                        None => WideOperandSign::Either,
                    }
                }));
            if unsigned_equality {
                let [left, right] =
                    arguments
                        .each_ref()
                        .map(|term| match term.machine_read_leaf() {
                            Some(read) => synthesize_unsigned_wide_operand(
                                read,
                                parameter_binding,
                                state,
                                bound_variables,
                            ),
                            None => {
                                raise_kernel_term(term, parameter_binding, state, bound_variables)
                            }
                        });
                return proposition_bool_value(SyntaxProposition::Comparison {
                    left: left?,
                    operator: ComparisonOperator::Equal,
                    right: right?,
                })
                .ok();
            }
            proposition_bool_value(SyntaxProposition::Comparison {
                left: operand(&arguments[0])?,
                operator: match relation {
                    CompareRelation::Equal => ComparisonOperator::Equal,
                    CompareRelation::LessThan => ComparisonOperator::LessThan,
                    CompareRelation::LessEqual => ComparisonOperator::LessEqual,
                    CompareRelation::GreaterThan => ComparisonOperator::GreaterThan,
                    CompareRelation::GreaterEqual => ComparisonOperator::GreaterEqual,
                },
                right: operand(&arguments[1])?,
            })
            .ok()?
        }
        // Offset spelling still uses its existing address context at the
        // explicit Surface boundary; no new standalone offset syntax.
        Node::AlgebraicEqual { arguments } => {
            proposition_bool_value(SyntaxProposition::Comparison {
                left: recurse(&arguments[0])?,
                operator: ComparisonOperator::Equal,
                right: recurse(&arguments[1])?,
            })
            .ok()?
        }
        Node::BoolOverflow {
            format,
            operation,
            arguments,
        } => raise_shared_overflow(
            *format,
            *operation,
            arguments,
            parameter_binding,
            state,
            bound_variables,
        )?,
        Node::PointerEqual(_) | Node::AddressEqual { .. } | Node::AddressOffsetEqual { .. } => {
            raise_pointer_comparison(term, parameter_binding, state, bound_variables)?
        }
        Node::Variable(_) if term.ty() == &KernelType::Bool => synthesize_surface_bool(
            crate::kernel::BooleanOperandView::Shared(term),
            parameter_binding,
            state,
            bound_variables,
        )?,
        Node::BoolCast {
            destination,
            operand,
        } => synthesize_observation_operand(recurse(operand)?, destination.program_type())?,
        Node::IntegerToMachine {
            destination,
            operand,
        } => SyntaxTerm::Call {
            name: integer_conversion_name(*destination).into(),
            arguments: vec![recurse(operand)?],
        },
        Node::MachineObservation { format, operand } => {
            let expression = recurse(operand)?;
            SyntaxTerm::Call {
                name: "to_integer".into(),
                arguments: vec![match format {
                    // Narrow loads and conversions already spell their
                    // extended carrier. Adding a narrowing or promotion
                    // cast changes scoped observation nodes.
                    crate::kernel::MachineIntegerType::Int8
                    | crate::kernel::MachineIntegerType::UInt8
                    | crate::kernel::MachineIntegerType::Int16
                    | crate::kernel::MachineIntegerType::UInt16 => expression,
                    _ => synthesize_observation_operand(expression, format.program_type())?,
                }],
            }
        }
        Node::ProgramParameter { .. } => unreachable!("parameter envelope was peeled"),
        Node::PointerCall { call, .. } => recurse(call)?,
        // An array argument is its pointer, spelled as any pointer argument
        // is (a proof name, or `0` for null), read at the view's state.
        // A null array is formed at no state; it is the literal `0`.
        Node::ArrayReference { pointer, .. }
            if matches!(
                pointer.old_pointer_value(),
                Some(ProgramValue::Pointer(value)) if value.address() == &Address::null()
            ) =>
        {
            SyntaxTerm::IntegerLiteral("0".into())
        }
        Node::ArrayReference { point, pointer, .. } => {
            let raise = |selected: &ExecutionState| {
                raise_call_argument(pointer, parameter_binding, selected, bound_variables)
            };
            match point {
                Some(point) => synthesize_at_read_origin(point, state, raise)?,
                // An array read at no state is an argument of a function
                // that reads no memory, which lowers its plain pointer
                // argument to no state.
                None => raise(state)?,
            }
        }

        Node::PointerRead { value, .. }
        | Node::PointerArithmetic { value, .. }
        | Node::Pointer(value) => {
            if let Some(name) = pointer_names::shared_name(value) {
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable((name).into()))
            } else {
                synthesize_surface_value(term.old_pointer_value()?, parameter_binding, state)?
            }
        }
        node if node.written_word_slots().is_some()
            && matches!(term.ty(), KernelType::Program(ty)
                if *ty != ProgramType::Bool && MachineIntegerType::from_program_type(*ty)
                    .is_some_and(|format| format.format().bits() >= 32)) =>
        {
            raise_machine_word_call(
                crate::kernel::MachineOperandView::Shared(term),
                parameter_binding,
                state,
                bound_variables,
            )?
        }
        Node::WrittenMachine(_) | Node::MemoryLoad { .. }
            if let KernelType::Program(value_type @ (ProgramType::Int64 | ProgramType::UInt64)) =
                term.ty()
                && let Some((point, cell, crate::kernel::LoadKind::Bits64)) =
                    MachineOperandView::Shared(term).written_read_point() =>
        {
            synthesize_typed_word_read(
                point,
                &cell,
                *value_type,
                parameter_binding,
                state,
                bound_variables,
            )?
        }
        Node::WrittenMachine(input) => {
            if input.format().format().bits() < 32 {
                let (destination, guard) = term.node().written_word_boolean_cast()?;
                synthesize_observation_operand(recurse(guard.root()?)?, destination.program_type())?
            } else {
                synthesize_surface_bitvector(
                    input.value(),
                    parameter_binding,
                    state,
                    bound_variables,
                )?
            }
        }
        Node::MachineObservationInput {
            format,
            observation,
            ..
        } => {
            // A captured library call raises as that call at any width: its
            // result type is the observation's format.
            if let Some(application) = observation.captured_machine_application() {
                synthesize_surface_call_with_inputs(
                    application.name(),
                    0..application.arity(),
                    |import, index| {
                        application
                            .retained_compound_machine_argument(index)
                            .cloned()
                            .unwrap_or_else(|| import.argument(application.argument(index)))
                    },
                    parameter_binding,
                    state,
                    bound_variables,
                )?
            } else if format.format().bits() < 32 {
                return None;
            } else if observation.written_call_parts().is_some() {
                raise_machine_word_call(
                    MachineOperandView::Shared(term),
                    parameter_binding,
                    state,
                    bound_variables,
                )?
            } else {
                synthesize_surface_bitvector(
                    observation.value(),
                    parameter_binding,
                    state,
                    bound_variables,
                )?
            }
        }
        Node::ImportedScalar(input) => match term.ty() {
            KernelType::Program(ProgramType::Bool) => {
                synthesize_bool_word(input.value(), parameter_binding, state, bound_variables)?
            }
            KernelType::Program(ty)
                if MachineIntegerType::from_program_type(*ty)
                    .is_some_and(|format| format.format().bits() >= 32) =>
            {
                synthesize_surface_bitvector(
                    input.value(),
                    parameter_binding,
                    state,
                    bound_variables,
                )?
            }
            _ => return None,
        },
        Node::ObservedPointer(value) => recurse(value.source())?,
        Node::CallArgument(argument) => synthesize_legacy_call_argument(
            argument.value(),
            parameter_binding,
            state,
            bound_variables,
        )?,
        Node::NativeDescriptor(_) | Node::ObservedArgument(_) => synthesize_legacy_call_argument(
            term.written_argument()?,
            parameter_binding,
            state,
            bound_variables,
        )?,
        Node::FloatCompare { .. }
        | Node::FloatClassify { .. }
        | Node::FloatConvert { .. }
        | Node::FloatNegate { .. }
        | Node::FloatBinary { .. }
        | Node::FloatCall(_) => {
            raise_float_expression(term, parameter_binding, state, bound_variables)?
        }
        Node::FloatRead(read) => {
            let KernelType::Program(value_type) = term.ty() else {
                unreachable!("float read type");
            };
            raise_float_read(read, *value_type, parameter_binding, state, bound_variables)?
        }
        Node::FloatLiteral { .. } | Node::MachineLiteral(_) => SyntaxTerm::ProgramExpression(
            ProgramExpression::value(crate::kernel::ExecutionValue::Shared(term.clone())),
        ),
        Node::MachineBinary { .. } => unreachable!("machine binary operation dispatch"),
        Node::MachineUnary { operand, .. } => SyntaxTerm::BitwiseNot(Box::new(recurse(operand)?)),
        Node::IntegerAddress { .. } | Node::ThreadHandle(_) => {
            let live = matches!(term.node(), Node::ThreadHandle(_))
                .then(|| {
                    synthesize_named_integer_local(
                        state,
                        state.locals().names_holding_kernel_integer(term),
                    )
                })
                .flatten();
            let expression = live.or_else(|| {
                let retained = term.retained_machine_leaf();
                synthesize_surface_bitvector(
                    retained
                        .as_ref()
                        .or_else(|| term.machine_conversion_leaf())?,
                    parameter_binding,
                    state,
                    bound_variables,
                )
            })?;
            if term.ty() == &crate::kernel::KernelType::Program(ProgramType::Int64) {
                synthesize_observation_operand(expression, ProgramType::Int64)?
            } else {
                expression
            }
        }
        Node::MemoryLoad { kind, .. }
            if let Some(value_type) = kind.scalar_read_type()
                && let Some((point, address, _)) = term.written_read_descriptor()
                && point.read_version_id().is_some() =>
        {
            synthesize_point_read(
                point,
                &address,
                value_type,
                parameter_binding,
                state,
                bound_variables,
            )?
        }
        Node::MemoryLoad { .. } => synthesize_surface_bitvector(
            term.machine_read_leaf()?,
            parameter_binding,
            state,
            bound_variables,
        )?,
        Node::Variable(variable)
            if let KernelType::Program(ty @ (ProgramType::Float32 | ProgramType::Float64)) =
                term.ty() =>
        {
            if let Some(name) = folds::binder_name(false, *variable)
                .or_else(|| bound_variables.get(variable).cloned())
                .or_else(|| proof_binder_name(*variable))
            {
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.into()))
            } else {
                let (parameter, argument) =
                    parameter_binding.naming?.float_source(*ty, *variable)?;
                let name = crate::surface::surface_parameter_binding(parameter.binding_name());
                let expression = program_operand(ProgramExpression::Variable(name.clone()));
                if parameter_names_its_argument(&name, argument, state) {
                    expression
                } else {
                    SyntaxTerm::Old(Box::new(expression))
                }
            }
        }
        Node::Variable(variable) => {
            if let Some(name) = folds::binder_name(false, *variable)
                .or_else(|| bound_variables.get(variable).cloned())
            {
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.into()))
            } else if let Some(named) = synthesize_named_integer_local(
                state,
                state.locals().names_holding_kernel_integer(term),
            ) {
                named
            } else {
                // The remaining parameter, recorded read and resource naming
                // interfaces still compare against native program values.
                synthesize_surface_bitvector(
                    &OldMachineTerm::var(*variable),
                    parameter_binding,
                    state,
                    bound_variables,
                )?
            }
        }
        Node::MachineCast {
            encoding,
            source,
            destination,
            operand,
        } => {
            let mut expression = recurse(operand)?;
            if *encoding == MachineCastSpelling::Generic
                && crate::kernel::is_narrow_widening32(*source, *destination)
            {
                if *destination == MachineIntegerType::UInt32 {
                    synthesize_uint32_operand(expression)?
                } else {
                    synthesize_int32_operand(expression)?
                }
            } else {
                if matches!(
                    encoding,
                    MachineCastSpelling::Int64From32
                        | MachineCastSpelling::Int64FromUInt32
                        | MachineCastSpelling::UInt64From32
                        | MachineCastSpelling::UInt64FromInt32
                ) {
                    expression = if matches!(
                        encoding,
                        MachineCastSpelling::Int64FromUInt32 | MachineCastSpelling::UInt64From32
                    ) {
                        synthesize_uint32_operand(expression)?
                    } else {
                        synthesize_int32_operand(expression)?
                    };
                }
                SyntaxTerm::CUnary {
                    operand: Box::new(expression),
                    lowered: ProgramExpression::Cast {
                        expression: Box::new(ProgramExpression::value(int32(0))),
                        target_type: destination.program_type(),
                        integer_mode: if *encoding == MachineCastSpelling::UInt32From64 {
                            crate::kernel::IntegerCastMode::Standard
                        } else {
                            crate::kernel::IntegerCastMode::CConversion
                        },
                        pointee_struct: None,
                        pointee_struct_size: None,
                        pointee_volatile: false,
                        pointee_constant: false,
                        explicit_qualification: false,
                    },
                }
            }
        }
    })
}

fn integer_conversion_name(format: crate::kernel::MachineIntegerType) -> &'static str {
    use crate::kernel::MachineIntegerType::*;
    match format {
        Int8 => "to_int8",
        UInt8 => "to_uint8",
        Int16 => "to_int16",
        UInt16 => "to_uint16",
        Int32 => "to_int32",
        UInt32 => "to_uint32",
        Int64 => "to_int64",
        UInt64 => "to_uint64",
        Int128 => "to_int128",
        UInt128 => "to_uint128",
    }
}

/// The type the source declares for the scalar cell at `pointer`: a named
/// storage scalar, a field of an owned local aggregate, or a field of a
/// struct a parameter or local points to. Read from the declarations the
/// place routes of [`synthesize_cell_place`] use, in their order, without
/// spelling anything. None when no declaration covers the cell.
fn declared_cell_type(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<ProgramType> {
    if let Some(ty) = SYNTHESIS_STRUCT_OWNERS.with(|slot| {
        slot.borrow()
            .as_ref()?
            .storage_scalars
            .get(pointer)
            .map(|(_, ty)| *ty)
    }) {
        return Some(ty);
    }
    if let Some(ty) = SYNTHESIS_STRUCT_OWNERS.with(|slot| {
        slot.borrow()
            .as_ref()?
            .storage_fields
            .get(pointer)
            .map(|field| field.ty)
    }) {
        return Some(ty);
    }
    // A scalar local's read retains its declaration on the address.
    if let AddressBase::AutomaticLocal { binding, .. } = &pointer.base
        && pointer.offset == crate::kernel::AddressOffset::constant(0)
        && binding.array_shape().is_none()
        && binding.struct_name().is_none()
        && let Some(ty) = binding.program_type()
    {
        return Some(ty);
    }
    let owned_name: Option<crate::kernel::BindingName> = match &pointer.base {
        AddressBase::AutomaticLocal { binding, .. } => Some(binding.clone().into()),
        AddressBase::Concrete(block) => block
            .strip_prefix("local:")
            .and_then(|block| block.rsplit(':').next())
            .map(Into::into),
        _ => None,
    };
    if let Some(name) = owned_name
        && let (Some(slot), Some(layout)) = (
            state.locals().aggregate_object_pointer(&name),
            state.locals().aggregate_layout(&name),
        )
        && let Some(field) = layout
            .fields()
            .iter()
            .find(|field| slot.offset_by_layout(field.offset()) == *pointer)
    {
        return Some(field.program_type());
    }
    for (parameter, argument) in parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
    {
        let (Some(layout), Some(base)) = (
            parameter
                .pointee_struct_layout()
                .or_else(|| parameter.struct_layout()),
            argument.pointer_literal(),
        ) else {
            continue;
        };
        let Some(offset_bytes) = pointer
            .element_index_from_base(base)
            .and_then(|offset| offset.as_const())
            .and_then(|offset| offset.checked_mul(4))
        else {
            continue;
        };
        if let Some((_, field)) = layout
            .fields()
            .iter()
            .find(|(_, field)| field.offset_bytes() == offset_bytes)
        {
            return Some(field.interface_type().to_kernel_type());
        }
    }
    struct_owners(parameter_binding, state)
        .into_iter()
        .find_map(|owner| {
            owner.layout.fields().iter().find_map(|(_, field)| {
                let field_pointer = owner.pointer.offset_by_bytes(field.offset_bytes());
                (field_pointer.base == pointer.base
                    && crate::kernel::offsets_have_same_canonical_form(
                        &field_pointer.offset,
                        &pointer.offset,
                    ))
                .then(|| field.interface_type().to_kernel_type())
            })
        })
}

/// How an operand of a 64-bit equality bears on the equality's signedness,
/// decided from what the kernel term retains before anything is spelled.
#[derive(Clone, Copy, PartialEq, Eq)]
enum WideOperandSign {
    /// A read of a cell the source declares `unsigned long`.
    Unsigned,
    /// The same word at either signedness: an address, a constant, a call
    /// (lowering reads its word at the equality's own format), or a read
    /// no scalar declaration covers.
    Either,
    /// Anything else, spelled as today at the kernel's signed format.
    Signed,
}

fn wide_operand_sign(
    term: &OldMachineTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> WideOperandSign {
    match term {
        OldMachineTerm::MemoryLoad(memory, pointer, kind)
            if memory.read_version_id().is_some()
                && kind.scalar_read_type() == Some(ProgramType::Int64) =>
        {
            match declared_cell_type(pointer, parameter_binding, state) {
                Some(ProgramType::UInt64) => WideOperandSign::Unsigned,
                None => WideOperandSign::Either,
                Some(_) => WideOperandSign::Signed,
            }
        }
        OldMachineTerm::IntegerAddress(..) => WideOperandSign::Either,
        // An operation the source wrote at `uint64` (`word | 1u64`,
        // `address(p) + tag`): its spelling is that unsigned operation.
        OldMachineTerm::RetainedBinary {
            format: MachineIntegerType::UInt64,
            ..
        } => WideOperandSign::Unsigned,
        term if term.int64_as_const().is_some() => WideOperandSign::Either,
        term if call_result_type(term, state) == Some(ProgramType::UInt64) => {
            WideOperandSign::Unsigned
        }
        term if matches!(
            crate::kernel::KernelTermImport::default()
                .machine(MachineIntegerType::Int64, term)
                .node(),
            crate::kernel::KernelTermNode::Call { .. }
        ) =>
        {
            WideOperandSign::Either
        }
        _ => WideOperandSign::Signed,
    }
}

/// The type a call declared for the result `term` names: one of the
/// running statement's call steps, or a call result the path recorded. The
/// returned value retains its callee's declared type, so `result` of an
/// `unsigned long` function is unsigned wherever it is compared. Only a
/// call's own result variable names it: an expression a callee's contract
/// fixed its result to is spelled from the expression, not the call.
fn call_result_type(term: &OldMachineTerm, state: &ExecutionState) -> Option<ProgramType> {
    if !matches!(term, OldMachineTerm::RetainedVariable(_)) {
        return None;
    }
    if let Some((_, value)) = state.step_results.as_ref().and_then(|results| {
        results.iter().find(|(_, value)| {
            crate::instrumentation::record_deterministic_work(1);
            value.matches_written_integer(term)
        })
    }) {
        return Some(value.program_type());
    }
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        slot.borrow()
            .as_ref()?
            .call_result_type_naming_integer(crate::kernel::MachineOperandView::Old(term))
    })
}

/// A variable that `wide_operand_sign` cannot classify, spelled by the
/// ordinary routes, with the sign of the declared type that spelling names:
/// a resource field's declared type, or the local or parameter a name
/// resolves to, as lowering resolves it. A logical binder or an unnamed
/// variable is left to `wide_operand_sign`.
fn named_wide_variable(
    term: &OldMachineTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<(SyntaxTerm, WideOperandSign)> {
    let variable = term.written_variable()?;
    if folds::binder_name(false, *variable).is_some()
        || bound_variables.contains_key(variable)
        || wide_operand_sign(term, parameter_binding, state) != WideOperandSign::Signed
    {
        return None;
    }
    let spelled = synthesize_surface_bitvector(term, parameter_binding, state, bound_variables)?;
    let sign = match spelled_declared_type(&spelled, parameter_binding, state)? {
        ProgramType::UInt64 => WideOperandSign::Unsigned,
        _ => WideOperandSign::Signed,
    };
    Some((spelled, sign))
}

/// The declared type of the value a raised scalar spelling names.
fn spelled_declared_type(
    spelled: &SyntaxTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<ProgramType> {
    let named = |name: crate::kernel::BindingName| {
        let locals = state.locals();
        locals
            .scalar_object_type(name.clone())
            // A local kept in memory holds its one value in an object.
            .or_else(|| locals.held_value_local(name.clone()).map(|(ty, _)| ty))
            .or_else(|| {
                let name = name.source_spelling()?;
                let parameter = match parameter_binding.index {
                    Some(index) => parameter_binding.parameters.get(index.position(name)?),
                    None => parameter_binding
                        .parameters
                        .iter()
                        .find(|parameter| parameter.name() == name),
                }?;
                Some(parameter.interface_type().to_kernel_type())
            })
    };
    match spelled {
        SyntaxTerm::ResourceField(access) => match &access.click_type {
            Some(ClickType::Program(interface_type)) => Some(interface_type.to_kernel_type()),
            _ => None,
        },
        SyntaxTerm::Old(expression) | SyntaxTerm::At { expression, .. } => {
            spelled_declared_type(expression, parameter_binding, state)
        }
        SyntaxTerm::ProgramBinding(name) => named(name.as_str().into()),
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) => named(name.clone()),
        _ => None,
    }
}

/// Whether a 64-bit equality is the unsigned comparison the source wrote:
/// some operand reads an `unsigned long` cell and every other operand reads
/// the same at either signedness. Decided once for both operands, so they
/// are spelled at one signedness and C converts neither.
fn wide_equality_is_unsigned(signs: [WideOperandSign; 2]) -> bool {
    signs.contains(&WideOperandSign::Unsigned) && !signs.contains(&WideOperandSign::Signed)
}

/// An operand of an unsigned 64-bit equality, spelled unsigned: a read as
/// its `uint64` place (or `load<uint64>` where no place names it), an
/// address as `p as uint64`, a constant as its `uint64` literal, a call as
/// declared.
fn synthesize_unsigned_wide_operand(
    term: &OldMachineTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    match term {
        // The read is raised by the ordinary routes, in their order: a local
        // or recorded name that holds its value names it as before. Only
        // where the read itself is spelled is it decoded at `uint64`.
        OldMachineTerm::MemoryLoad(_, pointer, _) => {
            let _unsigned = UnsignedWideReadScope::enter(pointer);
            synthesize_surface_bitvector(term, parameter_binding, state, bound_variables)
        }
        OldMachineTerm::IntegerAddress(..) => {
            synthesize_surface_bitvector(term, parameter_binding, state, bound_variables)
        }
        // The operation at its written `uint64` format, as the source wrote it.
        OldMachineTerm::RetainedBinary {
            format: MachineIntegerType::UInt64,
            ..
        } => raise_kernel_term(
            &crate::kernel::KernelTermImport::default().machine(MachineIntegerType::UInt64, term),
            parameter_binding,
            state,
            bound_variables,
        ),
        term if term.int64_as_const().is_some() => Some(SyntaxTerm::ProgramExpression(
            ProgramExpression::value(MachineIntegerType::UInt64.value_from_term(term.clone())?),
        )),
        // A call's `uint64` result is spelled as the call result it is,
        // already at the equality's unsigned format.
        term if call_result_type(term, state) == Some(ProgramType::UInt64) => {
            synthesize_surface_bitvector(term, parameter_binding, state, bound_variables)
        }
        term => {
            let root =
                crate::kernel::KernelTermImport::default().machine(MachineIntegerType::Int64, term);
            let crate::kernel::KernelTermNode::Call { name, arguments } = root.node() else {
                return None;
            };
            raise_call(name, arguments, parameter_binding, state, bound_variables)
        }
    }
}

thread_local! {
    /// The cell of the 64-bit read an unsigned equality spells at `uint64`.
    static UNSIGNED_WIDE_READ: std::cell::RefCell<Option<Address>> =
        const { std::cell::RefCell::new(None) };
}

/// Marks, while it lives, the cell whose 64-bit reads the unsigned operand
/// being raised spells at `uint64`.
struct UnsignedWideReadScope(Option<Address>);

impl UnsignedWideReadScope {
    fn enter(pointer: &Address) -> Self {
        Self(UNSIGNED_WIDE_READ.with(|slot| slot.replace(Some(pointer.clone()))))
    }
}

impl Drop for UnsignedWideReadScope {
    fn drop(&mut self) {
        UNSIGNED_WIDE_READ.with(|slot| slot.replace(self.0.take()));
    }
}

/// The type a versioned read of `pointer` at `kind` is spelled at: its
/// kernel decoding, or `uint64` for a read of the cell an unsigned equality
/// marked. A read nested in that read's address is of another cell, so it
/// keeps its decoding.
fn versioned_read_type(pointer: &Address, kind: crate::kernel::LoadKind) -> Option<ProgramType> {
    if kind.scalar_read_type() == Some(ProgramType::Int64)
        && UNSIGNED_WIDE_READ.with(|slot| slot.borrow().as_ref() == Some(pointer))
    {
        return Some(ProgramType::UInt64);
    }
    kind.scalar_read_type()
}

/// Keep the observation's interpretation inside its program point selector.
fn synthesize_observation_operand(
    expression: SyntaxTerm,
    format: ProgramType,
) -> Option<SyntaxTerm> {
    Some(match expression {
        SyntaxTerm::At {
            selector,
            expression,
        } => SyntaxTerm::At {
            selector,
            expression: Box::new(synthesize_observation_operand(*expression, format)?),
        },
        SyntaxTerm::Old(expression) => SyntaxTerm::Old(Box::new(synthesize_observation_operand(
            *expression,
            format,
        )?)),
        // The node the cast's printed text parses to. Its Surface operand is
        // authoritative: it keeps resource fields and scoped bindings.
        expression => crate::surface::lowering::click_cast_term(expression, format, false, false),
    })
}

/// A `uint32` order spelled as a comparison of `uint32` operands.
///
/// The kernel's 32-bit words carry no signedness, so each operand is spelled
/// so that it reads as `uint32`: constants and `uint32` locals keep their
/// direct spellings, and computed operands and signed locals receive an
/// explicit `uint32` cast; a state-relative operand is spelled in its state.
/// A written comparison of two `uint32` values is the `uint32` comparison,
/// whatever a named local holds, so the spelling lowers back to this order.
fn synthesize_unsigned_comparison(
    operator: ComparisonOperator,
    [left, right]: [&OldMachineTerm; 2],
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    // The `uint32` local holding the operand, named directly: a signed local
    // can hold the same bits, and its name would make the comparison signed.
    let operand = |term: &OldMachineTerm| match term.as_const() {
        Some(_) => Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
            ProgramValue::UInt32(term.clone()),
        ))),
        None => state
            .locals()
            .names_holding_integer(term)
            .find(|name| {
                !name.is_named("result")
                    && *name != &crate::kernel::CONTRACT_RESULT
                    && state.locals().get(*name).is_some_and(|value| {
                        value.program_type() == crate::kernel::ProgramType::UInt32
                            && value
                                .native_payload()
                                .is_none_or(|native| matches!(native, ProgramValue::UInt32(_)))
                    })
            })
            .map(|name| {
                synthesize_call_capture(state, name).unwrap_or_else(|| {
                    SyntaxTerm::ProgramExpression(ProgramExpression::Variable(surface_local_name(
                        name,
                    )))
                })
            })
            .or_else(|| {
                let expression =
                    synthesize_surface_bitvector(term, parameter_binding, state, bound_variables)?;
                // A state-relative operand is the uint32 word itself, spelled
                // in its state; a conversion would wrap its selected read.
                if matches!(expression, SyntaxTerm::At { .. } | SyntaxTerm::Old(_)) {
                    return Some(expression);
                }
                synthesize_uint32_operand(expression)
            }),
    };
    let left = operand(left)?;
    let right = operand(right)?;
    Some(SyntaxProposition::Comparison {
        left,
        operator,
        right,
    })
}

/// A local's storage is spelled by the local, such as `&pool`.
fn synthesize_resource_local_address(
    address: &Address,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    let name = state.locals().name_for_slot(address)?;
    let object = ProgramExpression::Variable(surface_local_name(name));
    Some(SyntaxTerm::ProgramExpression(
        if state.locals().array_object_element_type(name).is_some() {
            object
        } else {
            ProgramExpression::AddressOf(Box::new(object))
        },
    ))
}

fn synthesize_resource_thin_pointer_argument(
    address: &Address,
    address_is_provenance: bool,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
    written_argument: impl FnOnce() -> Option<SyntaxTerm>,
) -> Option<SyntaxTerm> {
    synthesize_resource_local_address(address, state).or_else(|| {
        match binder_addressed_pointer_at_address(
            address,
            || address_is_provenance,
            bound_variables,
        ) {
            Some(BinderAddressed::Own(binder)) => Some(SyntaxTerm::ProgramExpression(binder)),
            // The complete-value route can find an exact local, cast or read.
            // An address alone can select the wrong provenance in these cases.
            Some(BinderAddressed::Foreign | BinderAddressed::UnnamedOwn) => written_argument(),
            None => synthesize_surface_pointer_expression(
                address,
                parameter_binding,
                state,
                bound_variables,
            ),
        }
    })
}

/// One argument of a declared resource, spelled by the value it carries.
fn synthesize_surface_resource_argument(
    argument: crate::kernel::ResourceFieldValue<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    use crate::kernel::ResourceFieldValue as A;
    match argument {
        A::Program(ProgramValue::Pointer(pointer)) if pointer.is_wide() => {
            synthesize_resource_local_address(pointer.address(), state)
                .or_else(|| slices::raise_slice(pointer, parameter_binding, state, bound_variables))
        }
        A::Program(ProgramValue::Pointer(pointer)) => {
            synthesize_resource_local_address(pointer.address(), state)
                .or_else(|| raise_whole_pointer(pointer, parameter_binding, state, bound_variables))
        }
        A::Program(ProgramValue::Parameter(term)) => {
            synthesize_surface_algebraic(term, parameter_binding, state, bound_variables)
        }
        A::Algebraic(term) => {
            synthesize_surface_algebraic(term, parameter_binding, state, bound_variables)
        }
        A::Integer(term) => synthesize_surface_integer(
            &term.clone().into(),
            parameter_binding,
            state,
            bound_variables,
        ),
        A::Program(
            ProgramValue::Int8(value)
            | ProgramValue::UInt8(value)
            | ProgramValue::Int16(value)
            | ProgramValue::UInt16(value)
            | ProgramValue::Int32(value)
            | ProgramValue::UInt32(value)
            | ProgramValue::Int64(value),
        ) => synthesize_surface_bitvector(value, parameter_binding, state, bound_variables),
        A::Program(value @ ProgramValue::UInt64(_)) => {
            let (_, word) = value.written_integer_operand()?;
            raise_written_word(word, parameter_binding, state, bound_variables)
        }
        _ => {
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                format!(
                    "resource argument: no route for a `{}` value",
                    debug_variant_path(&argument, 2)
                )
            });
            None
        }
    }
}

/// The variant path, up to `depth` variants deep, that a value's `Debug`
/// form opens with: `Program::Float32` for a float argument. It names the
/// kind a raise reason has no route for.
fn debug_variant_path(value: &impl std::fmt::Debug, depth: usize) -> String {
    let debug = format!("{value:?}");
    let mut path = Vec::new();
    for segment in debug.split('(').take(depth) {
        let name = segment
            .split(|c: char| !(c.is_alphanumeric() || c == '_'))
            .next()
            .unwrap_or_default();
        if name.is_empty() {
            break;
        }
        path.push(name);
        if name.len() != segment.len() {
            break;
        }
    }
    path.join("::")
}

/// A call result already carries its native pointer type. When that type
/// supplies the range stride, use the saved pointer directly.
fn synthesize_saved_result_range_base(
    base: &SyntaxTerm,
    range: &MemoryRange,
) -> Option<SyntaxTerm> {
    let SyntaxTerm::RegionResult(region) = base else {
        return None;
    };
    if range.element_width() == 1 && range.carrier_has_known_bounds() {
        return None;
    }
    let selector = ProgramPointSelector::ProgramPoint(ProgramPointRef {
        region: region.clone(),
        kind: ProgramPointKind::Exit,
    });
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let points = slot.borrow();
        let points = points.as_ref()?;
        points.get(&selector)?;
        let value = points
            .region_result_value_at(region, Some(&selector))
            .ok()?;
        let pointer = value.value().pointer()?;
        if pointer.address() != range.base()
            || matches!(
                pointer.object_class(),
                Some(crate::kernel::effective_type::CAccessClass::Struct(_))
            )
            || pointer.program_type().pointee_type()?.byte_width() != range.element_width()
        {
            return None;
        }
        Some(SyntaxTerm::At {
            selector,
            expression: Box::new(base.clone()),
        })
    })
}

pub(super) fn synthesize_surface_resource_subject(
    resource: &Resource,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<ResourceSubject> {
    let _frame = SurfaceSynthesisFrame::enter("resource")?;
    if let Resource::Star(pair) = resource {
        return Some(ResourceSubject::Star(
            Box::new(synthesize_surface_resource_subject(
                &pair.0,
                parameter_binding,
                state,
                bound_variables,
            )?),
            Box::new(synthesize_surface_resource_subject(
                &pair.1,
                parameter_binding,
                state,
                bound_variables,
            )?),
        ));
    }
    if matches!(resource, Resource::Emp) {
        return Some(ResourceSubject::Emp);
    }
    // A theorem's resource parameter is its written name, which lowering
    // reads back to the parameter at the same position.
    if let Resource::Parameter(variable) = resource {
        let name = bound_variables
            .get(variable)
            .and_then(|binder| binder.written());
        if name.is_none() {
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                "resource parameter: no written binder names it".to_string()
            });
        }
        let name = name?.to_owned();
        return Some(ResourceSubject::Parameter {
            name,
            index: usize::try_from(variable.0).ok()?,
        });
    }
    // A region's footprint is `R.footprint`, for the region whose recorded
    // entry and exit it runs between; lowering reads that region's footprint
    // back from the same records.
    if let Resource::Footprint(footprint) = resource {
        let region = SYNTHESIS_RECORDED_POINTS
            .with(|slot| slot.borrow().as_ref()?.footprint_region(footprint));
        if region.is_none() {
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                "footprint: no recorded region runs between its points".to_string()
            });
        }
        return Some(ResourceSubject::Footprint(region?));
    }
    // A declared composite or token is its name applied to its arguments,
    // `list(node)` or `slot(&pool, p)`, which lowering reads back to the
    // same resource.
    if let Resource::Composite { name, arguments } | Resource::Token { name, arguments } = resource
    {
        let kind = if matches!(resource, Resource::Composite { .. }) {
            crate::surface::ResourceKind::Composite
        } else {
            crate::surface::ResourceKind::Token
        };
        let arguments = (0..arguments.len())
            .map(|index| {
                let retained = arguments.retained_program_slot(index);
                if let Some(value) = retained
                    && MachineIntegerType::from_program_type(value.program_type())
                        .is_some_and(|format| format.format().bits() <= 64)
                    && let Some(root) = value.producer_root()
                    && let Some(argument) = raise_written_word(
                        MachineOperandView::Shared(&root),
                        parameter_binding,
                        state,
                        bound_variables,
                    )
                {
                    return Some(argument);
                }
                let written_argument = || {
                    arguments.get(index).and_then(|argument| {
                        synthesize_surface_resource_argument(
                            argument,
                            parameter_binding,
                            state,
                            bound_variables,
                        )
                    })
                };
                let raised = if let Some((address, address_is_provenance)) =
                    retained.and_then(|value| value.written_thin_pointer_address())
                {
                    synthesize_resource_thin_pointer_argument(
                        &address,
                        address_is_provenance,
                        parameter_binding,
                        state,
                        bound_variables,
                        written_argument,
                    )
                } else {
                    written_argument()
                };
                if raised.is_none() {
                    crate::surface::proof::raise_lower_audit::note_reason(|| {
                        format!("resource `{name}`: argument {index} unspelled")
                    });
                }
                raised
            })
            .collect::<Option<Vec<_>>>()?;
        return Some(ResourceSubject::Declared {
            kind,
            name: name.clone(),
            arguments,
            parameter_types: Vec::new(),
        });
    }
    // A bound instance is its binder: `b` for `owns b: box(child)`, `r` for
    // `let { rest: r } = unfold(t)`, as the path's proof scope binds it (the
    // newest binding of a name; a rebound name no longer names its earlier
    // instance). A bare binder names the instance the state holds under that identity,
    // so it spells this instance only while the state holds this one: a
    // consumed, produced or remade instance is another value of the binder.
    // Such an instance is spelled `at(P, b)`, with `P` the point its mint
    // recorded on it, when the state named there holds this very instance.
    if let Resource::Instance(instance) = resource {
        let identity = instance.identity();
        let name = SYNTHESIS_RECORDED_POINTS.with(|slot| {
            slot.borrow()
                .as_ref()?
                .scope_names()
                .name_of(identity)
                .map(str::to_owned)
        });
        let Some(name) = name else {
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                "resource instance: no binder in the proof scope names it".to_string()
            });
            return None;
        };
        let current = ResourceSubject::Instance {
            name,
            identity,
            at: None,
        };
        if state
            .resource_instance_at_path(identity, &[])
            .is_some_and(|held| held.is_same_value(instance))
        {
            return Some(current);
        }
        // The contract's own entry instance is spelled at the function's
        // entry, where the entry state holds it.
        if let Some(introduced) = instance.introduction()
            && let crate::kernel::model_fields::ModelMint::ContractEntry { .. } =
                introduced.minted_by
        {
            let held_at_entry = SYNTHESIS_ENTRY_STATE.with(|slot| {
                slot.borrow().as_ref().is_some_and(|entry| {
                    entry
                        .resource_instance_at_path(identity, &[])
                        .is_some_and(|held| held.is_same_value(instance))
                })
            });
            if !held_at_entry {
                crate::surface::proof::raise_lower_audit::note_reason(|| {
                    "resource instance: the contract entry it was minted at does not hold it"
                        .to_string()
                });
                return None;
            }
            return Some(ResourceSubject::At {
                selector: ProgramPointSelector::ProgramPoint(ProgramPointRef {
                    region: CodeRegionRef::Function,
                    kind: ProgramPointKind::Entry,
                }),
                resource: Box::new(current),
            });
        }
        if instance.introduction().is_none() {
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                "resource instance: its binder names another instance here, and no mint recorded a point for this one".to_string()
            });
            return None;
        }
        let selector = SYNTHESIS_RECORDED_POINTS
            .with(|slot| slot.borrow().as_ref()?.introduced_instance_point(instance));
        let Some(selector) = selector else {
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                "resource instance: its mint point names no recorded state holding it".to_string()
            });
            return None;
        };
        return Some(ResourceSubject::At {
            selector,
            resource: Box::new(current),
        });
    }
    let Resource::Memory(range) = resource else {
        crate::surface::proof::raise_lower_audit::note_reason(|| {
            format!(
                "resource: no Surface route for a `{}` resource",
                debug_variant_path(resource, 1)
            )
        });
        return None;
    };
    let unspelled = |what: &str| {
        crate::surface::proof::raise_lower_audit::note_reason(|| {
            format!("memory range: {what} unspelled")
        });
    };
    // A scalar's storage is its address, not its current value or the zero
    // offset within its block. The slot index supplies the exact local name.
    // An object's own spelling (a prepared parameter object, a materialized
    // result, a local's slot) lowers to the object's address, which carries
    // its allocation; a pointer the router names carries what a pointer at
    // that address carries.
    // A range whose carrier is a member array was formed through that
    // member: it is spelled as the parser spells the member, which lowers
    // back to the same subobject, rather than from the owner's address.
    if let Some(subject) =
        synthesize_member_array_range(range, parameter_binding, state, bound_variables)
    {
        return Some(subject);
    }
    let mut base_names_object = true;
    let surface_base = if let Some(object) = prepared_parameter_object(range.base()) {
        object
    } else if is_materialized_address(range.base()) {
        let Some(base) = synthesize_materialized_result(range.base()) else {
            unspelled("materialized result base");
            return None;
        };
        base
    } else if let Some(name) = state.locals().name_for_slot(range.base()) {
        let object = ProgramExpression::Variable(surface_local_name(name));
        let address = if state.locals().array_object_element_type(name).is_some() {
            object
        } else {
            ProgramExpression::AddressOf(Box::new(object))
        };
        SyntaxTerm::ProgramExpression(address)
    } else {
        let Some(base) = synthesize_surface_pointer_expression(
            range.base(),
            parameter_binding,
            state,
            bound_variables,
        ) else {
            unspelled("base");
            return None;
        };
        base_names_object = false;
        base
    };
    let cast = |base: SyntaxTerm, to: ProgramType| {
        let cast = synthesize_observation_operand(base, to);
        if cast.is_none() {
            unspelled(&format!("base cast to {to:?}"));
        }
        cast
    };
    // One element whose index only a recorded point names is written
    // `p[at(L, i)]`, which the parser reads as a saved-memory subject over
    // the parameter at its own element width.
    if let SyntaxTerm::Add(element_base, index) = &surface_base
        && contract_expression_to_program_expression(index).is_none()
        && range.wide_bounds().is_none()
        && let (start, end) = range.bound_terms()
        && start.as_const() == Some(0)
        && end.as_const() == Some(1)
        && parameter_binding
            .parameters
            .iter()
            .zip(parameter_binding.arguments)
            .any(|(parameter, argument)| {
                matches!(element_base.as_ref(), SyntaxTerm::ProgramExpression(name)
                    if *name == parameter_pointer_name(parameter, argument))
                    && parameter
                        .interface_type()
                        .pointee_type()
                        .map(|pointee| pointee.to_kernel_type().byte_width())
                        == Some(range.element_width())
            })
    {
        return Some(ResourceSubject::SavedMemory {
            base: (**element_base).clone(),
            start: (**index).clone(),
            end: None,
        });
    }
    let surface_base =
        if let Some(saved_result) = synthesize_saved_result_range_base(&surface_base, range) {
            saved_result
        } else {
            // A range counts its retained element width, which need not be the
            // pointee width of the name (for example, a struct field's backing),
            // so its scalar coordinates are spelled at that width. The cast
            // never changes the pointer's carrier (C11 6.3.2.3p7 keeps the
            // value), except a conversion to a character pointer, which forms
            // the byte view of the whole allocation. A range that carries its
            // allocation where its base's own pointer would not is spelled
            // through that byte view; otherwise the base already carries the
            // range's carrier and is cast only to the element type. The whole object of an abstract type, `[p, p + sizeof(T))`,
            // is spelled over its own pointer, which lowers back to that object.
            let abstract_object = range.wide_bounds().is_some_and(|(start, end)| {
                start.uint64_as_const() == Some(0)
                    && crate::kernel::TypeParameterName::of_size_term(end).is_some()
            });
            let element_pointer = match range.element_width() {
                _ if abstract_object => None,
                1 => Some(ProgramType::UInt8Pointer),
                2 => Some(ProgramType::UInt16Pointer),
                4 => Some(ProgramType::Int32Pointer),
                8 => Some(ProgramType::UInt64Pointer),
                _ => None,
            };
            match element_pointer {
                None => surface_base,
                Some(element_pointer)
                    if range.carrier_has_known_bounds()
                        && !base_names_object
                        && !range.base_pointer_carries_allocation() =>
                {
                    let bytes = cast(surface_base, ProgramType::UInt8Pointer)?;
                    if element_pointer == ProgramType::UInt8Pointer {
                        bytes
                    } else {
                        cast(bytes, element_pointer)?
                    }
                }
                // A base that already carries the allocation keeps it: a
                // character view goes through `void *`, whose conversion to a
                // character pointer keeps the value, rather than forming the
                // byte view of the base's own root.
                Some(ProgramType::UInt8Pointer) if range.carrier_has_known_bounds() => cast(
                    cast(surface_base, ProgramType::VoidPointer)?,
                    ProgramType::UInt8Pointer,
                )?,
                Some(element_pointer) => cast(surface_base, element_pointer)?,
            }
        };
    // A wide range reads its bounds as uint64. A point-named word read
    // carries the bits, so the range supplies the interpretation.
    let wide = range.wide_bounds().is_some();
    let raise_bound = |bound: &OldMachineTerm| {
        if wide
            && let OldMachineTerm::MemoryLoad(point, cell, crate::kernel::LoadKind::Bits64) = bound
            && point.read_version_id().is_some()
        {
            return synthesize_typed_word_read(
                point,
                cell,
                ProgramType::UInt64,
                parameter_binding,
                state,
                bound_variables,
            );
        }
        synthesize_surface_bitvector(bound, parameter_binding, state, bound_variables)
    };
    let (range_start, range_end) = range.bound_terms();
    let Some(surface_start) = raise_bound(range_start) else {
        unspelled("start bound");
        return None;
    };
    let Some(surface_end) = raise_bound(range_end) else {
        unspelled("end bound");
        return None;
    };
    let (Some(semantic_base), Some(start), Some(end)) = (
        contract_expression_to_program_expression(&surface_base),
        contract_expression_to_program_expression(&surface_start),
        contract_expression_to_program_expression(&surface_end),
    ) else {
        return Some(ResourceSubject::SavedMemory {
            base: surface_base,
            start: surface_start,
            end: Some(surface_end),
        });
    };
    Some(ResourceSubject::Memory(ContractSegment {
        uninitialized: false,
        state: ContractSegmentState::Current,
        base: semantic_base,
        start,
        end,
        surface: ContractSegmentSurface::Range {
            base: surface_base,
            start: surface_start,
            end: surface_end,
        },
    }))
}

/// A range over a scalar array member of a struct the call names, `p->data[a..b]`
/// or the one element `p->data[j]`, spelled from the range's member carrier:
/// the object it was selected within is a struct owner's pointee, and the
/// base's offset in it falls inside that owner's array field. The segment is
/// the one the parser builds for that spelling: the member's address narrowed
/// to its subobject, at the range's own bounds, or that address advanced to
/// element `j` for one element.
fn synthesize_member_array_range(
    range: &crate::kernel::MemoryRange,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<ResourceSubject> {
    let within = range.member_carrier_within()?;
    if range.wide_bounds().is_some() {
        return None;
    }
    let width = range.element_width();
    for owner in range_struct_owners(parameter_binding, state) {
        if owner.pointer.provenance() != within {
            continue;
        }
        let Some(offset) = range
            .base()
            .shared_element_index_from_base_with_width(&owner.pointer, 1)
            .and_then(|index| index.operand_view().word32_constant())
        else {
            continue;
        };
        let Some((name, field, index)) = owner.layout.fields().iter().find_map(|(name, field)| {
            if field.array_shape().is_some_and(|shape| shape.len() > 1)
                || field.struct_name().is_some()
                || field.union_name().is_some()
            {
                return None;
            }
            // A scalar element, as the parser's indexed scalar field
            // takes it: no pointer or floating-point arrays.
            let element_type = field
                .interface_type()
                .to_kernel_type()
                .array_element_type()
                .filter(|element| {
                    !element.is_pointer()
                        && !matches!(element, ProgramType::Float32 | ProgramType::Float64)
                })?;
            let from = offset.checked_sub(field.offset_bytes())?;
            (element_type.byte_width() == width && from < field.byte_width() && from % width == 0)
                .then(|| (name, field, from / width))
        }) else {
            continue;
        };
        let member = ProgramExpression::TypedLoad {
            pointer: Box::new(ProgramExpression::Subobject {
                pointer: Box::new(crate::kernel::program_expression::pointer_offset_bytes(
                    owner.base.clone(),
                    field.offset(),
                )),
                width: field.byte_width(),
            }),
            value_type: field.interface_type().to_kernel_type(),
            volatile: false,
            pointee_constant: field.pointee_is_constant(),
            access_class: None,
            source: Default::default(),
        };
        let member_surface = SyntaxTerm::Field {
            pointee_struct: None,
            base: Box::new(program_operand(owner.base.clone())),
            field: name.clone(),
            field_type: Some(field.interface_type()),
            lowered: member.clone(),
            offset_bytes: field.offset(),
        };
        let (start, end) = range.bound_terms();
        if index == 0 {
            let start_surface =
                synthesize_surface_bitvector(start, parameter_binding, state, bound_variables)?;
            let end_surface =
                synthesize_surface_bitvector(end, parameter_binding, state, bound_variables)?;
            return Some(ResourceSubject::Memory(ContractSegment {
                uninitialized: false,
                state: ContractSegmentState::Current,
                base: member,
                start: contract_expression_to_program_expression(&start_surface)?,
                end: contract_expression_to_program_expression(&end_surface)?,
                surface: ContractSegmentSurface::Range {
                    base: member_surface,
                    start: start_surface,
                    end: end_surface,
                },
            }));
        }
        if start.as_const() != Some(0) || end.as_const() != Some(1) {
            return None;
        }
        // One element is its address, `&p->data[j]`, which the parser keeps
        // as the program expression it lowers to.
        let address = ProgramExpression::AddressOf(Box::new(ProgramExpression::Index(
            Box::new(member),
            Box::new(crate::kernel::program_expression::int32_literal(
                index.into(),
            )),
        )));
        let zero = crate::kernel::program_expression::int32_literal(0);
        let one = crate::kernel::program_expression::int32_literal(1);
        return Some(ResourceSubject::Memory(ContractSegment {
            uninitialized: false,
            state: ContractSegmentState::Current,
            base: address.clone(),
            start: zero.clone(),
            end: one.clone(),
            surface: ContractSegmentSurface::Range {
                base: SyntaxTerm::ProgramExpression(address),
                start: SyntaxTerm::ProgramExpression(zero),
                end: SyntaxTerm::ProgramExpression(one),
            },
        }));
    }
    None
}

/// Whether a parameter's bare name still means the value it was passed: false
/// once the function has reassigned it, when the bare name means the new value
/// and the passed one is spelled at function entry instead.
fn parameter_names_its_argument(
    name: &crate::kernel::BindingName,
    argument: &ProgramExpression,
    state: &ExecutionState,
) -> bool {
    // A by-value aggregate parameter's name denotes the object its binding
    // holds in `state`: the input object until the body copies it, and the
    // copy afterwards. The input object is then read only through `old` or a
    // recorded point, never through the bare name.
    if let Some(slot) = state.locals().aggregate_object_pointer(name) {
        return argument
            .pointer_literal()
            .is_none_or(|passed| passed.address() == slot);
    }
    let ProgramExpression::Value(passed) = argument else {
        return true;
    };
    state.locals().get(name).is_none_or(|current| {
        current == &crate::kernel::StoredExecutionValue::from(passed.value().clone())
    })
}

/// How a pointer `name` steps in C, as lowering reads it
/// (`PointerElement::of_name`): by the struct a C declaration of it names,
/// or by four bytes, the carrier a raised offset counts in, or by another
/// declared pointee's width.
enum DeclaredStride<'a> {
    Struct(&'a str),
    FourBytes,
    Other,
}

fn declared_stride(name: &crate::kernel::BindingName) -> DeclaredStride<'_> {
    if name.local_id().is_none() && name.static_id().is_none() {
        return DeclaredStride::FourBytes;
    }
    if let Some(tag) = name.struct_name() {
        return DeclaredStride::Struct(tag);
    }
    match name.program_type().and_then(|ty| ty.pointee_type()) {
        Some(pointee) if pointee.byte_width() != 4 => DeclaredStride::Other,
        _ => DeclaredStride::FourBytes,
    }
}

/// `base` cast to the four-byte carrier a raised offset counts in.
fn as_four_byte_carrier(base: ProgramExpression) -> ProgramExpression {
    ProgramExpression::Cast {
        expression: Box::new(base),
        target_type: ProgramType::Int32Pointer,
        integer_mode: crate::kernel::IntegerCastMode::Standard,
        pointee_struct: None,
        pointee_struct_size: None,
        pointee_volatile: false,
        pointee_constant: false,
        explicit_qualification: false,
    }
}

/// `base` as a pointer that steps by four bytes, the units a raised index
/// counts. A C name declared to step by anything else, such as a struct
/// pointer, is cast to the four-byte carrier: C pointer arithmetic on it
/// steps by its declared type.
fn in_four_byte_units(base: ProgramExpression) -> ProgramExpression {
    match &base {
        ProgramExpression::Variable(name)
            if !matches!(declared_stride(name), DeclaredStride::FourBytes) =>
        {
            as_four_byte_carrier(base)
        }
        _ => base,
    }
}

/// The pointer `byte_offset` bytes, a multiple of four, past `base`. Off a
/// C name declared to point to a struct, the struct's layout decides: the
/// declared scalar field at that offset is spelled `&base->field`, and any
/// other offset counts in the four-byte carrier, `(base as (int32 *)) + k`.
/// A base that steps by four bytes is stepped directly, `base + k`.
fn pointer_at_byte_offset(base: ProgramExpression, byte_offset: i64) -> SyntaxTerm {
    let carrier_offset = |base: ProgramExpression| {
        SyntaxTerm::ProgramExpression(ProgramExpression::Add(
            Box::new(base),
            Box::new(ProgramExpression::value(ProgramValue::Int32(
                OldMachineTerm::constant((byte_offset / 4) as u32),
            ))),
        ))
    };
    let ProgramExpression::Variable(name) = &base else {
        return carrier_offset(base);
    };
    match declared_stride(name) {
        DeclaredStride::FourBytes => carrier_offset(base),
        DeclaredStride::Other => carrier_offset(as_four_byte_carrier(base)),
        DeclaredStride::Struct(tag) => match struct_field_at(tag, byte_offset) {
            Some((field_name, field)) => field_address(base, field_name, &field),
            None => carrier_offset(as_four_byte_carrier(base)),
        },
    }
}

/// The scalar or pointer field struct `tag` declares at `byte_offset`.
fn struct_field_at(
    tag: &str,
    byte_offset: i64,
) -> Option<(String, crate::languages::interface::RecordField)> {
    SYNTHESIS_STRUCT_OWNERS.with(|slot| {
        let owners = slot.borrow();
        let layout = owners.as_ref()?.structs.get(tag)?;
        layout
            .fields()
            .iter()
            .find(|(_, field)| {
                let ty = field.interface_type().to_kernel_type();
                i64::from(field.offset_bytes()) == byte_offset
                    && field.union_name().is_none()
                    && field.boxed().is_none()
                    && (ty.is_pointer() || field.struct_name().is_none())
            })
            .map(|(name, field)| (name.clone(), field.clone()))
    })
}

/// `&base->field` as a C expression.
fn field_address_expression(
    base: ProgramExpression,
    field_name: &str,
    field: &crate::languages::interface::RecordField,
) -> Option<ProgramExpression> {
    match field_address(base, field_name.to_owned(), field) {
        SyntaxTerm::CUnary { lowered, .. } => Some(lowered),
        _ => None,
    }
}

/// `&base->field`, as the parser spells a field's address.
fn field_address(
    base: ProgramExpression,
    field_name: String,
    field: &crate::languages::interface::RecordField,
) -> SyntaxTerm {
    let pointer = if field.offset_bytes() == 0 {
        base.clone()
    } else {
        ProgramExpression::PointerOffsetBytes {
            pointer: Box::new(base.clone()),
            bytes: field.offset_bytes().into(),
        }
    };
    let read = ProgramExpression::TypedLoad {
        pointer: Box::new(pointer),
        value_type: field.interface_type().to_kernel_type(),
        volatile: false,
        pointee_constant: field.pointee_is_constant(),
        access_class: None,
        source: Default::default(),
    };
    SyntaxTerm::CUnary {
        operand: Box::new(SyntaxTerm::Field {
            pointee_struct: None,
            base: Box::new(program_operand(base)),
            field: field_name,
            field_type: Some(field.interface_type()),
            lowered: read.clone(),
            offset_bytes: field.offset_bytes().into(),
        }),
        lowered: ProgramExpression::AddressOf(Box::new(read)),
    }
}

pub(super) fn synthesize_surface_pointer_offset(
    term: &AddressOffset,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let _frame = SurfaceSynthesisFrame::enter("pointer-offset")?;
    for (parameter, argument) in parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
    {
        if let Some(pointer) = argument.pointer_literal()
            && pointer.offset == *term
            && parameter_names_its_argument(
                &crate::surface::surface_parameter_binding(parameter.binding_name()),
                argument,
                state,
            )
        {
            return Some(SyntaxTerm::ProgramExpression(parameter_pointer_name(
                parameter, argument,
            )));
        }
    }
    if let Some(field) = synthesize_parameter_field_pointer_value(term, parameter_binding, state) {
        return Some(field);
    }
    match term.view() {
        OffsetView::Add(left, right) => {
            let indexed_pointer = |base: &AddressOffset, byte_offset: &AddressOffset| {
                let OffsetView::Constant(byte_offset) = byte_offset.view() else {
                    return None;
                };
                if byte_offset % 4 != 0 {
                    return None;
                }
                let SyntaxTerm::ProgramExpression(base) = synthesize_surface_pointer_offset(
                    base,
                    parameter_binding,
                    state,
                    bound_variables,
                )?
                else {
                    return None;
                };
                Some(pointer_at_byte_offset(base, byte_offset))
            };
            let dynamically_indexed_pointer = |base: &AddressOffset, index: &AddressOffset| {
                let OffsetView::Int32Scaled {
                    index,
                    byte_width: 4,
                } = index.view()
                else {
                    return None;
                };
                let base =
                    contract_expression_to_program_expression(&synthesize_surface_pointer_offset(
                        base,
                        parameter_binding,
                        state,
                        bound_variables,
                    )?)?;
                let index = contract_expression_to_program_expression(&raise_written_word(
                    index.operand_view(),
                    parameter_binding,
                    state,
                    bound_variables,
                )?)?;
                Some(SyntaxTerm::ProgramExpression(ProgramExpression::Add(
                    Box::new(in_four_byte_units(base)),
                    Box::new(index),
                )))
            };
            indexed_pointer(left, right)
                .or_else(|| indexed_pointer(right, left))
                .or_else(|| dynamically_indexed_pointer(left, right))
                .or_else(|| dynamically_indexed_pointer(right, left))
        }
        // An element index names its scaled offset, as for `int32` above:
        // `values[x]` for an unsigned `x` scales `(uint64)x`, and two such
        // offsets are equal exactly when their indices are.
        OffsetView::Int32Scaled {
            index,
            byte_width: 1 | 4,
        }
        | OffsetView::Int64Scaled {
            index,
            byte_width: 1 | 4,
            unsigned: true,
        } => raise_written_word(
            index.operand_view(),
            parameter_binding,
            state,
            bound_variables,
        ),
        OffsetView::Constant(_)
        | OffsetView::Variable(_)
        | OffsetView::Int32Scaled { .. }
        | OffsetView::Int64Scaled { .. } => None,
    }
}

/// Names a canonical pointer value through a currently readable pointer field
/// of a struct parameter. Allocation identity conditions compare canonical
/// allocation offsets, not the memory-load syntax that produced them; this
/// reverse lookup recovers stable source syntax at each recorded state.
fn synthesize_parameter_field_pointer_value(
    term: &AddressOffset,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    for (parameter, argument) in parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
    {
        let (Some(layout), Some(base)) = (parameter.struct_layout(), argument.pointer_literal())
        else {
            continue;
        };
        if !parameter_names_its_argument(
            &crate::surface::surface_parameter_binding(parameter.binding_name()),
            argument,
            state,
        ) {
            continue;
        }
        for (field_name, field) in layout.fields() {
            let value_type = field.interface_type().to_kernel_type();
            if !value_type.is_pointer() {
                continue;
            }
            let field_pointer = base.offset_by_bytes(field.offset_bytes());
            let loaded_offset = match state.memory().load(&field_pointer) {
                ExpressionOutcome::Value(ProgramValue::Pointer(value)) => value.offset.clone(),
                // Struct pointer fields are represented in contract memory
                // by their pointer-width scalar offset.
                ExpressionOutcome::Value(ProgramValue::Int32(value)) => AddressOffset::scale_int32(
                    value,
                    i64::from(value_type.pointee_type()?.byte_width()),
                ),
                _ => continue,
            };
            if !crate::kernel::offsets_have_same_canonical_form(&loaded_offset, term) {
                continue;
            }
            let base_expression = ProgramExpression::Variable(
                crate::surface::surface_parameter_binding(parameter.binding_name()),
            );
            let lowered_pointer = owner_member_pointer(&base_expression, field);
            return Some(SyntaxTerm::Field {
                pointee_struct: None,
                base: Box::new(program_operand(base_expression)),
                field: field_name.clone(),
                field_type: Some(field.interface_type()),
                lowered: ProgramExpression::TypedLoad {
                    pointer: Box::new(lowered_pointer),
                    value_type,
                    volatile: false,
                    pointee_constant: field.pointee_is_constant(),
                    access_class: None,
                    source: Default::default(),
                },
                offset_bytes: field.offset_bytes().into(),
            });
        }
    }
    // The same lookup through a cast `void *` parameter or a struct-pointer
    // local: a pointer field's cell may hold a view's fresh value rather
    // than a registered load, and this is its only spelling.
    for owner in struct_owners(parameter_binding, state) {
        for (field_name, field) in owner.layout.fields() {
            let value_type = field.interface_type().to_kernel_type();
            if !value_type.is_pointer() {
                continue;
            }
            let field_pointer = owner.pointer.offset_by_bytes(field.offset_bytes());
            let loaded_offset = match state.memory().load(&field_pointer) {
                ExpressionOutcome::Value(ProgramValue::Pointer(value)) => value.offset.clone(),
                ExpressionOutcome::Value(ProgramValue::Int32(value)) => AddressOffset::scale_int32(
                    value,
                    i64::from(value_type.pointee_type()?.byte_width()),
                ),
                _ => continue,
            };
            if !crate::kernel::offsets_have_same_canonical_form(&loaded_offset, term) {
                continue;
            }
            return Some(SyntaxTerm::Field {
                pointee_struct: None,
                base: Box::new(SyntaxTerm::ProgramExpression(owner.base.clone())),
                field: field_name.clone(),
                field_type: Some(field.interface_type()),
                lowered: ProgramExpression::TypedLoad {
                    pointer: Box::new(owner_member_pointer(&owner.base, field)),
                    value_type,
                    volatile: false,
                    pointee_constant: field.pointee_is_constant(),
                    access_class: None,
                    source: Default::default(),
                },
                offset_bytes: field.offset_bytes().into(),
            });
        }
    }
    None
}

/// Compatibility entry for pointer carriers still registered under a name.
fn registered_load_in_state(variable: &Variable, state: &ExecutionState) -> Option<OldMachineTerm> {
    let read = crate::kernel::registered_load_term_for_variable(variable)?;
    scalar_read_in_state(&read, state)
}

/// Whether entry/current synthesis is looking at one actual program point.
/// A later point can have equal memory, and two absent IDs prove nothing.
fn synthesis_states_share_program_point(entry: &ExecutionState, state: &ExecutionState) -> bool {
    std::ptr::eq(entry, state)
        || entry
            .program_point()
            .id()
            .is_some_and(|point| state.program_point().id() == Some(point))
}

/// Spell a read whose version is indexed by its program point. A matching
/// current or entry state can name it; otherwise use the version's selector.
fn synthesize_point_read(
    version: &crate::kernel::ProgramPoint,
    pointer: &Address,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    synthesize_spelled_point_read(
        version,
        pointer,
        value_type,
        parameter_binding,
        state,
        bound_variables,
    )
    .map(|(expression, _)| expression)
}

/// Whether a place declared at `declared` names a read decoded at
/// `value_type`. A pointer load nested in an address carries no type of its
/// own (`design/loads.md`, "Raising"): asked at Click's untyped `Pointer`,
/// any pointer declaration names it, object or function, since one cell at
/// one version point is one load whatever type decodes it.
fn place_names_read_at(value_type: ProgramType, declared: ProgramType) -> bool {
    if value_type == ProgramType::Pointer {
        crate::kernel::PointerLoadCategory::of_type(declared).is_some()
    } else {
        declared == value_type
    }
}

/// Whether a shared term is a `uint64` literal.
fn unsigned_literal_term(term: &crate::kernel::KernelTerm) -> bool {
    crate::kernel::MachineOperandView::Shared(term)
        .literal()
        .is_some_and(|value| value.uint64_as_const().is_some())
}

/// The type a field or load spelling reads at, from its lowered load.
fn spelled_load_type(expression: &SyntaxTerm) -> Option<ProgramType> {
    match expression {
        SyntaxTerm::Field {
            lowered: ProgramExpression::TypedLoad { value_type, .. },
            ..
        }
        | SyntaxTerm::ProgramExpression(ProgramExpression::TypedLoad { value_type, .. })
        | SyntaxTerm::MemoryLoad { value_type, .. } => Some(*value_type),
        _ => None,
    }
}

/// The pointee type of a pointer place's declaration, when `address` is a
/// bare parameter or local: `*pp` with `int32 **pp` reads an `int32 *`.
/// A local shadows a parameter of the same name, as in C, so the state's
/// locals are asked first.
fn declared_pointee_of_named_pointer(
    address: &SyntaxTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<ProgramType> {
    let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) = address else {
        return None;
    };
    let declared = state
        .locals()
        .get(name)
        .map(|local| local.program_type())
        .or_else(|| {
            parameter_binding
                .parameters
                .iter()
                .find(|parameter| {
                    crate::surface::surface_parameter_binding(parameter.binding_name()) == *name
                })
                .map(|parameter| parameter.interface_type().to_kernel_type())
        })?;
    declared
        .pointee_type()
        .filter(|pointee| crate::kernel::PointerLoadCategory::of_type(*pointee).is_some())
}

/// The place that spells the cell at `pointer` read at `value_type` in
/// `state`, with the type it is spelled at: a declared scalar, an owned or
/// declared field, or `load<T>(address)`. Asked at the untyped `Pointer`, a
/// pointer cell is spelled at its declaration's type, or as
/// `load<Pointer>(address)` where no declaration names it.
fn synthesize_cell_place(
    pointer: &Address,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<(SyntaxTerm, ProgramType)> {
    let untyped = value_type == ProgramType::Pointer;
    let spelled = |expression: SyntaxTerm| {
        let ty = spelled_load_type(&expression).unwrap_or(value_type);
        place_names_read_at(value_type, ty).then_some((expression, ty))
    };
    if let Some((name, ty)) = SYNTHESIS_STRUCT_OWNERS.with(|slot| {
        let owners = slot.borrow();
        let (name, ty) = owners.as_ref()?.storage_scalars.get(pointer)?;
        place_names_read_at(value_type, *ty).then(|| (name.clone(), *ty))
    }) {
        return Some((
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)),
            ty,
        ));
    }
    if let Some(field) = synthesize_storage_field(pointer, value_type) {
        return Some(field);
    }
    if let Some(field) =
        synthesize_owned_field_at_address(pointer, value_type, state).and_then(&spelled)
    {
        return Some(field);
    }
    let field = if untyped {
        synthesize_parameter_field_load_matching(pointer, None, parameter_binding, state).or_else(
            || synthesize_local_field_load_matching(pointer, None, parameter_binding, state),
        )
    } else {
        synthesize_struct_field_load(pointer, value_type, parameter_binding, state)
    };
    if let Some(field) = field.and_then(&spelled) {
        return Some(field);
    }
    // A byte read of an element of a parameter or local `uint8` pointer is
    // spelled `p[k]`, as the C source reads it, with no byte view of the
    // address.
    if value_type == ProgramType::UInt8
        && let Some(kind) = crate::kernel::LoadKind::of_type(value_type)
        && let Some(indexed) = synthesize_parameter_indexed_load(
            pointer,
            value_type,
            parameter_binding,
            state,
            bound_variables,
        )
        .or_else(|| {
            synthesize_local_indexed_load(
                pointer,
                kind,
                Some(value_type),
                parameter_binding,
                state,
                bound_variables,
            )
        })
    {
        return Some((indexed, value_type));
    }
    let address =
        synthesize_surface_pointer_expression(pointer, parameter_binding, state, bound_variables)?;
    // A pointer load no place names spells at Click's untyped `Pointer`,
    // whatever type the kernel decoded it at (`design/loads.md`, "Raising").
    let load_type = if untyped {
        declared_pointee_of_named_pointer(&address, parameter_binding, state)
            .unwrap_or(ProgramType::Pointer)
    } else if crate::kernel::PointerLoadCategory::of_type(value_type).is_some() {
        declared_pointee_of_named_pointer(&address, parameter_binding, state)
            .filter(|declared| *declared == value_type)
            .unwrap_or(ProgramType::Pointer)
    } else {
        value_type
    };
    let address = if value_type == ProgramType::UInt8 {
        synthesize_observation_operand(address, ProgramType::UInt8Pointer)?
    } else {
        address
    };
    Some((synthesize_memory_load(address, load_type), load_type))
}

/// The value field of a by-value struct parameter's input object at
/// `pointer`, spelled `p.f` as the parser builds it. The input object is the
/// parameter's retained argument, so the field is found from the parameter's
/// layout and that argument, never from the names a state holds.
fn by_value_parameter_input_field(
    pointer: &Address,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
) -> Option<(SyntaxTerm, ProgramType)> {
    let (parameter, input) = parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
        .filter(|(parameter, _)| parameter.is_struct_value())
        .find_map(|(parameter, argument)| {
            let input = argument.pointer_literal()?;
            (input.base == pointer.base).then_some((parameter, input))
        })?;
    let offset = pointer
        .element_index_from_base_with_width(input, 1)?
        .as_const()?;
    let (name, field) = parameter
        .struct_layout()?
        .fields()
        .iter()
        .find(|(_, field)| field.offset_bytes() == offset)?;
    let declared = field.interface_type().to_kernel_type();
    // An embedded aggregate or array field has no value of its own to read.
    if field.struct_name().is_some()
        || field.union_name().is_some()
        || field.array_element_width().is_some()
        || !place_names_read_at(value_type, declared)
    {
        return None;
    }
    let base = ProgramExpression::Variable(crate::surface::surface_parameter_binding(
        parameter.binding_name(),
    ));
    Some((
        SyntaxTerm::Field {
            pointee_struct: None,
            base: Box::new(program_operand(base.clone())),
            field: name.clone(),
            field_type: Some(field.interface_type()),
            lowered: ProgramExpression::TypedLoad {
                pointer: Box::new(owner_member_pointer(&base, field)),
                value_type: declared,
                volatile: false,
                pointee_constant: field.pointee_is_constant(),
                access_class: None,
                source: Default::default(),
            },
            offset_bytes: field.offset(),
        },
        declared,
    ))
}

/// The field of a global or static struct object at `pointer`, spelled
/// through the object's declaration and read at the field's declared type.
fn synthesize_storage_field(
    pointer: &Address,
    value_type: ProgramType,
) -> Option<(SyntaxTerm, ProgramType)> {
    SYNTHESIS_STRUCT_OWNERS.with(|slot| {
        let owners = slot.borrow();
        let field = owners.as_ref()?.storage_fields.get(pointer)?;
        if !place_names_read_at(value_type, field.ty) {
            return None;
        }
        let base = ProgramExpression::Variable(field.object.clone());
        Some((
            SyntaxTerm::Field {
                pointee_struct: None,
                base: Box::new(SyntaxTerm::ProgramExpression(base.clone())),
                field: field.field.clone(),
                field_type: None,
                lowered: ProgramExpression::TypedLoad {
                    pointer: Box::new(owner_field_pointer(&base, field.offset)),
                    value_type: field.ty,
                    volatile: false,
                    pointee_constant: false,
                    access_class: None,
                    source: Default::default(),
                },
                offset_bytes: field.offset,
            },
            field.ty,
        ))
    })
}

/// [`synthesize_point_read`], with the type its place spells the read at:
/// `value_type`, or, for a pointer load asked at the untyped `Pointer`, the
/// declared type of the field, slot or parameter that names it. A pointer
/// load no place names spells as `load<Pointer>(address)`.
fn synthesize_spelled_point_read(
    version: &crate::kernel::ProgramPoint,
    pointer: &Address,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<(SyntaxTerm, ProgramType)> {
    let untyped = value_type == ProgramType::Pointer;
    let boolean = value_type == ProgramType::Bool;
    let needs_boolean_declaration = boolean
        && !version
            .seen_memory()
            .memory()
            .has_boolean_cell_type(pointer);
    let place = |state: &ExecutionState| {
        if needs_boolean_declaration {
            let field = synthesize_struct_field_load(pointer, value_type, parameter_binding, state)
                .or_else(|| synthesize_owned_field_at_address(pointer, value_type, state))?;
            return Some((field, value_type));
        }
        synthesize_cell_place(
            pointer,
            value_type,
            parameter_binding,
            state,
            bound_variables,
        )
        .or_else(|| {
            // A cell the proof spelled through a qualified name keeps it.
            SYNTHESIS_QUALIFIED_SOURCES
                .with(|slot| {
                    slot.borrow()
                        .as_ref()?
                        .storage
                        .qualified_load_sources
                        .get(pointer)
                        .cloned()
                })
                .map(|source| (source, value_type))
        })
    };
    // The version the place's own read selects at `state`, read at the type
    // it is spelled at: an untyped nested load is spelled at its place's
    // declared type, object or function pointer, and that read must lower to
    // this load.
    let selects_at = |state: &ExecutionState, ty: ProgramType| {
        state
            .program_point()
            .ordinary_typed_version(pointer, ty)
            .as_ref()
            == Some(version)
    };
    // The plain read of the place at `state` is named at the newest point
    // after which nothing changed the cell; when that is this version, the
    // plain read lowers back to this load.
    let unchanged_at = |state: &ExecutionState| {
        // A symbolic typed Bool read uses its observation point, even
        // though its truth test reads a UInt8 carrier.
        !boolean
            && crate::kernel::LoadKind::of_type(value_type)
                .and_then(|kind| state.program_point().point_for_read(pointer, kind))
                .as_ref()
                == Some(version)
    };
    // A pointer place's plain read names the version
    // `ProgramPoint::place_read_version` gives at the type the place is
    // spelled at, the version lowering builds; otherwise only an exact read
    // of this point spells it.
    let pointer_place = value_type.is_pointer();
    let place_names = |state: &ExecutionState, ty: ProgramType| {
        state
            .program_point()
            .place_read_version(pointer, ty)
            .as_ref()
            == Some(version)
    };
    let exact_names = |state: &ExecutionState| {
        version.is_exact_read() && state.program_point().names_exact_read(version)
    };
    let expression = |state: &ExecutionState| {
        let (expression, ty) = place(state)?;
        if pointer_place {
            return if place_names(state, ty) {
                Some((expression, ty))
            } else if exact_names(state) {
                Some((SyntaxTerm::Exact(Box::new(expression)), ty))
            } else {
                None
            };
        }
        if unchanged_at(state) {
            return Some((expression, ty));
        }
        if untyped && !version.is_exact_read() && !selects_at(state, ty) {
            return None;
        }
        // The spelling depends on the load's read key, not on which selection
        // built it first: where the place's ordinary read at `state` is this
        // load, it is spelled plainly, and `exact` only where it is not.
        Some((
            if version.is_exact_read() && !selects_at(state, ty) {
                SyntaxTerm::Exact(Box::new(expression))
            } else {
                expression
            },
            ty,
        ))
    };
    let selects_version = |state: &ExecutionState| {
        let point = state.program_point();
        if pointer_place {
            return exact_names(state)
                || place(state).is_some_and(|(_, ty)| place_names(state, ty));
        }
        if unchanged_at(state) {
            true
        } else if version.is_exact_read() {
            point.names_exact_read(version)
        } else if untyped {
            // A nested load has no decoding of its own; a version selected
            // for either pointer category may be the one its place names.
            selects_at(state, value_type)
                || selects_at(
                    state,
                    ProgramType::FunctionPointer(crate::kernel::CallbackSignature::UNSPECIFIED),
                )
        } else {
            selects_at(state, value_type)
        }
    };
    // A by-value struct parameter's input object is read only at entry, as
    // `old(p.f)`: after the body binds its own copy, the bare name `p` names
    // the copy, whichever object the current state's locals hold.
    if let Some((field, ty)) =
        by_value_parameter_input_field(pointer, value_type, parameter_binding)
        && let Some(entry) = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())
        && (unchanged_at(&entry) || selects_at(&entry, ty))
    {
        return Some((SyntaxTerm::Old(Box::new(field)), ty));
    }
    if selects_version(state) {
        return expression(state);
    }
    if let Some(entry) = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())
        && selects_version(&entry)
    {
        let (expression, ty) = expression(&entry)?;
        return Some((SyntaxTerm::Old(Box::new(expression)), ty));
    }
    // A checked read of a caller's cell the path leaves unchanged reads it at
    // the function-entry version (`ProgramPoint::entry_integer_version`): it
    // is that cell's entry value, spelled at the entry state.
    if !boolean
        && !version.is_exact_read()
        && let Some(kind) = crate::kernel::LoadKind::of_type(value_type)
        && state
            .program_point()
            .entry_integer_version(pointer, kind)
            .as_ref()
            == Some(version)
        && let Some(entry) = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())
    {
        let (expression, ty) = place(&entry)?;
        return Some((SyntaxTerm::Old(Box::new(expression)), ty));
    }
    use crate::surface::proof::raise_lower_audit::note_reason;
    // Spelling the place can raise nested reads, which consult the recorded
    // points again; release the borrow before spelling.
    let (selector, recorded) = SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let points = slot.borrow();
        let points = points.as_ref()?;
        let Some(selector) = points.point_name(version.read_version_id()?) else {
            note_reason(|| "point read: its version point has no name".to_string());
            return None;
        };
        let Some(recorded) = points.get_exact(selector) else {
            note_reason(|| "point read: its named point has no recorded state".to_string());
            return None;
        };
        Some((selector.clone(), recorded.clone()))
    })?;
    let recorded = &recorded;
    let selector = &selector;
    {
        if !selects_version(recorded) {
            note_reason(|| {
                "point read: the recorded state at its point selects another version".to_string()
            });
            return None;
        }
        let Some((expression, ty)) = expression(recorded) else {
            note_reason(|| "point read: no place spells its cell at its point".to_string());
            return None;
        };
        Some((
            SyntaxTerm::At {
                selector: selector.clone(),
                expression: Box::new(expression),
            },
            ty,
        ))
    }
}

fn scalar_read_in_state(read: &OldMachineTerm, state: &ExecutionState) -> Option<OldMachineTerm> {
    let (_, pointer, kind) = crate::kernel::MachineOperandView::Old(read).written_read_parts()?;
    // The place at this state must lower back to the retained read.
    let selected =
        crate::kernel::canonical_form_of_load_at(&state.program_point(), pointer.clone(), kind);
    (selected == *read).then(|| read.clone())
}

// Unsigned division and remainder use the usual C conversion of both
// operands when either operand is uint32. Keep an explicit state outside
// the cast so reconstruction never silently changes which memory is read.
fn synthesize_uint32_operand(expression: SyntaxTerm) -> Option<SyntaxTerm> {
    synthesize_observation_operand(expression, ProgramType::UInt32)
}

/// `expression` converted to `int32`, inside its program point selector: the
/// signed counterpart of [`synthesize_uint32_operand`].
fn synthesize_int32_operand(expression: SyntaxTerm) -> Option<SyntaxTerm> {
    synthesize_observation_operand(expression, ProgramType::Int32)
}

fn variable_spells_uint64(
    variable: Variable,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> bool {
    let term = OldMachineTerm::var(variable);
    if let Some(name) = state.locals().names_holding_integer(&term).next() {
        return state
            .locals()
            .get(name)
            .is_some_and(|value| value.program_type() == ProgramType::UInt64);
    }
    describe_parameter_bitvector(&term, parameter_binding).is_some_and(|name| {
        parameter_binding.parameters.iter().any(|parameter| {
            parameter.name() == name
                && parameter.interface_type().to_kernel_type() == ProgramType::UInt64
        })
    })
}

/// Whether [`synthesize_surface_bitvector`] spells `term` as a `uint32`
/// expression: by the name of a `uint32` local or parameter, or as
/// arithmetic the usual conversions make `uint32` because one operand is.
/// It follows that function's choice of name, so it reads one local or
/// parameter per name in the term.
fn bitvector_spells_uint32(
    term: &OldMachineTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> bool {
    if let Some(variable) = term.written_variable()
        && bound_variables.contains_key(variable)
    {
        return false;
    }
    if term.as_const().is_some() {
        return false;
    }
    if let Some(name) = state.locals().names_holding_integer(term).next() {
        return state
            .locals()
            .get(name)
            .is_some_and(|value| value.program_type() == ProgramType::UInt32);
    }
    if let Some(name) = describe_parameter_bitvector(term, parameter_binding) {
        return parameter_binding.parameters.iter().any(|parameter| {
            parameter.name() == name && parameter.interface_type() == InterfaceType::UInt32
        });
    }
    let either = |left: &OldMachineTerm, right: &OldMachineTerm| {
        bitvector_spells_uint32(left, parameter_binding, state, bound_variables)
            || bitvector_spells_uint32(right, parameter_binding, state, bound_variables)
    };
    match term {
        binary_term!(Int32, Add, left, right)
        | binary_term!(Int32, Subtract, left, right)
        | binary_term!(Int32, Multiply, left, right)
        | binary_term!(Int32, Divide, left, right)
        | binary_term!(Int32, Remainder, left, right) => either(left, right),
        binary_term!(UInt32, Divide, ..) | binary_term!(UInt32, Remainder, ..) => true,
        // A conversion to `uint32`, spelled `x as uint32`.
        OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            to: MachineIntegerType::UInt32,
            ..
        } => true,
        _ => false,
    }
}

/// A population's count at function entry, which the kernel holds as an
/// opaque symbol, is spelled `old(count(R(anchor, _, ...)))`; one a lock
/// acquired is spelled `at(<the lock's region>.exit, count(...))`. A fact the
/// kernel records about it, such as the bound a consumed member places on
/// it, then has a source spelling and can be cited.
fn synthesize_population_entry_count(
    term: &OldMachineTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    let variable = term.written_variable()?;
    let population = state.population_with_entry_count(*variable)?;
    let Some([crate::kernel::ResourceFieldValue::Program(ProgramValue::Pointer(anchor))]) =
        (population.arguments()).fixed_values::<1>()
    else {
        return None;
    };
    let anchor = synthesize_surface_pointer_expression(
        anchor.address(),
        parameter_binding,
        state,
        &BTreeMap::new(),
    )?;
    let wildcards = population.population_arity().map_or(0, |arity| arity - 1);
    let arguments = std::iter::once(anchor)
        .chain(std::iter::repeat_n(SyntaxTerm::ResourceWildcard, wildcards))
        .collect();
    let count = SyntaxTerm::ResourceCount(Box::new(ResourceClause::Declared {
        type_schema: None,
        resource_type_arguments: Vec::new(),
        resource_arguments: Vec::new(),
        access: ResourceAccessMode::Own,
        kind: ResourceKind::Token,
        name: population.family().to_string(),
        arguments,
        parameter_types: Vec::new(),
    }));
    // A total a lock acquired is the count once the lock returns, where its
    // control holds the population's authority: the exit of the region the
    // lock started at.
    if let Some(point) = state.population_count_acquired_point(*variable) {
        return SYNTHESIS_RECORDED_POINTS.with(|slot| {
            Some(SyntaxTerm::At {
                selector: slot
                    .borrow()
                    .as_ref()?
                    .acquired_total_point(*variable, point)?,
                expression: Box::new(count),
            })
        });
    }
    Some(SyntaxTerm::Old(Box::new(count)))
}

fn synthesize_call_capture(
    state: &ExecutionState,
    name: &crate::kernel::BindingName,
) -> Option<SyntaxTerm> {
    if !name
        .local_id()
        .is_some_and(crate::kernel::LocalBindingId::is_temporary)
    {
        return None;
    }
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let slot = slot.borrow();
        let points = slot.as_ref()?;
        let value = state.locals().get(name)?;
        points
            .call_capture_expression(name, value, None)
            .or_else(|| {
                let selector = points.point_name(state.program_point_id()?)?;
                points.call_capture_expression(name, value, Some(selector))
            })
    })
}

fn synthesize_named_integer_local<'a>(
    state: &ExecutionState,
    mut holders: impl Iterator<Item = &'a crate::kernel::BindingName>,
) -> Option<SyntaxTerm> {
    if let Some(name) = holders
        .next()
        .filter(|name| has_surface_iterator_binding(name))
    {
        if name
            .local_id()
            .is_some_and(crate::kernel::LocalBindingId::is_temporary)
        {
            return synthesize_call_capture(state, name);
        }
        return Some(if crate::surface::is_click_value_name(name) {
            SyntaxTerm::ProgramBinding(name.to_string())
        } else {
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(surface_local_name(name)))
        });
    }
    None
}

/// A retained word read carries its interpretation. Spell that exact typed
/// load, at the same selected state, instead of a signed load followed by
/// an unsigned cast (which introduces a different observation node).
fn synthesize_typed_word_read(
    memory: &crate::kernel::ProgramPoint,
    pointer: &Address,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    if memory.read_version_id().is_some() {
        return synthesize_point_read(
            memory,
            pointer,
            value_type,
            parameter_binding,
            state,
            bound_variables,
        );
    }
    let read = crate::kernel::canonical_form_of_load_at(
        memory,
        pointer.clone(),
        crate::kernel::LoadKind::of_type(value_type)?,
    );
    let at_state = |load: &OldMachineTerm, state: &ExecutionState| {
        let (_, pointer, _) = MachineOperandView::Old(load).written_read_parts()?;
        let address = synthesize_surface_pointer_expression(
            pointer,
            parameter_binding,
            state,
            bound_variables,
        );
        let Some(address) = address else {
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                let variant = |text: String| {
                    text.split(|c: char| !c.is_alphanumeric())
                        .next()
                        .unwrap_or("")
                        .to_string()
                };
                format!(
                    "cell address unspelled: base {}, offset {}",
                    variant(format!("{:?}", pointer.base)),
                    variant(format!("{:?}", pointer.offset))
                )
            });
            return None;
        };
        Some(synthesize_memory_load(address, value_type))
    };
    if let Some(load) = scalar_read_in_state(&read, state) {
        return at_state(&load, state);
    }
    if let Some(entry) = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())
        && let Some(load) = scalar_read_in_state(&read, &entry)
    {
        return Some(SyntaxTerm::Old(Box::new(at_state(&load, &entry)?)));
    }
    let (selector, recorded, load) = recorded_point_of_load(&read)?;
    Some(SyntaxTerm::At {
        selector,
        expression: Box::new(at_state(&load, &recorded)?),
    })
}

fn synthesize_retained_sequence_element(
    value: &crate::kernel::RetainedProgramValue,
    parameters: ParameterBinding<'_>,
    state: &ExecutionState,
    bound: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    if !matches!(
        value.program_type(),
        ProgramType::Int32 | ProgramType::UInt64
    ) {
        return None;
    }
    match value.producer_root() {
        Some(root) => raise_kernel_term(&root, parameters, state, bound),
        None => synthesize_surface_sequence_element(value.old_form(), parameters, state, bound),
    }
}

fn synthesize_surface_sequence_element(
    value: &ProgramValue,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    match value {
        ProgramValue::Int32(_) | ProgramValue::UInt64(_) => {
            let (_, word) = value.written_integer_operand()?;
            raise_written_word(word, parameter_binding, state, bound)
        }
        _ => None,
    }
}

fn synthesize_surface_sequence(
    value: &crate::kernel::SequenceTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let _frame = SurfaceSynthesisFrame::enter("sequence")?;
    Some(match value.node.as_ref() {
        crate::kernel::SequenceTermNode::Literal(values) => SyntaxTerm::SequenceLiteral(
            (0..values.len())
                .map(|index| match values.retained_element(index) {
                    Some(value) => {
                        synthesize_retained_sequence_element(value, parameter_binding, state, bound)
                    }
                    None => synthesize_surface_sequence_element(
                        values.get(index)?,
                        parameter_binding,
                        state,
                        bound,
                    ),
                })
                .collect::<Option<Vec<_>>>()?,
        ),
        crate::kernel::SequenceTermNode::Concat(left, right) => SyntaxTerm::SequenceConcat(
            Box::new(synthesize_surface_sequence(
                left,
                parameter_binding,
                state,
                bound,
            )?),
            Box::new(synthesize_surface_sequence(
                right,
                parameter_binding,
                state,
                bound,
            )?),
        ),
    })
}

fn synthesize_surface_bitvector(
    term: &OldMachineTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    crate::surface::proof::raise_lower_audit::spelling(
        || crate::surface::proof::raise_lower_audit::term_head("machine", &term),
        || synthesize_surface_bitvector_unaudited(term, parameter_binding, state, bound_variables),
    )
}

fn synthesize_surface_bitvector_unaudited(
    term: &OldMachineTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let _frame = SurfaceSynthesisFrame::enter("bitvector")?;
    let bitvector_frame = SurfaceBitvectorFrame::enter();
    if bitvector_frame.is_outermost() && bitvector_term_exceeds_depth_limit(term) {
        record_surface_synthesis_exhaustion("bitvector");
        return None;
    }
    if let Some(variable) = term.written_variable()
        && let Some(name) =
            folds::binder_name(false, *variable).or_else(|| bound_variables.get(variable).cloned())
    {
        return Some(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            (name.clone()).into(),
        )));
    }
    if matches!(
        term.written_literal_bits(),
        Some((crate::kernel::MachineIntegerType::Int32, _))
    ) {
        return Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
            ProgramValue::Int32(term.clone()),
        )));
    }
    // A `uint32` constant keeps its format, so an operator over it spells
    // and lowers back at `uint32`.
    if matches!(
        term.written_literal_bits(),
        Some((crate::kernel::MachineIntegerType::UInt32, _))
    ) {
        return Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
            ProgramValue::UInt32(term.clone()),
        )));
    }
    if let Some(named) =
        synthesize_named_integer_local(state, state.locals().names_holding_integer(term))
    {
        return Some(named);
    }
    // The term is the value a parameter was passed. No local holds it now, or
    // the search above would have named it, so if that parameter is a local
    // of this state it has been reassigned, and its bare name means the new
    // value; the passed value is the parameter read at function entry.
    // Naming it by the bare name printed `n <= n` for the invariant
    // `n <= at(loop.entry, n)` in a loop that counts `n` down, which lowers
    // to a different proposition, and `both` then refused to split a bundle
    // whose text did not match its goal.
    if let Some(name) = describe_parameter_bitvector(term, parameter_binding) {
        let reassigned = state.locals().get(&name).is_some();
        return Some(if reassigned {
            SyntaxTerm::At {
                selector: ProgramPointSelector::ProgramPoint(ProgramPointRef {
                    region: CodeRegionRef::Function,
                    kind: ProgramPointKind::Entry,
                }),
                expression: Box::new(if crate::surface::is_click_value_name(&name) {
                    SyntaxTerm::ProgramBinding(name)
                } else {
                    SyntaxTerm::ProgramExpression(ProgramExpression::Variable((name).into()))
                }),
            }
        } else if crate::surface::is_click_value_name(&name) {
            SyntaxTerm::ProgramBinding(name)
        } else {
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable((name).into()))
        });
    }
    if let Some(variable) = term.written_variable()
        && let Some(name) = proof_binder_name(*variable)
    {
        return Some(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            (name).into(),
        )));
    }
    if let Some(region) = SYNTHESIS_RECORDED_POINTS.with(|points| {
        points
            .borrow()
            .as_ref()?
            .read_event_naming_scalar(crate::kernel::MachineOperandView::Old(term))
    }) {
        return Some(SyntaxTerm::RegionResult(region));
    }
    if let Some(result) = state_call_result(state, |value| value.matches_written_integer(term)) {
        return Some(result);
    }
    if let Some(region) = SYNTHESIS_RECORDED_POINTS.with(|slot| {
        slot.borrow()
            .as_ref()?
            .call_result_naming_integer(crate::kernel::MachineOperandView::Old(term))
    }) {
        return Some(SyntaxTerm::RegionResult(region));
    }
    if let Some(field) = synthesize_local_aggregate_field(term, state) {
        return Some(field);
    }
    if let Some(field) = synthesize_local_struct_pointer_field(term, parameter_binding, state) {
        return Some(field);
    }
    if let Some(retained_state) = synthesize_state_local(term) {
        return Some(retained_state);
    }
    if let Some(recorded) = synthesize_recorded_local(term) {
        return Some(recorded);
    }
    if let Some(recorded) = synthesize_recorded_cell_value(term, parameter_binding, bound_variables)
    {
        return Some(recorded);
    }
    if let Some(count) = synthesize_population_entry_count(term, parameter_binding, state) {
        return Some(count);
    }
    let binary = |left: &OldMachineTerm, right: &OldMachineTerm| {
        Some((
            Box::new(synthesize_surface_bitvector(
                left,
                parameter_binding,
                state,
                bound_variables,
            )?),
            Box::new(synthesize_surface_bitvector(
                right,
                parameter_binding,
                state,
                bound_variables,
            )?),
        ))
    };
    match term {
        OldMachineTerm::SharedLeaf(_) => {
            unreachable!("a pthread handle must have a source value name at its introduction")
        }
        // A slice application's count raises as `f(x).len()` with the Surface
        // slice type, never as an integer application of `f`.
        OldMachineTerm::PureApplicationCount(_) => {
            slices::raise_slice_count(term, parameter_binding, state, bound_variables)
        }
        // The 32-bit widening of a narrow value is written as the
        // conversion it is (`c as int32`, `c as uint32`).
        OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            value,
            from: source,
            to: destination,
        } if crate::kernel::is_narrow_widening32(*source, *destination) => {
            let operand =
                synthesize_surface_bitvector(value, parameter_binding, state, bound_variables)?;
            if *destination == MachineIntegerType::UInt32 {
                synthesize_uint32_operand(operand)
            } else {
                synthesize_int32_operand(operand)
            }
        }
        OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            value,
            to: destination,
            ..
        } => {
            let operand =
                synthesize_surface_bitvector(value, parameter_binding, state, bound_variables)?;
            Some(crate::surface::lowering::click_cast_term(
                operand,
                destination.program_type(),
                false,
                false,
            ))
        }
        OldMachineTerm::BoolCast { to, value } => {
            // synthesize_surface_bool uses the uint8 carrier to name an
            // unbound Bool variable. Naming above exhausted that route;
            // do not recurse back into the same unnamed variable.
            if *to == MachineIntegerType::UInt8
                && value
                    .operand_view()
                    .variable()
                    .is_some_and(|variable| !bound_variables.contains_key(variable))
            {
                return None;
            }
            let operand = value.kernel_operand();
            let term = crate::kernel::KernelTerm::bool_cast(*to, operand).ok()?;
            raise_kernel_term(&term, parameter_binding, state, bound_variables)
        }

        OldMachineTerm::RetainedLiteral(_) => {
            use MachineIntegerType as M;
            let (format, _) = term.written_literal_bits()?;
            let value = match format {
                M::Int64 => ProgramValue::Int64(term.clone()),
                M::UInt64 => format.value_from_term(term.clone())?,
                M::Int128 => ProgramValue::Int128(term.clone()),
                M::UInt128 => ProgramValue::UInt128(term.clone()),
                M::Int32 | M::UInt32 => unreachable!("constants returned above"),
                M::Int8 | M::UInt8 | M::Int16 | M::UInt16 => return None,
            };
            Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                value,
            )))
        }
        binary_term!(Bits32, Add, left, right) => {
            let (left, right) = binary(left, right)?;
            Some(SyntaxTerm::Add(left, right))
        }
        binary_term!(Bits32, Subtract, left, right) => {
            let (left, right) = binary(left, right)?;
            Some(SyntaxTerm::Subtract(left, right))
        }
        binary_term!(Bits32, Multiply, left, right) => {
            let (left, right) = binary(left, right)?;
            Some(SyntaxTerm::Multiply(left, right))
        }
        binary_term!(Int32, Divide, left, right) => {
            let (left, right) = binary(left, right)?;
            Some(SyntaxTerm::Divide(left, right))
        }
        binary_term!(UInt32, Divide, left, right) => {
            let (left, right) = binary(left, right)?;
            Some(SyntaxTerm::Divide(
                left,
                Box::new(synthesize_uint32_operand(*right)?),
            ))
        }
        binary_term!(Int32, Remainder, left, right) => {
            let (left, right) = binary(left, right)?;
            Some(SyntaxTerm::Remainder(left, right))
        }
        binary_term!(UInt32, Remainder, left, right) => {
            let (left, right) = binary(left, right)?;
            Some(SyntaxTerm::Remainder(
                left,
                Box::new(synthesize_uint32_operand(*right)?),
            ))
        }
        binary_term!(Bits32, ShiftLeft, left, right) => {
            let (left, right) = binary(left, right)?;
            Some(SyntaxTerm::ShiftLeft(left, right))
        }
        binary_term!(Int32, ShiftRight, left, right) => {
            let (left, right) = binary(left, right)?;
            Some(SyntaxTerm::ShiftRight(left, right))
        }
        binary_term!(UInt32, ShiftRight, left, right) => {
            let (left, right) = binary(left, right)?;
            Some(SyntaxTerm::ShiftRight(left, right))
        }
        binary_term!(Bits32, BitwiseAnd, left, right) => {
            let (left, right) = binary(left, right)?;
            Some(SyntaxTerm::BitwiseAnd(left, right))
        }
        binary_term!(Bits32, BitwiseOr, left, right) => {
            let (left, right) = binary(left, right)?;
            Some(SyntaxTerm::BitwiseOr(left, right))
        }
        binary_term!(Bits32, BitwiseXor, left, right) => {
            let (left, right) = binary(left, right)?;
            Some(SyntaxTerm::BitwiseXor(left, right))
        }
        crate::kernel::OldMachineTerm::RetainedUnary(unary)
            if unary.parts().0.format().bits() == 32 =>
        {
            let value = unary.written_child();
            Some(SyntaxTerm::BitwiseNot(Box::new(
                synthesize_surface_bitvector(value, parameter_binding, state, bound_variables)?,
            )))
        }
        // Floating-point operation terms are not integer surface fragments;
        // callers that need them retain the original C expression instead.
        OldMachineTerm::FloatArithmetic(_) => None,
        OldMachineTerm::IntegerAddress(pointer, _) => {
            // `p as uint64`. The pointer may have only a Surface spelling,
            // such as a call's `region(N).result`; then the cast wraps it.
            let cast = |expression| ProgramExpression::Cast {
                expression: Box::new(expression),
                target_type: ProgramType::UInt64,
                integer_mode: crate::kernel::IntegerCastMode::Standard,
                pointee_struct: None,
                pointee_struct_size: None,
                pointee_volatile: false,
                pointee_constant: false,
                explicit_qualification: false,
            };
            Some(
                match synthesize_surface_pointer_expression(
                    pointer,
                    parameter_binding,
                    state,
                    bound_variables,
                )? {
                    SyntaxTerm::ProgramExpression(pointer) => {
                        SyntaxTerm::ProgramExpression(cast(pointer))
                    }
                    operand => SyntaxTerm::CUnary {
                        operand: Box::new(operand),
                        lowered: cast(ProgramExpression::value(int32(0))),
                    },
                },
            )
        }
        OldMachineTerm::MemoryLoad(memory, kernel_pointer, kind) => {
            // A slice's count raises as `s.len()` of the slice read, never as
            // a typed read of one of the cell's words.
            if *kind == crate::kernel::LoadKind::SliceCount {
                return slices::raise_slice_count(term, parameter_binding, state, bound_variables);
            }
            if memory.read_version_id().is_some() {
                let value_type = versioned_read_type(kernel_pointer, *kind)?;
                return synthesize_point_read(
                    memory,
                    kernel_pointer,
                    value_type,
                    parameter_binding,
                    state,
                    bound_variables,
                );
            }
            let read = crate::kernel::canonical_form_of_load_at(
                memory,
                kernel_pointer.as_ref().clone(),
                *kind,
            );
            let old = SYNTHESIS_ENTRY_STATE
                .with(|slot| slot.borrow().clone())
                .and_then(|entry| {
                    if synthesis_states_share_program_point(&entry, state) {
                        return None;
                    }
                    let load = scalar_read_in_state(&read, &entry)?;
                    if scalar_read_in_state(&read, state).is_some() {
                        return None;
                    }
                    Some(SyntaxTerm::Old(Box::new(synthesize_surface_bitvector(
                        &load,
                        parameter_binding,
                        &entry,
                        bound_variables,
                    )?)))
                });
            if old.is_some() {
                return old;
            }
            if scalar_read_in_state(&read, state).is_none() {
                return synthesize_read_at_recorded_point(
                    &read,
                    parameter_binding,
                    bound_variables,
                );
            }
            // Address-only names are valid only after selecting this read's
            // epoch. A qualified object or owned field names current memory
            // unless the entry/recorded route above supplies Old or At.
            if *kind == crate::kernel::LoadKind::Int32
                && let Some(field) =
                    synthesize_owned_field_at_address(kernel_pointer, ProgramType::Int32, state)
            {
                return Some(field);
            }

            if *kind == crate::kernel::LoadKind::Int32
                && let Some(field) = synthesize_owned_pointer_field(kernel_pointer, state)
            {
                return Some(SyntaxTerm::Index(
                    Box::new(field),
                    Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                        int32(0),
                    ))),
                ));
            }

            if let Some(source) = SYNTHESIS_QUALIFIED_SOURCES.with(|slot| {
                slot.borrow()
                    .as_ref()?
                    .storage
                    .qualified_load_sources
                    .get(kernel_pointer.as_ref())
                    .cloned()
            }) {
                return Some(source);
            }
            // A 64-bit read must not fall back to the legacy int32 `load`.
            // Prefer the actual field type; otherwise retain a typed read at
            // the spelled address. The case-split caller checks the spelling
            // against the selected kernel condition before using it.
            if *kind == crate::kernel::LoadKind::Bits64 {
                for value_type in [ProgramType::Int64, ProgramType::UInt64] {
                    if let Some(field) =
                        synthesize_owned_field_at_address(kernel_pointer, value_type, state)
                            .or_else(|| {
                                synthesize_struct_field_load(
                                    kernel_pointer,
                                    value_type,
                                    parameter_binding,
                                    state,
                                )
                            })
                    {
                        return Some(field);
                    }
                }
                if let Some(indexed) = synthesize_local_indexed_load(
                    kernel_pointer,
                    *kind,
                    None,
                    parameter_binding,
                    state,
                    bound_variables,
                ) {
                    return Some(indexed);
                }
                let value_type = parameter_binding
                    .parameters
                    .iter()
                    .zip(parameter_binding.arguments)
                    .find_map(|(parameter, argument)| {
                        let base = argument.pointer_literal()?;
                        let element_type =
                            parameter.interface_type().pointee_type()?.to_kernel_type();
                        if !matches!(element_type, ProgramType::Int64 | ProgramType::UInt64) {
                            return None;
                        }
                        kernel_pointer.element_index_from_base_with_width(base, 8)?;
                        Some(element_type)
                    })
                    .unwrap_or(ProgramType::Int64);
                let pointer = synthesize_surface_pointer(
                    kernel_pointer,
                    parameter_binding,
                    state,
                    bound_variables,
                )?;
                return Some(SyntaxTerm::ProgramExpression(
                    ProgramExpression::TypedLoad {
                        pointer: Box::new(pointer),
                        value_type,
                        volatile: false,
                        pointee_constant: false,
                        access_class: None,
                        source: Default::default(),
                    },
                ));
            }
            // Globals and function-static scalars have internal slot names
            // that need not be legal source tokens. Use the declaration's
            // spelling, just as the array-element route below does.
            if let Some(name) = SYNTHESIS_STRUCT_OWNERS.with(|slot| {
                let owners = slot.borrow();
                let (name, ty) = owners.as_ref()?.storage_scalars.get(kernel_pointer)?;
                (crate::kernel::LoadKind::of_type(*ty) == Some(*kind)).then(|| name.clone())
            }) {
                return Some(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    name,
                )));
            }
            if let Some(name) = state.locals().name_for_slot(kernel_pointer)
                && state.locals().scalar_object_type(name).is_some_and(|ty| {
                    ty.pointee_type().is_none()
                        && crate::kernel::LoadKind::of_type(ty) == Some(*kind)
                })
            {
                Some(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    name.clone(),
                )))
            } else if let Some(field) = synthesize_struct_field_load(
                kernel_pointer,
                ProgramType::Int32,
                parameter_binding,
                state,
            ) {
                Some(field)
            } else if let Some(indexed_field) = synthesize_parameter_field_indexed_int32_load(
                kernel_pointer,
                parameter_binding,
                state,
                bound_variables,
            ) {
                Some(indexed_field)
            } else if let Some(element) = synthesize_static_storage_array_element_load(
                kernel_pointer,
                parameter_binding,
                state,
                bound_variables,
            ) {
                Some(element)
            } else if let Some(indexed_local) = synthesize_local_indexed_load(
                kernel_pointer,
                *kind,
                None,
                parameter_binding,
                state,
                bound_variables,
            ) {
                Some(indexed_local)
            } else {
                let value_type = parameter_binding
                    .parameters
                    .iter()
                    .zip(parameter_binding.arguments)
                    .find_map(|(parameter, argument)| {
                        let base = argument.pointer_literal()?;
                        // A slice parameter reads its element type through
                        // its data pointer, `bytes.as_ptr()`.
                        let element_type = match parameter.interface_type() {
                            crate::languages::interface::InterfaceType::Slice(element)
                                if base.is_wide() =>
                            {
                                element.thin_pointer_type().pointee_type()?
                            }
                            interface => interface.pointee_type()?.to_kernel_type(),
                        };
                        kernel_pointer
                            .element_index_from_base_with_width(base, element_type.byte_width())?;
                        Some(element_type)
                    });
                // A read through a pointer a pure function returns is a typed
                // read through that call, at the load's own width.
                if matches!(
                    &kernel_pointer.base,
                    AddressBase::PureFunctionApplication(application)
                        if !application.name().starts_with('$')
                ) {
                    let pointer = synthesize_surface_pointer_expression(
                        kernel_pointer,
                        parameter_binding,
                        state,
                        bound_variables,
                    )?;
                    return Some(synthesize_memory_load(pointer, kind.scalar_read_type()?));
                }
                let pointer = synthesize_surface_pointer(
                    kernel_pointer,
                    parameter_binding,
                    state,
                    bound_variables,
                );
                // A read through a pointer a call returned, at or displaced
                // from the result, is a typed read through that call's
                // result, when it reads exactly the memory being spelled.
                let Some(pointer) = pointer else {
                    // A caller's argument is not the call's: a call that
                    // returns its argument names an address it did not make.
                    if kernel_pointer.base == AddressBase::ExternalArgument {
                        return None;
                    }
                    let value_type = kind.scalar_read_type()?;
                    // The read's memory selects `old(..)`, `at(point, ..)` or
                    // the current state; the call's result names the pointer
                    // in that state.
                    return synthesize_at_read_origin(memory, state, |selected| {
                        Some(synthesize_memory_load(
                            call_result_pointer_expression(
                                kernel_pointer,
                                parameter_binding,
                                selected,
                                bound_variables,
                            )?,
                            value_type,
                        ))
                    });
                };
                // An unsigned byte read is spelled as one whatever the
                // pointer's own element type: through a signed plain `char`
                // pointer it is the byte's one name, not the pointer's read.
                // When no pointee type was recovered, the pointer's spelling
                // must not choose the access width. A word read states its
                // own type, including through byte-addressed struct fields.
                let typed_word = value_type.is_none() && *kind == crate::kernel::LoadKind::Int32;
                // Unless the pointer is known to point at `uint8`, a byte read
                // is spelled through an explicit byte view,
                // `*(&dst[i] as (uint8 *))`: a bare `*` reads the pointer's
                // own element type (`int8` through a plain `char *`), and the
                // printed `*` drops a typed load's type.
                let byte_view = *kind == crate::kernel::LoadKind::UInt8
                    && value_type != Some(ProgramType::UInt8);
                let value_type = if *kind == crate::kernel::LoadKind::UInt8 {
                    Some(ProgramType::UInt8)
                } else if typed_word {
                    Some(ProgramType::Int32)
                } else {
                    value_type
                };
                let load = match value_type {
                    _ if byte_view => ProgramExpression::Load(Box::new(ProgramExpression::Cast {
                        expression: Box::new(pointer.clone()),
                        target_type: ProgramType::UInt8Pointer,
                        integer_mode: crate::kernel::IntegerCastMode::Standard,
                        pointee_struct: None,
                        pointee_struct_size: None,
                        pointee_volatile: false,
                        pointee_constant: false,
                        explicit_qualification: false,
                    })),
                    Some(value_type) if value_type == ProgramType::UInt8 || typed_word => {
                        ProgramExpression::TypedLoad {
                            pointer: Box::new(pointer.clone()),
                            value_type,
                            volatile: false,
                            pointee_constant: false,
                            access_class: None,
                            source: Default::default(),
                        }
                    }
                    _ => ProgramExpression::Load(Box::new(pointer.clone())),
                };
                // `synthesize_surface_pointer` names a program parameter or
                // local, never the contract result, so a pointer named like
                // a Click value is read through `program::name`.
                Some(match program_operand(pointer) {
                    operand @ SyntaxTerm::ProgramBinding(_) => SyntaxTerm::CUnary {
                        operand: Box::new(operand),
                        lowered: load,
                    },
                    _ => SyntaxTerm::ProgramExpression(load),
                })
            }
        }
        // A load variable names one cell of one memory version. It denotes
        // the source load of that cell from any state whose memory
        // lies in the same epoch; the kernel's own naming law decides that,
        // so the spelling lowers back to exactly this variable there.
        OldMachineTerm::RetainedVariable(variable) => {
            let variable = variable.variable();
            // A slice's count raises as `s.len()` from the name of its slice,
            // never as a variable of its own.
            if variable.counted_slice().is_some() {
                return slices::raise_slice_count(term, parameter_binding, state, bound_variables);
            }
            // A recorded load already supplies the address to inspect. Avoid
            // searching unrelated locals when ordinary certificates name it.
            if let Some((_, pointer)) = crate::kernel::registered_load_for_variable(variable)
                && let Some(name) =
                    state.local_name_holding_bitvector_variable_at(*variable, &pointer)
            {
                return Some(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    name.clone(),
                )));
            }
            // A memory-resident scalar local holding exactly this variable
            // reads as its own name here. Looking for aliases is a bounded
            // smart search; a simple certificate never scans unrelated slots.
            if crate::instrumentation::smart_tactic_active()
                && !STRUCTURAL_GOAL_SYNTHESIS.with(|slot| slot.get())
                && let Some(name) = state.local_name_holding_bitvector_variable(*variable)
            {
                return Some(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    name.clone(),
                )));
            }
            if let Some(load) = registered_load_in_state(variable, state) {
                return synthesize_surface_bitvector(
                    &load,
                    parameter_binding,
                    state,
                    bound_variables,
                );
            }
            if let Some(field) = synthesize_scalar_model_field(*variable, state) {
                return Some(field);
            }
            SYNTHESIS_ENTRY_STATE
                .with(|slot| {
                    let slot = slot.borrow();
                    let entry = slot.as_ref()?;
                    let load = registered_load_in_state(variable, entry)?;
                    Some(SyntaxTerm::Old(Box::new(synthesize_surface_bitvector(
                        &load,
                        parameter_binding,
                        entry,
                        bound_variables,
                    )?)))
                })
                .or_else(|| {
                    synthesize_load_at_recorded_point(variable, parameter_binding, bound_variables)
                })
        }
        word if let Some((
            format @ (MachineIntegerType::Int64 | MachineIntegerType::UInt64),
            _,
        )) = word.written_literal_bits() =>
        {
            Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                format.value_from_term(word.clone())?,
            )))
        }
        cast_term!(Int64From32, value)
        | cast_term!(Int64FromUInt32, value)
        | cast_term!(UInt64From32, value)
        | cast_term!(UInt64FromInt32, value)
        | cast_term!(UInt64FromInt64, value) => {
            let mut operand =
                synthesize_surface_bitvector(value, parameter_binding, state, bound_variables)?;
            // Widening interprets the source word's signedness. Its name
            // alone may have a different type (e.g. zero-extending int32 x
            // after `x as uint32`). Preserve that interpretation explicitly.
            if !matches!(term, cast_term!(UInt64FromInt64, _)) {
                let unsigned_source = matches!(
                    term,
                    cast_term!(Int64FromUInt32, _) | cast_term!(UInt64From32, _)
                );
                if unsigned_source {
                    operand = synthesize_uint32_operand(operand)?;
                } else {
                    operand = synthesize_int32_operand(operand)?;
                }
            }
            Some(crate::surface::lowering::click_cast_term(
                operand,
                if matches!(
                    term,
                    cast_term!(Int64From32, _) | cast_term!(Int64FromUInt32, _)
                ) {
                    ProgramType::Int64
                } else {
                    ProgramType::UInt64
                },
                false,
                false,
            ))
        }
        cast_term!(UInt32From64, value) => Some(SyntaxTerm::CUnary {
            operand: Box::new(synthesize_surface_bitvector(
                value,
                parameter_binding,
                state,
                bound_variables,
            )?),
            lowered: ProgramExpression::Cast {
                expression: Box::new(ProgramExpression::value(int32(0))),
                target_type: ProgramType::UInt32,
                integer_mode: crate::kernel::IntegerCastMode::Standard,
                pointee_struct: None,
                pointee_struct_size: None,
                pointee_volatile: false,
                pointee_constant: false,
                explicit_qualification: false,
            },
        }),
        OldMachineTerm::RetainedBinary {
            op, left, right, ..
        } => {
            let (left, right) = binary(left, right)?;
            Some(match op {
                MachineBinaryOp::Add => SyntaxTerm::Add(left, right),
                MachineBinaryOp::Subtract => SyntaxTerm::Subtract(left, right),
                MachineBinaryOp::Multiply => SyntaxTerm::Multiply(left, right),
                MachineBinaryOp::Divide => SyntaxTerm::Divide(left, right),
                MachineBinaryOp::Remainder => SyntaxTerm::Remainder(left, right),
                MachineBinaryOp::ShiftLeft => SyntaxTerm::ShiftLeft(left, right),
                MachineBinaryOp::ShiftRight => SyntaxTerm::ShiftRight(left, right),
                MachineBinaryOp::BitwiseAnd => SyntaxTerm::BitwiseAnd(left, right),
                MachineBinaryOp::BitwiseOr => SyntaxTerm::BitwiseOr(left, right),
                MachineBinaryOp::BitwiseXor => SyntaxTerm::BitwiseXor(left, right),
            })
        }
        OldMachineTerm::RetainedUnary(unary) => Some(SyntaxTerm::BitwiseNot(Box::new(
            synthesize_surface_bitvector(
                unary.written_child(),
                parameter_binding,
                state,
                bound_variables,
            )?,
        ))),
        OldMachineTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            let arm = |term: &OldMachineTerm| {
                let expression =
                    synthesize_surface_bitvector(term, parameter_binding, state, bound_variables)?;
                if is_signed_variable_arithmetic32(term, &expression) {
                    synthesize_int32_operand(expression)
                } else {
                    Some(expression)
                }
            };
            Some(SyntaxTerm::If {
                condition: Box::new(synthesize_surface_proposition_with_bound_variables(
                    &Proposition::condition_is(condition.clone(), true),
                    parameter_binding,
                    state,
                    bound_variables,
                )?),
                then_branch: Box::new(arm(then_term)?),
                else_branch: Box::new(arm(else_term)?),
            })
        }
        OldMachineTerm::RangeFold { .. } => {
            folds::raise_machine_fold(term, parameter_binding, state, bound_variables)
        }
        OldMachineTerm::PureFunctionApplication { .. } => {
            raise_machine_word_call(term.into(), parameter_binding, state, bound_variables)
        }
        OldMachineTerm::ClickFunctionApplication {
            name,
            arguments: values,
        } => synthesize_surface_call(name, values, parameter_binding, state, bound_variables),
        OldMachineTerm::IntegerToMachine { value, destination } => {
            let operand = crate::kernel::KernelTermImport::default().integer(value);
            let term = crate::kernel::KernelTerm::integer_to_machine(*destination, operand).ok()?;
            raise_kernel_term(&term, parameter_binding, state, bound_variables)
        }
        OldMachineTerm::AlgebraicMatch { .. } => {
            matches::raise_machine_match(term, parameter_binding, state, bound_variables)
        }
    }
}

/// Restore explicit calls in invariant-body goals so their defining equations
/// can be opened by ordinary `unfold`. Array states are named only when
/// they are exactly the current or function-entry state; no frame search
/// or memory-content comparison is used to choose the spelling.
fn synthesize_surface_call<'a>(
    name: &str,
    values: impl IntoIterator<Item = &'a crate::kernel::PureFunctionArgument>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    synthesize_surface_call_with_inputs(
        name,
        values,
        crate::kernel::KernelTermImport::argument,
        parameter_binding,
        state,
        bound_variables,
    )
}

#[inline(never)]
fn synthesize_surface_call_with_inputs<T>(
    name: &str,
    values: impl IntoIterator<Item = T>,
    mut argument: impl FnMut(&mut crate::kernel::KernelTermImport, T) -> crate::kernel::KernelTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let _frame = SurfaceSynthesisFrame::enter("function-call")?;
    let mut importer = crate::kernel::KernelTermImport::default();
    let arguments = values
        .into_iter()
        .map(|value| {
            if !consume_surface_synthesis_work("function-argument") {
                return None;
            }
            raise_call_argument(
                &argument(&mut importer, value),
                parameter_binding,
                state,
                bound_variables,
            )
        })
        .collect::<Option<Vec<_>>>()?;
    Some(SyntaxTerm::Call {
        name: generic_instance_source_name(name).into(),
        arguments,
    })
}

/// Name the originating view when the argument retained a recorded point.
fn synthesize_at_program_point(
    point: &crate::kernel::ProgramPoint,
    state: &ExecutionState,
    raise: impl Fn(&ExecutionState) -> Option<SyntaxTerm>,
) -> Option<SyntaxTerm> {
    let matches = |state: &ExecutionState| state.program_point().names_read_view(point);
    if matches(state) {
        return raise(state);
    }
    if let Some(entry) = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())
        && matches(&entry)
    {
        return Some(SyntaxTerm::Old(Box::new(raise(&entry)?)));
    }
    let (selector, recorded) = SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let slot = slot.borrow();
        let points = slot.as_ref()?;
        let (selector, state) = points.point_naming_read(point)?;
        Some((selector.clone(), state.clone()))
    })?;
    Some(SyntaxTerm::At {
        selector,
        expression: Box::new(raise(&recorded)?),
    })
}

fn synthesize_at_read_origin(
    point: &crate::kernel::ProgramPoint,
    state: &ExecutionState,
    raise: impl Fn(&ExecutionState) -> Option<SyntaxTerm>,
) -> Option<SyntaxTerm> {
    if point.id().is_some() {
        synthesize_at_program_point(point, state, raise)
    } else {
        synthesize_at_memory(&point.seen_memory(), state, raise)
    }
}

/// A state-bearing argument selects its memory by identity. An intermediate
/// recorded state is as explicit as `old`; no timeline or frame search is
/// needed to recover that state's source selector.
fn synthesize_at_memory(
    memory: &crate::kernel::SharedMemory,
    state: &ExecutionState,
    raise: impl Fn(&ExecutionState) -> Option<SyntaxTerm>,
) -> Option<SyntaxTerm> {
    if *memory == crate::kernel::intern_memory_ref(state.memory()) {
        return raise(state);
    }
    if let Some(entry) = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())
        && *memory == crate::kernel::intern_memory_ref(entry.memory())
    {
        return Some(SyntaxTerm::Old(Box::new(raise(&entry)?)));
    }
    let (selector, recorded) = SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let slot = slot.borrow();
        let (selector, recorded) = slot.as_ref()?.point_reading_memory(memory)?;
        Some((selector.clone(), recorded.clone()))
    })?;
    Some(SyntaxTerm::At {
        selector,
        expression: Box::new(raise(&recorded)?),
    })
}

fn synthesize_legacy_call_argument(
    value: &crate::kernel::PureFunctionArgument,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    Some(match value {
        // As `raise_call_argument`: a proof name, the literal `0` for null,
        // or else the pointer itself.
        crate::kernel::PureFunctionArgument::Value(value @ ProgramValue::Pointer(pointer)) => {
            if let Some(name) = pointer_names::native_name(value) {
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.into()))
            } else if pointer.address() == &Address::null() {
                SyntaxTerm::IntegerLiteral("0".into())
            } else {
                synthesize_surface_value(value, parameter_binding, state)?
            }
        }
        crate::kernel::PureFunctionArgument::Value(ProgramValue::Bool(word)) => {
            synthesize_bool_word(word, parameter_binding, state, bound_variables)?
        }
        crate::kernel::PureFunctionArgument::Value(
            value @ (ProgramValue::Float32(_) | ProgramValue::Float64(_)),
        ) if crate::surface::diagnostics::exact_float_literal_spelling(value).is_some() => {
            SyntaxTerm::ProgramExpression(ProgramExpression::value(value.clone()))
        }
        // A word argument's term carries its own width; the candidate's
        // round trip confirms the call lowers it at the parameter's type.
        crate::kernel::PureFunctionArgument::Value(
            ProgramValue::Int32(value)
            | ProgramValue::UInt32(value)
            | ProgramValue::Int64(value)
            | ProgramValue::Int128(value)
            | ProgramValue::UInt128(value),
        ) => synthesize_surface_bitvector(value, parameter_binding, state, bound_variables)?,
        crate::kernel::PureFunctionArgument::Value(value @ ProgramValue::UInt64(_)) => {
            let (_, word) = value.written_integer_operand()?;
            raise_written_word(word, parameter_binding, state, bound_variables)?
        }
        crate::kernel::PureFunctionArgument::SharedMachine(value)
            if value.ty().format().bits() >= 32 =>
        {
            synthesize_surface_bitvector(value.value(), parameter_binding, state, bound_variables)?
        }
        crate::kernel::PureFunctionArgument::Integer(value) => {
            synthesize_surface_integer(value, parameter_binding, state, bound_variables)?
        }
        crate::kernel::PureFunctionArgument::Algebraic(value) => {
            synthesize_surface_algebraic(value, parameter_binding, state, bound_variables)?
        }
        // A pointer's integer address, `address(p)`, or a tag on it,
        // `address(p) + 1`, is spelled by the integer word it projects to,
        // which lowering computes from the same pointer. A word that was
        // passed in or loaded has an identity no spelling of its value keeps.
        crate::kernel::PureFunctionArgument::Value(
            value @ ProgramValue::PointerInteger(record),
        ) if !record.is_opaque_word() => synthesize_legacy_call_argument(
            &crate::kernel::PureFunctionArgument::Value(value.numeric_value().clone()),
            parameter_binding,
            state,
            bound_variables,
        )?,
        // A substituted call can retain its written array slot. Project that
        // slot to the same state-bearing operand as a freshly lowered call.
        crate::kernel::PureFunctionArgument::ArrayRef {
            pointer: ProgramValue::Pointer(_),
            ..
        } => {
            let root = crate::kernel::KernelTermImport::default().argument(value);
            raise_kernel_term(&root, parameter_binding, state, bound_variables)?
        }
        _ => return None,
    })
}

fn synthesize_parameter_field_indexed_int32_load(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let _frame = SurfaceSynthesisFrame::enter("indexed-field")?;
    let pointer_field_and_index = |base: &AddressOffset,
                                   index: Option<&AddressOffset>|
     -> Option<(SyntaxTerm, SyntaxTerm)> {
        let OffsetView::Int32Scaled {
            index: value,
            byte_width: 4,
        } = base.view()
        else {
            return None;
        };
        // The field's value is its load, or the load variable naming that
        // load at this state.
        let word = value.operand_view();
        let named_load = word
            .variable()
            .and_then(|variable| registered_load_in_state(variable, state));
        let (_, field_pointer, _) = named_load
            .as_ref()
            .map(MachineOperandView::from)
            .unwrap_or(word)
            .written_read_point()?;
        let field = synthesize_struct_field_load(
            &field_pointer,
            ProgramType::Int32Pointer,
            parameter_binding,
            state,
        )?;
        let index = match index.map(|index| index.view()) {
            None => SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(0))),
            Some(OffsetView::Int32Scaled {
                index,
                byte_width: 4,
            }) => raise_written_word(
                index.operand_view(),
                parameter_binding,
                state,
                bound_variables,
            )?,
            Some(OffsetView::Constant(bytes)) if bytes % 4 == 0 => SyntaxTerm::ProgramExpression(
                ProgramExpression::value(int32(u32::try_from(bytes / 4).ok()?)),
            ),
            Some(_) => return None,
        };
        Some((field, index))
    };
    let (field, index) = match pointer.offset.view() {
        OffsetView::Int32Scaled { .. } | OffsetView::Int64Scaled { .. } => {
            pointer_field_and_index(&pointer.offset, None)?
        }
        OffsetView::Add(left, right) => pointer_field_and_index(left, Some(right))
            .or_else(|| pointer_field_and_index(right, Some(left)))?,
        OffsetView::Constant(_) | OffsetView::Variable(_) => return None,
    };
    // Preserve array indexing for a declared int32 pointer, including fields
    // reached through automatic struct-pointer locals. Their layout is already
    // indexed by local name in the function's synthesis scope.
    if let SyntaxTerm::Field {
        base, field: name, ..
    } = &field
        && let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(owner)) = base.as_ref()
    {
        let has_scalar_stride = |layout: &crate::languages::interface::RecordLayout| {
            layout.fields().get(name).is_some_and(|declaration| {
                declaration.interface_type().to_kernel_type() == ProgramType::Int32Pointer
                    && declaration.struct_name().is_none()
                    && declaration.union_name().is_none()
            })
        };
        let declared_array = parameter_binding
            .parameters
            .iter()
            .find(|parameter| parameter.matches_binding(owner))
            .and_then(|parameter| parameter.struct_layout())
            .map(has_scalar_stride)
            .unwrap_or_else(|| {
                SYNTHESIS_STRUCT_OWNERS.with(|slot| {
                    let owners = slot.borrow();
                    owners
                        .as_ref()
                        .and_then(|owners| owners.locals.get(owner))
                        .is_some_and(has_scalar_stride)
                })
            });
        if declared_array {
            return Some(SyntaxTerm::Index(Box::new(field), Box::new(index)));
        }
    }
    // The kernel indexed a four-byte scalar. The field's written C type
    // may instead be a pointer to a struct, whose indexing scales by that
    // struct's size. Spell the address through the supported byte view and
    // retain the scalar load's width explicitly.
    let bytes = SyntaxTerm::CUnary {
        lowered: ProgramExpression::Cast {
            expression: Box::new(contract_expression_to_program_expression(&field)?),
            target_type: ProgramType::UInt8Pointer,
            integer_mode: crate::kernel::IntegerCastMode::Standard,
            pointee_struct: None,
            pointee_struct_size: None,
            pointee_volatile: false,
            pointee_constant: false,
            explicit_qualification: false,
        },
        operand: Box::new(field),
    };
    let address = SyntaxTerm::Add(
        Box::new(bytes),
        Box::new(SyntaxTerm::Multiply(
            Box::new(index),
            Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                int32(4),
            ))),
        )),
    );
    Some(SyntaxTerm::CUnary {
        lowered: ProgramExpression::TypedLoad {
            pointer: Box::new(contract_expression_to_program_expression(&address)?),
            value_type: ProgramType::Int32,
            volatile: false,
            pointee_constant: false,
            access_class: None,
            source: Default::default(),
        },
        operand: Box::new(address),
    })
}

/// A scalar field of a struct-pointer parameter or local whose cell holds
/// `term`, spelled `owner->field`. The layouts come from the installed local
/// layout scope; without one, no local is a candidate.
fn synthesize_local_struct_pointer_field(
    term: &OldMachineTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    // An abstract cell variable needs its parameter field as a name.
    // Preserve operation syntax for compound terms: naming an arithmetic
    // expression by the field currently holding it creates rewrite cycles.
    let owners = if matches!(term, OldMachineTerm::RetainedVariable(_)) {
        range_struct_owners(parameter_binding, state)
    } else {
        struct_owners(parameter_binding, state)
    };
    for owner in owners {
        for (field_name, field) in owner.layout.fields() {
            let value_type = field.interface_type().to_kernel_type();
            if value_type.is_pointer() || value_type.byte_width() == 0 {
                continue;
            }
            let pointer = owner.pointer.offset_by_bytes(field.offset_bytes());
            let ExpressionOutcome::Value(loaded) = state.memory().load(&pointer) else {
                continue;
            };
            if !crate::kernel::ExecutionValue::Native(loaded).matches_written_integer(term) {
                continue;
            }
            return Some(SyntaxTerm::Field {
                pointee_struct: None,
                base: Box::new(SyntaxTerm::ProgramExpression(owner.base.clone())),
                field: field_name.clone(),
                field_type: Some(field.interface_type()),
                lowered: ProgramExpression::TypedLoad {
                    pointer: Box::new(owner_member_pointer(&owner.base, field)),
                    value_type,
                    volatile: false,
                    pointee_constant: field.pointee_is_constant(),
                    access_class: None,
                    source: Default::default(),
                },
                offset_bytes: field.offset_bytes().into(),
            });
        }
    }
    None
}

fn synthesize_local_aggregate_field(
    term: &OldMachineTerm,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    state
        .locals()
        .aggregate_object_values()
        .find_map(|(name, layout, slot)| {
            layout.fields().iter().find_map(|field| {
                let (element_type, element_count) = match field.program_type() {
                    ProgramType::Int32 => (ProgramType::Int32, 1),
                    ProgramType::UInt8 => (ProgramType::UInt8, 1),
                    ProgramType::Int32Array(length) => (ProgramType::Int32, length),
                    ProgramType::UInt8Array(length) => (ProgramType::UInt8, length),
                    _ => return None,
                };
                (0..element_count).find_map(|index| {
                    let element_offset = field
                        .offset_bytes()
                        .checked_add(index.checked_mul(element_type.byte_width())?)?;
                    let pointer = if element_offset == 0 {
                        slot.clone()
                    } else {
                        slot.with_offset(crate::kernel::AddressOffset::add(
                            slot.offset.clone(),
                            crate::kernel::AddressOffset::constant(i64::from(element_offset)),
                        ))
                    };
                    let ExpressionOutcome::Value(value) = state.memory().load(&pointer) else {
                        return None;
                    };
                    if !crate::kernel::ExecutionValue::Native(value).matches_written_integer(term) {
                        return None;
                    }
                    let base = ProgramExpression::Variable(surface_local_name(name));
                    let lowered_pointer = if field.offset_bytes() == 0 {
                        base.clone()
                    } else {
                        ProgramExpression::PointerOffsetBytes {
                            pointer: Box::new(base.clone()),
                            bytes: field.offset_bytes().into(),
                        }
                    };
                    let field_expression = SyntaxTerm::Field {
                        pointee_struct: None,
                        base: Box::new(SyntaxTerm::ProgramExpression(base)),
                        field: field.name().to_string(),
                        field_type: None,
                        lowered: ProgramExpression::TypedLoad {
                            pointer: Box::new(lowered_pointer),
                            value_type: field.program_type(),
                            volatile: false,
                            pointee_constant: false,
                            access_class: None,
                            source: Default::default(),
                        },
                        offset_bytes: field.offset_bytes().into(),
                    };
                    if element_count == 1 {
                        Some(field_expression)
                    } else if let Some(shape) = field.array_shape() {
                        // Spell the element with one subscript per declared
                        // dimension, as the parser reads it back.
                        let mut remaining = index;
                        let mut indexes = vec![ProgramExpression::value(int32(0)); shape.len()];
                        for (slot, dimension) in indexes.iter_mut().zip(shape).rev() {
                            *slot = ProgramExpression::value(int32(remaining % dimension));
                            remaining /= dimension;
                        }
                        let SyntaxTerm::Field { lowered, .. } = &field_expression else {
                            unreachable!()
                        };
                        let lowered = ProgramExpression::Index(
                            Box::new(lowered.clone()),
                            Box::new(crate::surface::parser::flatten_array_indices(
                                indexes.clone(),
                                shape,
                            )),
                        );
                        Some(SyntaxTerm::ArrayIndex {
                            base: Box::new(field_expression),
                            indexes: indexes
                                .into_iter()
                                .map(SyntaxTerm::ProgramExpression)
                                .collect(),
                            dimensions: shape.to_vec(),
                            lowered,
                        })
                    } else {
                        Some(SyntaxTerm::Index(
                            Box::new(field_expression),
                            Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                                int32(index),
                            ))),
                        ))
                    }
                })
            })
        })
}

#[cfg(test)]
pub(super) fn bitvector_term_is_load_free(term: &OldMachineTerm) -> bool {
    pointer_indices::load_free(crate::kernel::MachineOperandView::Old(term))
}

/// `p[index]` for a read of an element of the object a pointer parameter
/// still names, when the parameter's declared element type is the read's.
fn synthesize_parameter_indexed_load(
    pointer: &Address,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let _frame = SurfaceSynthesisFrame::enter("parameter-index")?;
    parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
        .find_map(|(parameter, argument)| {
            let base = argument.pointer_literal()?;
            if pointer.base != base.base
                || parameter.interface_type().pointee_type()?.to_kernel_type() != value_type
                || !parameter_names_its_argument(
                    &crate::surface::surface_parameter_binding(parameter.binding_name()),
                    argument,
                    state,
                )
            {
                return None;
            }
            let index = synthesis_element_index(pointer, base, value_type.byte_width())?;
            if !pointer_indices::load_free(index.operand_view()) {
                return None;
            }
            Some(SyntaxTerm::Index(
                Box::new(SyntaxTerm::ProgramExpression(parameter_pointer_name(
                    parameter, argument,
                ))),
                Box::new(pointer_indices::raise(
                    index.operand_view(),
                    parameter_binding,
                    state,
                    bound_variables,
                )?),
            ))
        })
}

fn synthesize_local_indexed_load(
    pointer: &Address,
    kind: crate::kernel::LoadKind,
    exact_element: Option<ProgramType>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let _frame = SurfaceSynthesisFrame::enter("local-index")?;
    state.locals().object_values().find_map(|(name, value)| {
        let view = value.pointer()?;
        let base = view.address();
        // `local[index]` is the C spelling only when the local is the base
        // the address was formed from: the address is the local's own offset
        // plus an index. Two unrelated pointers into one symbolic block (a
        // struct-pointer local and an array it points to, both external)
        // also have a numeric difference, but indexing the local by it names
        // a different C expression, one that reads the local as an `int32`
        // array and lowers to a different address term.
        if pointer.base != base.base
            || !(matches!(base.offset.view(), OffsetView::Constant(0))
                || matches!(pointer.offset.view(), OffsetView::Add(left, right)
                    if left == &base.offset || right == &base.offset))
        {
            return None;
        }
        let element_type = view.program_type().pointee_type()?;
        if crate::kernel::LoadKind::of_type(element_type) != Some(kind)
            || exact_element.is_some_and(|exact| exact != element_type)
        {
            return None;
        }
        let element_width = element_type.byte_width();
        let index = synthesis_element_index(pointer, base, element_width)?;
        // This candidate is for ordinary `local[index]` forms. If the
        // derived index itself reads memory, trying to synthesize that load
        // can rediscover another local-relative form with a still larger
        // index indefinitely. More specific field and pointer forms are
        // tried by the surrounding reconstruction logic.
        if !pointer_indices::load_free(index.operand_view()) {
            return None;
        }
        Some(SyntaxTerm::Index(
            Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                surface_local_name(name),
            ))),
            Box::new(pointer_indices::raise(
                index.operand_view(),
                parameter_binding,
                state,
                bound_variables,
            )?),
        ))
    })
}

/// A 32-bit element read of a global or static array, spelled by the
/// array's source name with one subscript per declared dimension, as the
/// parser reads it back: the array is found by its slot's block, and its
/// shape from the function's declarations. A multidimensional element needs
/// a constant index to split into subscripts.
fn synthesize_static_storage_array_element_load(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    if !pointer.base.is_static_storage_block() {
        return None;
    }
    let owners = SYNTHESIS_STRUCT_OWNERS.with(|slot| slot.borrow().clone())?;
    state
        .locals()
        .array_objects_with_slot_in(&pointer.base)
        .into_iter()
        .find_map(|(name, element_type, slot)| {
            crate::instrumentation::record_deterministic_work(1);
            if element_type.byte_width() != 4 || element_type.pointee_type().is_some() {
                return None;
            }
            let (source, shape) = owners.storage_arrays.get(name)?;
            let index = pointer.shared_element_index_from_base_with_width(slot, 4)?;
            let base = ProgramExpression::Variable(source.clone());
            if shape.len() <= 1 {
                if !pointer_indices::load_free(index.operand_view()) {
                    return None;
                }
                return Some(SyntaxTerm::Index(
                    Box::new(SyntaxTerm::ProgramExpression(base)),
                    Box::new(pointer_indices::raise(
                        index.operand_view(),
                        parameter_binding,
                        state,
                        bound_variables,
                    )?),
                ));
            }
            let mut remaining = index.operand_view().word32_constant()?;
            let mut indexes = vec![ProgramExpression::value(int32(0)); shape.len()];
            for (subscript, dimension) in indexes.iter_mut().zip(shape).rev() {
                *subscript = ProgramExpression::value(int32(remaining % dimension));
                remaining /= dimension;
            }
            let lowered = ProgramExpression::Index(
                Box::new(base.clone()),
                Box::new(crate::surface::parser::flatten_array_indices(
                    indexes.clone(),
                    shape,
                )),
            );
            Some(SyntaxTerm::ArrayIndex {
                base: Box::new(SyntaxTerm::ProgramExpression(base)),
                indexes: indexes
                    .into_iter()
                    .map(SyntaxTerm::ProgramExpression)
                    .collect(),
                dimensions: shape.clone(),
                lowered,
            })
        })
}

fn synthesize_parameter_field_load(
    pointer: &Address,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    synthesize_parameter_field_load_matching(pointer, Some(value_type), parameter_binding, state)
}

fn synthesize_parameter_field_load_matching(
    pointer: &Address,
    value_type: Option<ProgramType>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    // A field load is a constant number of elements from its parameter's
    // argument, so the naming index selects, in order, the arguments with the
    // load's block and symbolic offset; without it, every parameter is tried.
    let candidates: Box<
        dyn Iterator<
            Item = (
                &crate::languages::interface::ImportedParameter,
                &ProgramExpression,
            ),
        >,
    > = match parameter_binding.naming {
        Some(naming) => Box::new(naming.pointer_roots(pointer)),
        None => Box::new(
            parameter_binding
                .parameters
                .iter()
                .zip(parameter_binding.arguments),
        ),
    };
    for (parameter, argument) in candidates {
        // Once the function reassigns the parameter, its bare name points
        // elsewhere: `p->field` would read through the new pointer.
        if !parameter_names_its_argument(
            &crate::surface::surface_parameter_binding(parameter.binding_name()),
            argument,
            state,
        ) {
            continue;
        }
        let (Some(layout), Some(base)) = (
            parameter
                .pointee_struct_layout()
                .or_else(|| parameter.struct_layout()),
            argument.pointer_literal(),
        ) else {
            continue;
        };
        let Some(element_offset) = pointer
            .element_index_from_base(base)
            .and_then(|offset| offset.as_const())
        else {
            continue;
        };
        let offset_bytes = element_offset.checked_mul(4)?;
        let Some((field_name, field)) = layout
            .fields()
            .iter()
            .find(|(_, field)| field.offset_bytes() == offset_bytes)
        else {
            continue;
        };
        let declared_type = field.interface_type().to_kernel_type();
        if !value_type.map_or_else(|| declared_type.is_pointer(), |ty| ty == declared_type) {
            continue;
        }
        let value_type = declared_type;
        let base = ProgramExpression::Variable(crate::surface::surface_parameter_binding(
            parameter.binding_name(),
        ));
        let field_pointer = owner_member_pointer(&base, field);
        return Some(SyntaxTerm::Field {
            pointee_struct: None,
            base: Box::new(program_operand(base)),
            field: field_name.clone(),
            field_type: Some(field.interface_type()),
            lowered: ProgramExpression::TypedLoad {
                pointer: Box::new(field_pointer),
                value_type,
                volatile: false,
                pointee_constant: field.pointee_is_constant(),
                access_class: None,
                source: Default::default(),
            },
            offset_bytes: offset_bytes.into(),
        });
    }
    None
}

/// The field read a struct-pointer local performs at `pointer`, spelled
/// `local->field`, when the installed local layout scope knows the local's
/// struct and this state holds the local's pointer value.
fn synthesize_local_field_load(
    pointer: &Address,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    synthesize_local_field_load_matching(pointer, Some(value_type), parameter_binding, state)
}

fn synthesize_local_field_load_matching(
    pointer: &Address,
    value_type: Option<ProgramType>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    for owner in struct_owners(parameter_binding, state) {
        // Compare each field's address with the load's pointer directly: an
        // object reached through an opaque `void *` keeps a byte-scaled
        // offset that element arithmetic over the struct width would miss.
        let Some((field_name, field)) = owner.layout.fields().iter().find(|(_, field)| {
            let field_pointer = owner.pointer.offset_by_bytes(field.offset_bytes());
            field_pointer.base == pointer.base
                && crate::kernel::offsets_have_same_canonical_form(
                    &field_pointer.offset,
                    &pointer.offset,
                )
        }) else {
            continue;
        };
        let declared_type = field.interface_type().to_kernel_type();
        if !value_type.map_or_else(|| declared_type.is_pointer(), |ty| ty == declared_type) {
            continue;
        }
        let value_type = declared_type;
        return Some(SyntaxTerm::Field {
            pointee_struct: None,
            base: Box::new(SyntaxTerm::ProgramExpression(owner.base.clone())),
            field: field_name.clone(),
            field_type: Some(field.interface_type()),
            lowered: ProgramExpression::TypedLoad {
                pointer: Box::new(owner_member_pointer(&owner.base, field)),
                value_type,
                volatile: false,
                pointee_constant: field.pointee_is_constant(),
                access_class: None,
                source: Default::default(),
            },
            offset_bytes: field.offset_bytes().into(),
        });
    }
    None
}

/// A field read spelled through a struct-pointer parameter or, failing
/// that, through a struct-pointer local of the function under proof.
fn synthesize_struct_field_load(
    pointer: &Address,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    synthesize_parameter_field_load(pointer, value_type, parameter_binding, state)
        .or_else(|| synthesize_local_field_load(pointer, value_type, parameter_binding, state))
}

/// The call result naming `pointer`, or an address displaced from one: the
/// result a call returned into `state`, or one the proof's recorded points
/// name.
fn call_result_pointer_expression(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    // A slice result names its data pointer only as `R.as_ptr()`
    // (`slices::slice_data_pointer`).
    if let Some(expression) = state_call_result(state, |value| {
        value
            .pointer()
            .is_some_and(|held| held.address() == pointer && !held.is_wide())
    }) {
        return Some(expression);
    }
    if let Some(expression) = SYNTHESIS_RECORDED_POINTS.with(|points| {
        points
            .borrow()
            .as_ref()?
            .call_result_address_expression(pointer)
    }) {
        return Some(expression);
    }
    if !matches!(
        pointer.offset.view(),
        OffsetView::Int32Scaled { .. } | OffsetView::Int64Scaled { .. }
    ) {
        return None;
    }
    // Keep the call as the base and use the index at its original machine
    // width. An exact lookup suffices for a call that introduced this base.
    let base = pointer.with_offset(AddressOffset::constant(0));
    let (region, width) = SYNTHESIS_RECORDED_POINTS.with(|points| {
        let points = points.borrow();
        let points = points.as_ref()?;
        let region = points.call_result_naming_pointer(&base)?;
        let value = points.region_result_value(&region).ok()?;
        let result = value.value().pointer()?;
        // A record pointer's stride comes from its layout, not its scalar
        // carrier. This path raises indices over ordinary scalar pointees.
        if matches!(
            result.object_class(),
            Some(crate::kernel::effective_type::CAccessClass::Struct(_))
        ) {
            return None;
        }
        Some((region, result.program_type().pointee_type()?.byte_width()))
    })?;
    let index = synthesis_element_index(pointer, &base, width)?;
    Some(SyntaxTerm::Add(
        Box::new(SyntaxTerm::RegionResult(region)),
        Box::new(pointer_indices::raise(
            index.operand_view(),
            parameter_binding,
            state,
            bound_variables,
        )?),
    ))
}

fn synthesize_typed_load(pointer: SyntaxTerm, value_type: ProgramType) -> SyntaxTerm {
    match pointer {
        SyntaxTerm::ProgramExpression(pointer) => {
            SyntaxTerm::ProgramExpression(typed_load_expression(pointer, value_type))
        }
        operand => synthesize_memory_load(operand, value_type),
    }
}

// Lower these reads through the selected memory, even when a program
// expression could also be interpreted as a by-value aggregate projection.
fn synthesize_memory_load(operand: SyntaxTerm, value_type: ProgramType) -> SyntaxTerm {
    SyntaxTerm::MemoryLoad {
        pointer: Box::new(operand),
        value_type,
        volatile: false,
        pointee_constant: false,
    }
}

fn typed_load_expression(pointer: ProgramExpression, value_type: ProgramType) -> ProgramExpression {
    ProgramExpression::TypedLoad {
        pointer: Box::new(pointer),
        value_type,
        volatile: false,
        pointee_constant: false,
        access_class: None,
        source: Default::default(),
    }
}

/// Recover source syntax for an opaque pointer value read from an owned
/// aggregate field. Offset-based synthesis cannot name its distinct block.
/// This is a candidate spelling; callers must re-lower it to the exact fact.
fn synthesize_owned_field_at_address(
    address: &Address,
    value_type: ProgramType,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    let name: crate::kernel::BindingName = match &address.base {
        AddressBase::AutomaticLocal { binding, .. } => binding.clone().into(),
        AddressBase::Concrete(block) => block.strip_prefix("local:")?.rsplit(':').next()?.into(),
        _ => return None,
    };
    let slot = state.locals().aggregate_object_pointer(&name)?;
    let layout = state.locals().aggregate_layout(&name)?;
    let field = layout.fields().iter().find(|field| {
        place_names_read_at(value_type, field.program_type())
            && slot.offset_by_layout(field.offset()) == *address
    })?;
    // The field's declaration spells the read; for a typed read it is
    // `value_type` itself.
    let value_type = field.program_type();
    if is_materialized_address(address) {
        return Some(synthesize_typed_load(
            synthesize_materialized_result(address)?,
            value_type,
        ));
    }
    let base = ProgramExpression::Variable(surface_local_name(&name));
    Some(SyntaxTerm::Field {
        pointee_struct: None,
        base: Box::new(SyntaxTerm::ProgramExpression(base.clone())),
        field: field.name().to_string(),
        field_type: None,
        lowered: ProgramExpression::TypedLoad {
            pointer: Box::new(owner_field_pointer(&base, field.offset())),
            value_type,
            volatile: false,
            pointee_constant: false,
            access_class: None,
            source: Default::default(),
        },
        offset_bytes: field.offset(),
    })
}

/// The address of the pointer read that `pointer` is, when `state` names
/// that read: a legacy load variable whose canonical load in `state` is
/// itself, or a loaded pointer at displacement zero that `state`'s canonical
/// read of its defining address reproduces.
fn pointer_read_address_in_state(pointer: &Address, state: &ExecutionState) -> Option<Address> {
    if !matches!(pointer.offset.view(), OffsetView::Constant(0)) {
        return None;
    }
    let memory = crate::kernel::intern_memory_ref(state.memory());
    match &pointer.base {
        AddressBase::Symbolic(variable) => {
            let (_, address) = crate::kernel::registered_load_for_variable(variable)?;
            registered_load_in_state(variable, state).map(|_| address)
        }
        AddressBase::Load(_) => {
            let read = pointer.as_loaded_value()?;
            // A retained read always names its exact defining state,
            // including a post-store read whose canonical value is now known.
            (memory == read.point.seen_memory()
                || Address::canonical_loaded_value(&state.program_point(), &read.defining_address)
                    == *pointer)
                .then_some(read.defining_address)
        }
        _ => None,
    }
}

fn synthesize_owned_pointer_field(pointer: &Address, state: &ExecutionState) -> Option<SyntaxTerm> {
    let address = pointer_read_address_in_state(pointer, state)?;
    let name: crate::kernel::BindingName = match &address.base {
        AddressBase::AutomaticLocal { binding, .. } => binding.clone().into(),
        AddressBase::Concrete(block) => block.strip_prefix("local:")?.rsplit(':').next()?.into(),
        _ => return None,
    };
    let slot = state.locals().aggregate_object_pointer(&name)?;
    let layout = state.locals().aggregate_layout(&name)?;
    let field = layout.fields().iter().find(|field| {
        field.program_type().is_pointer() && slot.offset_by_bytes(field.offset_bytes()) == address
    })?;
    if is_materialized_address(&address) {
        return Some(synthesize_typed_load(
            synthesize_materialized_result(&address)?,
            field.program_type(),
        ));
    }
    let base = ProgramExpression::Variable(surface_local_name(&name));
    Some(SyntaxTerm::Field {
        pointee_struct: None,
        base: Box::new(SyntaxTerm::ProgramExpression(base.clone())),
        field: field.name().to_string(),
        field_type: None,
        lowered: ProgramExpression::TypedLoad {
            pointer: Box::new(owner_field_pointer(&base, field.offset_bytes())),
            value_type: field.program_type(),
            volatile: false,
            pointee_constant: false,
            access_class: None,
            source: Default::default(),
        },
        offset_bytes: field.offset_bytes().into(),
    })
}

/// The element index `pointer` is at from `base`, as the term a source index
/// expression lowers to. A 64-bit index (`bytes[k]` for a `uint64` `k`) is
/// its own 64-bit value: spelled back, it lowers to the same displacement,
/// and every synthesized candidate is re-lowered and compared before use.
fn synthesis_element_index(
    pointer: &Address,
    base: &Address,
    element_width: u32,
) -> Option<pointer_indices::SourceIndex> {
    // Legacy-only offsets already have a native source reader. Retain that
    // result without importing temporary arithmetic. Any shared child selects
    // the shared path, so this compatibility read cannot export a shared DAG.
    let native = |offset: &AddressOffset| {
        !offset.any_scaled_operand(|index| index.shared_operand().is_some())
    };
    if native(&pointer.offset)
        && native(&base.offset)
        && let Some(index) = pointer.element_index_from_base_with_width(base, element_width)
    {
        return Some(pointer_indices::SourceIndex::Native(index));
    }
    if let Some(index) = pointer.shared_element_index_from_base_with_width(base, element_width) {
        return Some(pointer_indices::SourceIndex::Shared(index));
    }
    if pointer.base != base.base {
        return None;
    }
    let displacement = match pointer.offset.view() {
        _ if matches!(base.offset.view(), OffsetView::Constant(0)) => &pointer.offset,
        OffsetView::Add(left, right) if left == &base.offset => right,
        OffsetView::Add(left, right) if right == &base.offset => left,
        _ => return None,
    };
    match displacement.view() {
        OffsetView::Int64Scaled {
            index,
            byte_width,
            unsigned,
        } if byte_width == i64::from(element_width) => Some(pointer_indices::SourceIndex::Shared(
            pointer_indices::source_index(&index, unsigned),
        )),
        _ => None,
    }
}

/// The parameter whose argument is a pointer, naming that pointer's
/// address: the parameter itself, or `s.as_ptr()` when the argument is a
/// slice `s`, whose name is the slice and not its data pointer
/// (`design/rust-slice-values.md`, step 3b).
fn parameter_pointer_name(
    parameter: &crate::languages::interface::ImportedParameter,
    argument: &ProgramExpression,
) -> ProgramExpression {
    let name = ProgramExpression::Variable(crate::surface::surface_parameter_binding(
        parameter.binding_name(),
    ));
    if argument
        .pointer_literal()
        .is_some_and(|passed| passed.is_wide())
    {
        ProgramExpression::SliceData(Box::new(name))
    } else {
        name
    }
}

/// A pointer into a parameter's object, `p + k`, at the parameter's element
/// stride. The index keeps its own spelling: one only a recorded point names
/// is `p + at(L, i)`, a Surface sum, not a program expression.
fn parameter_element_pointer(
    pointer: &Address,
    parameter: &crate::languages::interface::ImportedParameter,
    argument: &ProgramExpression,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let base = argument.pointer_literal()?;
    if !parameter_names_its_argument(
        &crate::surface::surface_parameter_binding(parameter.binding_name()),
        argument,
        state,
    ) {
        return None;
    }
    // A slice parameter is no thin pointer; its data pointer,
    // `s.as_ptr()`, steps by the slice's element, as a slice
    // local's does in `synthesize_surface_pointer`.
    let element_width = match parameter.interface_type() {
        crate::languages::interface::InterfaceType::Slice(element) if base.is_wide() => {
            element.thin_pointer_type().pointee_type()?.byte_width()
        }
        interface_type => interface_type.pointee_type()?.to_kernel_type().byte_width(),
    };
    let name = parameter_pointer_name(parameter, argument);
    let element_width = match parameter
        .pointee_struct_layout()
        .or_else(|| parameter.struct_layout())
        .map(crate::languages::interface::RecordLayout::size)
    {
        None => element_width,
        Some(crate::kernel::LayoutSize::Bytes(size)) => size,
        // A symbolic struct has no element stride; its pointer is
        // spelled at its own address, and a field at a layout term,
        // `p + offsetof(L, f)`, as that field's address, `&p->f`.
        Some(crate::kernel::LayoutSize::Of(layout)) => {
            let at_object = |offset: &AddressOffset| {
                pointer
                    .with_offset(offset.clone())
                    .element_index_from_base_with_width(base, 1)
                    .and_then(|bytes| bytes.as_const())
                    == Some(0)
            };
            if at_object(&pointer.offset) {
                return Some(SyntaxTerm::ProgramExpression(name));
            }
            let (rest, field_layout, field) =
                crate::kernel::SymbolicLayoutName::field_displacement(&pointer.offset)?;
            let start = rest.cloned().unwrap_or_else(|| AddressOffset::constant(0));
            return (field_layout == layout && at_object(&start)).then(|| {
                SyntaxTerm::ProgramExpression(ProgramExpression::PointerOffsetBytes {
                    pointer: Box::new(name),
                    bytes: crate::kernel::LayoutOffset::Field(layout, field),
                })
            });
        }
    };
    named_element_pointer(
        pointer,
        base,
        element_width,
        name,
        parameter_binding,
        state,
        bound_variables,
    )
}

/// A pointer into the object `name` names, whose address is `base`, at
/// `element_width`: `name + k`, a member `byte_offset(name + k, c)` inside
/// the element, or an index added to such a pointer, `(name + a) + b`. Each
/// form follows the offset as it was built, one node at a time.
fn named_element_pointer(
    pointer: &Address,
    base: &Address,
    element_width: u32,
    name: ProgramExpression,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let sum = |base: SyntaxTerm, index: SyntaxTerm| match (base, index) {
        (SyntaxTerm::ProgramExpression(base), index)
            if let Some(index) = contract_expression_to_program_expression(&index) =>
        {
            SyntaxTerm::ProgramExpression(ProgramExpression::Add(Box::new(base), Box::new(index)))
        }
        (base, index) => SyntaxTerm::Add(Box::new(base), Box::new(index)),
    };
    let Some(index) = synthesis_element_index(pointer, base, element_width) else {
        // A constant displacement from the object is `byte_offset(name, c)`.
        if let Some(bytes) = pointer
            .element_index_from_base_with_width(base, 1)
            .and_then(|bytes| bytes.as_const())
        {
            return (bytes <= i32::MAX as u32).then(|| {
                SyntaxTerm::ProgramExpression(ProgramExpression::PointerOffsetBytes {
                    pointer: Box::new(name),
                    bytes: bytes.into(),
                })
            });
        }
        if let OffsetView::Add(inner, outer) = pointer.offset.view() {
            let inner_pointer = || {
                named_element_pointer(
                    &pointer.with_offset(inner.clone()),
                    base,
                    element_width,
                    name.clone(),
                    parameter_binding,
                    state,
                    bound_variables,
                )
            };
            match outer.view() {
                // A member of an element: the element's pointer, then the
                // member's constant displacement inside it.
                OffsetView::Constant(bytes)
                    if let Ok(bytes) = u32::try_from(bytes)
                        && 0 < bytes
                        && bytes < element_width =>
                {
                    return match inner_pointer()? {
                        SyntaxTerm::ProgramExpression(inner) => Some(
                            SyntaxTerm::ProgramExpression(ProgramExpression::PointerOffsetBytes {
                                pointer: Box::new(inner),
                                bytes: bytes.into(),
                            }),
                        ),
                        inner => synthesize_byte_offset(inner, bytes),
                    };
                }
                // A constant count of elements added to a pointer that
                // already has an index, `(p + k) + 3`.
                OffsetView::Constant(bytes)
                    if bytes > 0
                        && bytes % i64::from(element_width) == 0
                        && let Ok(count) = u32::try_from(bytes / i64::from(element_width))
                        && count <= i32::MAX as u32 =>
                {
                    let count = SyntaxTerm::ProgramExpression(ProgramExpression::value(
                        ProgramValue::Int32(OldMachineTerm::constant(count)),
                    ));
                    return Some(sum(inner_pointer()?, count));
                }
                // An index added to a pointer that already has one.
                OffsetView::Int32Scaled { index, byte_width }
                    if byte_width == i64::from(element_width) =>
                {
                    let index = pointer_indices::SourceIndex::Shared(index);
                    let index = pointer_indices::raise(
                        index.operand_view(),
                        parameter_binding,
                        state,
                        bound_variables,
                    )?;
                    return Some(sum(inner_pointer()?, index));
                }
                OffsetView::Int64Scaled {
                    index,
                    byte_width,
                    unsigned,
                } if byte_width == i64::from(element_width) => {
                    let index = pointer_indices::SourceIndex::Shared(
                        pointer_indices::source_index(&index, unsigned),
                    );
                    let index = pointer_indices::raise(
                        index.operand_view(),
                        parameter_binding,
                        state,
                        bound_variables,
                    )?;
                    return Some(sum(inner_pointer()?, index));
                }
                _ => {}
            }
        }
        return None;
    };
    if pointer_indices::literal(index.operand_view()) == Some(OldMachineTerm::constant(0)) {
        return Some(SyntaxTerm::ProgramExpression(name));
    }
    let index = pointer_indices::raise(
        index.operand_view(),
        parameter_binding,
        state,
        bound_variables,
    )?;
    Some(sum(SyntaxTerm::ProgramExpression(name), index))
}

/// The pointer local `pointer` was derived from, with its Surface name and
/// stride as [`local_element_name`] gives them. Deriving a pointer from a
/// local's adds a displacement to the local's offset, so the source's
/// address is the pointer itself or an inner sum of its offset, and a
/// pointer formed from its block's start has the block's start. Each of
/// those addresses is one probe of the held-address index, outermost first;
/// the first that a local holds is the derivation, and the first eligible
/// holder there in name order names it. No other local is tried when its
/// spelling fails.
fn derivation_holder<'s>(
    pointer: &Address,
    state: &'s ExecutionState,
) -> Option<(
    ProgramExpression,
    &'s crate::kernel::Pointer,
    Result<u32, Option<ProgramExpression>>,
)> {
    let mut offset = pointer.offset.clone();
    loop {
        crate::instrumentation::record_deterministic_work(1);
        let source = pointer.with_offset(offset.clone());
        let mut holders = state.locals().pointer_objects_at(&source).peekable();
        if holders.peek().is_some() {
            return holders.find_map(|(name, base)| {
                let (name, element_width) = local_element_name(pointer, name, base)?;
                Some((name, base, element_width))
            });
        }
        offset = match offset.view() {
            OffsetView::Add(inner, _) => inner.clone(),
            OffsetView::Constant(0) => return None,
            _ => AddressOffset::constant(0),
        };
    }
}

/// How a pointer local names pointers into its block: its Surface name and
/// element stride, or, for a symbolic struct with no stride, the spelling
/// at its own address (`Err`).
fn local_element_name(
    pointer: &Address,
    name: &crate::kernel::BindingName,
    base: &crate::kernel::Pointer,
) -> Option<(ProgramExpression, Result<u32, Option<ProgramExpression>>)> {
    if !has_surface_iterator_binding(name) {
        return None;
    }
    // A slice local names pointers into its data through its data
    // pointer, `local.as_ptr() + k`, never as the slice itself
    // (`design/rust-slice-values.md`, step 4b).
    let slice_element = match base.program_type() {
        ProgramType::SlicePointer(element) if base.is_wide() => Some(element),
        _ => None,
    };
    let element_width = match slice_element {
        Some(element) => element.thin_pointer_type().pointee_type()?.byte_width(),
        None => match base.program_type().pointee_type() {
            Some(pointee) => pointee.byte_width(),
            // A `void *` local has no element stride; it names exactly its
            // own value.
            None => {
                let at_base = pointer
                    .element_index_from_base_with_width(base, 1)?
                    .as_const()
                    == Some(0);
                let surface = ProgramExpression::Variable(surface_local_name(name));
                return Some((surface.clone(), Err(at_base.then_some(surface))));
            }
        },
    };
    // C pointer arithmetic on the local steps by its declared struct
    // (`PointerElement::of_name`), whatever its value's carrier, and a field
    // of that struct is spelled as the field.
    let declared_struct = match declared_stride(name) {
        DeclaredStride::Struct(tag) => Some(tag),
        _ => None,
    };
    let size = SYNTHESIS_STRUCT_OWNERS.with(|slot| {
        let owners = slot.borrow();
        let owners = owners.as_ref()?;
        declared_struct
            .and_then(|tag| owners.structs.get(tag))
            .or_else(|| owners.locals.get(name))
            .map(crate::languages::interface::RecordLayout::size)
    });
    let field = declared_struct.and_then(|tag| {
        let bytes = pointer
            .element_index_from_base_with_width(base, 1)?
            .as_const()?;
        struct_field_at(tag, i64::from(bytes)).filter(|_| bytes != 0)
    });
    let surface = ProgramExpression::Variable(surface_local_name(name));
    if let Some((field_name, field)) = field {
        let address = field_address_expression(surface.clone(), &field_name, &field);
        return Some((surface, Err(address)));
    }
    let surface = if slice_element.is_some() {
        ProgramExpression::SliceData(Box::new(surface))
    } else {
        surface
    };
    Some(match size {
        None => (surface, Ok(element_width)),
        Some(crate::kernel::LayoutSize::Bytes(size)) => (surface, Ok(size)),
        // A symbolic struct has no element stride; its pointer is
        // spelled only at its own address.
        Some(crate::kernel::LayoutSize::Of(_)) => {
            let at_base = pointer
                .element_index_from_base_with_width(base, 1)?
                .as_const()
                == Some(0);
            (surface.clone(), Err(at_base.then_some(surface)))
        }
    })
}

fn synthesize_surface_pointer(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<ProgramExpression> {
    let _pointer_frame =
        SurfacePointerFrame::enter(pointer, parameter_binding, state, bound_variables)?;
    synthesize_surface_pointer_in_frame(pointer, parameter_binding, state, bound_variables)
}

/// [`synthesize_surface_pointer`] for a caller that already holds
/// `pointer`'s [`SurfacePointerFrame`].
fn synthesize_surface_pointer_in_frame(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<ProgramExpression> {
    let _frame = SurfaceSynthesisFrame::enter("pointer")?;
    if pointer == &Address::null() {
        return Some(ProgramExpression::value(int32(0)));
    }
    if is_materialized_address(pointer) {
        return None;
    }
    if matches!(
        pointer.base,
        AddressBase::ContractResult
            | AddressBase::ContractException
            | AddressBase::AggregateReturn { .. }
            | AddressBase::StringLiteral { .. }
            | AddressBase::AutomaticLocal { .. }
            | AddressBase::ReferenceCarrier { .. }
            | AddressBase::StaticObject { .. }
    ) {
        return Some(ProgramExpression::value(ProgramValue::typed_pointer(
            pointer.clone(),
            ProgramType::UInt8Pointer,
        )));
    }
    // A function's address spells as the function's name.
    if let (AddressBase::Function(function), OffsetView::Constant(0)) =
        (&pointer.base, pointer.offset.view())
    {
        return Some(ProgramExpression::FunctionAddress(function.clone()));
    }
    // A pointer a proof binder names, such as a match arm's payload.
    if let (AddressBase::Symbolic(variable), OffsetView::Constant(0)) =
        (&pointer.base, pointer.offset.view())
        && let Some(name) =
            folds::binder_name(false, *variable).or_else(|| bound_variables.get(variable).cloned())
    {
        return Some(ProgramExpression::Variable((name.clone()).into()));
    }
    // Exact parameter addresses retain their source identity at proof entry.
    // Naming a stored pointer must not enumerate all earlier parameters.
    if let Some((parameter, argument)) = parameter_binding
        .naming
        .and_then(|names| names.pointer_source(pointer))
        && parameter_names_its_argument(
            &crate::surface::surface_parameter_binding(parameter.binding_name()),
            argument,
            state,
        )
    {
        return Some(parameter_pointer_name(parameter, argument));
    }
    if let Some(expression) = parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
        .find_map(|(parameter, argument)| {
            match parameter_element_pointer(
                pointer,
                parameter,
                argument,
                parameter_binding,
                state,
                bound_variables,
            )? {
                SyntaxTerm::ProgramExpression(expression) => Some(expression),
                _ => None,
            }
        })
    {
        return Some(expression);
    }
    // The local the pointer was derived from names it: one decision, from
    // the pointer's own offset, never a trial of each local in its block.
    if let Some((name, base, element_width)) = derivation_holder(pointer, state)
        && let Some(expression) = match element_width {
            Ok(width) => match named_element_pointer(
                pointer,
                base.address(),
                width,
                name,
                parameter_binding,
                state,
                bound_variables,
            ) {
                Some(SyntaxTerm::ProgramExpression(expression)) => Some(expression),
                _ => None,
            },
            Err(spelled) => spelled,
        }
    {
        return Some(expression);
    }
    // Static scalar and aggregate storage has an indexed source slot too.
    // Name a displaced address from that slot, without scanning objects or
    // pretending the aggregate itself is an array pointer.
    if pointer.base.is_static_storage_block()
        && let OffsetView::Constant(bytes) = pointer.offset.view()
        && let Ok(bytes) = u32::try_from(bytes)
        && let Some(name) = state
            .locals()
            .name_for_slot(&pointer.with_offset(AddressOffset::constant(0)))
        && (state.locals().aggregate_layout(name).is_some()
            || state.locals().scalar_object_type(name).is_some())
    {
        let base = ProgramExpression::AddressOf(Box::new(ProgramExpression::Variable(
            surface_local_name(name),
        )));
        return Some(if bytes == 0 {
            base
        } else {
            ProgramExpression::PointerOffsetBytes {
                pointer: Box::new(base),
                bytes: bytes.into(),
            }
        });
    }
    // A pointer into a global or static array, at a constant byte offset
    // from the array's slot: the array's name, displaced by those bytes.
    if pointer.base.is_static_storage_block()
        && let Some(expression) = state
            .locals()
            .array_objects_with_slot_in(&pointer.base)
            .into_iter()
            .find_map(|(name, _, slot)| {
                crate::instrumentation::record_deterministic_work(1);
                let (OffsetView::Constant(at), OffsetView::Constant(start)) =
                    (pointer.offset.view(), slot.offset.view())
                else {
                    return None;
                };
                let bytes = u32::try_from(at.checked_sub(start)?).ok()?;
                let base = ProgramExpression::Variable(surface_local_name(name));
                Some(if bytes == 0 {
                    base
                } else {
                    ProgramExpression::PointerOffsetBytes {
                        pointer: Box::new(base),
                        bytes: bytes.into(),
                    }
                })
            })
    {
        return Some(expression);
    }
    if let (AddressBase::Symbolic(variable), OffsetView::Constant(0)) =
        (&pointer.base, pointer.offset.view())
        && let Some(name) = proof_binder_name(*variable)
    {
        return Some(ProgramExpression::Variable((name).into()));
    }
    if let Some(field) = synthesize_owned_pointer_field(pointer, state) {
        return contract_expression_to_program_expression(&field);
    }
    // A pointer read from a struct field spells as that field.
    if let Some(read) = pointer.as_loaded_value() {
        if let OffsetView::Constant(bytes) = read.displacement.view()
            && bytes != 0
        {
            let base = pointer.with_offset(AddressOffset::constant(0));
            return Some(ProgramExpression::PointerOffsetBytes {
                pointer: Box::new(synthesize_surface_pointer(
                    &base,
                    parameter_binding,
                    state,
                    bound_variables,
                )?),
                bytes: u32::try_from(bytes).ok()?.into(),
            });
        }
        if !matches!(read.displacement.view(), OffsetView::Constant(0)) {
            return None;
        }
        // A field spelling reads this state; historical reads need their
        // recorded selector before entering this C-only source fragment.
        let defining_address = pointer_read_address_in_state(pointer, state)?;
        // A pointer loaded from a static scalar slot has the declared name
        // and type of that very slot, including its original pointee type.
        if let Some(name) = state.locals().name_for_slot(&defining_address)
            && state
                .global_object_type(name)
                .is_some_and(ProgramType::is_object_pointer)
        {
            return Some(ProgramExpression::Variable(name.clone()));
        }
        // A resource retains an address, not its source pointer type. Recover
        // that type from the field declaration instead of assuming int32*;
        // byte pointers must round-trip through their actual field load.
        let field = synthesize_parameter_field_load_matching(
            &read.defining_address,
            None,
            parameter_binding,
            state,
        )
        .or_else(|| {
            synthesize_local_field_load_matching(
                &read.defining_address,
                None,
                parameter_binding,
                state,
            )
        })
        .or_else(|| {
            Some(SyntaxTerm::ProgramExpression(
                ProgramExpression::TypedLoad {
                    pointer: Box::new(synthesize_surface_pointer(
                        &read.defining_address,
                        parameter_binding,
                        state,
                        bound_variables,
                    )?),
                    value_type: ProgramType::Pointer,
                    volatile: false,
                    pointee_constant: false,
                    access_class: None,
                    source: Default::default(),
                },
            ))
        })?;
        return contract_expression_to_program_expression(&field);
    }
    if !parameter_binding.arguments.iter().any(|argument| {
        argument
            .pointer_literal()
            .is_some_and(|base| base.base == pointer.base)
    }) {
        return None;
    }
    // A pointer read from a struct field spells as that field, possibly
    // displaced; the C expression it denotes is the field's lowered load.
    contract_expression_to_program_expression(&synthesize_surface_pointer_offset(
        &pointer.offset,
        parameter_binding,
        state,
        bound_variables,
    )?)
}

/// `<call>.result` for the result of one of the running statement's call
/// steps that `matches`: the state holds only that statement's calls.
fn state_call_result(
    state: &ExecutionState,
    matches: impl Fn(&crate::kernel::ExecutionValue) -> bool,
) -> Option<SyntaxTerm> {
    let (step, _) = state.step_results.as_ref()?.iter().find(|(_, value)| {
        crate::instrumentation::record_deterministic_work(1);
        matches(value)
    })?;
    crate::surface::diagnostics::step_result_expression(*step)
}

/// A pointer equality already fixes its operands' types. Preserve that type
/// for arithmetic source operands, whose bare C `Add` otherwise carries no
/// type for its named base and can be misprinted as integer arithmetic.
/// Keep this at the value-comparison boundary: resource addresses retain
/// their existing source places and frontend layout information.
fn synthesize_pointer_equality_operand(
    value: &crate::kernel::Pointer,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    if value.is_wide() {
        return slices::raise_slice(value, parameter_binding, state, bound_variables);
    }
    if let Some(name) = pointer_names::native_name(&ProgramValue::Pointer(value.clone())) {
        return Some(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            name.into(),
        )));
    }
    let binder_addressed = binder_addressed_pointer(value, bound_variables);
    match binder_addressed {
        Some(BinderAddressed::Own(binder)) => return Some(SyntaxTerm::ProgramExpression(binder)),
        // A C local can hold exactly this value, such as the read a
        // binder's address was recovered for.
        Some(BinderAddressed::Foreign | BinderAddressed::UnnamedOwn) => {
            if let Some(local) = state
                .locals()
                .pointer_objects_in_block(&value.base)
                .find_map(|(name, held)| {
                    crate::instrumentation::record_deterministic_work(1);
                    (held == value && has_surface_iterator_binding(name))
                        .then(|| ProgramExpression::Variable(surface_local_name(name)))
                })
            {
                return Some(SyntaxTerm::ProgramExpression(local));
            }
        }
        None => {}
    }
    // A pointer converted from an integer word is the written conversion,
    // `(word) as (T *)`, unless a C local holds exactly this conversion: the
    // assignment that made it retains that local's name for it.
    if let Some(operand) = value.integer_cast_operand() {
        if let Some(local) = state
            .locals()
            .pointer_objects_in_block(&value.base)
            .find_map(|(name, held)| {
                crate::instrumentation::record_deterministic_work(1);
                (held == value && has_surface_iterator_binding(name))
                    .then(|| ProgramExpression::Variable(surface_local_name(name)))
            })
        {
            return Some(SyntaxTerm::ProgramExpression(local));
        }
        use crate::surface::proof::raise_lower_audit::note_reason;
        // The word is unsigned; spelled from its bare bits, a 64-bit read
        // would default to `int64` and lower with a conversion.
        let root = match operand.producer_root() {
            Some(root) => root,
            None => match operand.old_form().written_integer_operand()? {
                (MachineIntegerType::UInt64, MachineOperandView::Shared(root)) => root.clone(),
                (MachineIntegerType::UInt64, MachineOperandView::Old(word)) => {
                    crate::kernel::KernelTermImport::for_exact_field_inputs()
                        .machine(MachineIntegerType::UInt64, word)
                }
                _ => unreachable!("uint64 integer address"),
            },
        };
        let bits = MachineOperandView::Shared(&root);
        let (read, format, mask_on_left) = match bits.binary() {
            Some((format, MachineBinaryOp::BitwiseAnd, [left, right]))
                if left.written_literal_bits().is_some()
                    && right.written_read_point().is_some() =>
            {
                (right.written_read_point(), format, Some(true))
            }
            Some((format, MachineBinaryOp::BitwiseAnd, [left, right]))
                if right.written_literal_bits().is_some()
                    && left.written_read_point().is_some() =>
            {
                (left.written_read_point(), format, Some(false))
            }
            _ => (bits.written_read_point(), MachineIntegerType::UInt64, None),
        };
        // The numeric read can name entry bytes at a later complete-word read.
        // The complete pointer's own domain names where the C cast occurs.
        let split_origin = read.as_ref().and_then(|(numeric, cell, kind)| {
            let origin = value.complete_word_read_origin()?;
            (origin.defining_address == *cell
                && matches!(origin.displacement.view(), OffsetView::Constant(0))
                && !numeric.is_exact_read()
                && matches!(
                    format,
                    MachineIntegerType::Int64 | MachineIntegerType::UInt64
                )
                && Some(*kind) == crate::kernel::LoadKind::of_type(format.program_type())
                && origin.point != **numeric)
                .then_some(origin)
        });
        let cast_at = |selected: &ExecutionState| {
            let Some(word) = raise_kernel_term(&root, parameter_binding, selected, bound_variables)
            else {
                note_reason(|| "integer-converted pointer: its word has no spelling".into());
                return None;
            };
            let read_at_cast = if let Some(origin) = &split_origin {
                Some(
                    synthesize_cell_place(
                        &origin.defining_address,
                        format.program_type(),
                        parameter_binding,
                        selected,
                        bound_variables,
                    )?
                    .0,
                )
            } else {
                None
            };
            synthesize_integer_pointer_cast(
                word,
                value.program_type(),
                pointee_struct_tag(value),
                mask_on_left,
                read_at_cast,
            )
        };
        let cast = match &split_origin {
            Some(origin)
                if state
                    .program_point()
                    .pointer_read_point(&origin.defining_address)
                    != origin.point =>
            {
                synthesize_at_read_origin(&origin.point, state, cast_at)
            }
            _ => cast_at(state),
        };
        if cast.is_none() {
            note_reason(|| {
                "integer-converted pointer: its word is not a C expression at one point".into()
            });
        }
        return cast;
    }
    let address_read = value
        .address()
        .as_loaded_value()
        .filter(|read| matches!(read.displacement.view(), OffsetView::Constant(0)));
    // A load is one load at every pointer type; the value being raised is
    // this decoding of it, at the type it was decoded at.
    if let Some(read) = address_read {
        return synthesize_point_read(
            &read.point,
            &read.defining_address,
            value.program_type(),
            parameter_binding,
            state,
            bound_variables,
        );
    }
    // The address routes would name the binder, whose name lowers to the
    // binder's own pointer.
    match binder_addressed {
        Some(BinderAddressed::Foreign) => {
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                "pointer at a proof binder's address with another provenance: no retained form spells it"
                    .into()
            });
            return None;
        }
        Some(BinderAddressed::UnnamedOwn) => {
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                "proof binder's own pointer: no live name holds it".into()
            });
            return None;
        }
        _ => {}
    }
    if let Some(local) = exact_pointer_holder(value, state) {
        return Some(SyntaxTerm::ProgramExpression(local));
    }
    let mut expression = synthesize_pointer_equality_address(
        value.address(),
        value.program_type(),
        parameter_binding,
        state,
        bound_variables,
    )?;
    // A literal can carry the complete admitted pointer. Rebuilding it from
    // the address alone discards its declaration's qualifiers and domain.
    if let SyntaxTerm::ProgramExpression(ProgramExpression::Value(held)) = &mut expression
        && held
            .value()
            .pointer()
            .is_some_and(|p| p.address() == value.address())
    {
        *held = ProgramValue::Pointer(value.clone()).into();
    }
    Some(expression)
}

/// A historic read's point wraps the complete cast, which Surface parses
/// as a C expression at that point. A literal mask can move with the read.
/// The struct a pointer's declared object class names, which a written
/// conversion spells as `(struct tag *)`.
fn pointee_struct_tag(pointer: &crate::kernel::Pointer) -> Option<String> {
    match pointer.object_class()? {
        crate::kernel::effective_type::CAccessClass::Struct(class) => Some(class.tag().to_string()),
        _ => None,
    }
}

fn synthesize_integer_pointer_cast(
    word: SyntaxTerm,
    target_type: ProgramType,
    pointee_struct: Option<String>,
    mask_on_left: Option<bool>,
    read_at_cast: Option<SyntaxTerm>,
) -> Option<SyntaxTerm> {
    let (read, mask) = match (word, mask_on_left) {
        (SyntaxTerm::BitwiseAnd(left, right), Some(true)) => (*right, Some((left, true))),
        (SyntaxTerm::BitwiseAnd(left, right), Some(false)) => (*left, Some((right, false))),
        (word, _) => (word, None),
    };
    let cast = |read| {
        let word = match mask {
            Some((mask, true)) => SyntaxTerm::BitwiseAnd(mask, Box::new(read)),
            Some((mask, false)) => SyntaxTerm::BitwiseAnd(Box::new(read), mask),
            None => read,
        };
        let operand = crate::surface::lowering::contract_expression_as_program_expression(&word)?;
        // The node the parser builds for the written cast, so the raised
        // cast lowers as the written one does.
        let Some(pointee_struct) = pointee_struct.clone() else {
            return Some(crate::surface::lowering::click_cast_term(
                word,
                target_type,
                false,
                false,
            ));
        };
        Some(crate::surface::lowering::contract_c_unary(
            word,
            ProgramExpression::Cast {
                expression: Box::new(operand),
                target_type,
                integer_mode: crate::kernel::IntegerCastMode::Standard,
                pointee_struct_size: None,
                pointee_struct: Some(pointee_struct),
                pointee_volatile: false,
                pointee_constant: false,
                explicit_qualification: false,
            },
        ))
    };
    if let Some(read_at_cast) = read_at_cast {
        return cast(read_at_cast);
    }
    match read {
        SyntaxTerm::At {
            selector,
            expression,
        } => Some(SyntaxTerm::At {
            selector,
            expression: Box::new(cast(*expression)?),
        }),
        SyntaxTerm::Old(expression) => Some(SyntaxTerm::Old(Box::new(cast(*expression)?))),
        read => cast(read),
    }
}

fn synthesize_pointer_equality_address(
    pointer: &Address,
    program_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let expression =
        synthesize_surface_pointer_expression(pointer, parameter_binding, state, bound_variables)?;
    let mut inner = &expression;
    while let SyntaxTerm::At { expression, .. } | SyntaxTerm::Old(expression) = inner {
        inner = expression;
    }
    if matches!(
        inner,
        SyntaxTerm::ProgramExpression(ProgramExpression::Add(..) | ProgramExpression::Subtract(..))
            | SyntaxTerm::Add(..)
            | SyntaxTerm::Subtract(..)
    ) {
        synthesize_observation_operand(expression, program_type)
    } else {
        spelled_at_character_view(expression, program_type)
    }
}

fn is_materialized_address(pointer: &Address) -> bool {
    matches!(&pointer.base, AddressBase::AutomaticLocal { binding, .. } if binding.is_temporary())
}

fn synthesize_materialized_result(pointer: &Address) -> Option<SyntaxTerm> {
    SYNTHESIS_RECORDED_POINTS.with(|points| {
        points
            .borrow()
            .as_ref()?
            .produced_address_expression(pointer)
    })
}

/// `byte_offset(expression, bytes)`, inside any program point selector,
/// as the parser builds it.
fn synthesize_byte_offset(expression: SyntaxTerm, bytes: u32) -> Option<SyntaxTerm> {
    Some(match expression {
        SyntaxTerm::At {
            selector,
            expression,
        } => SyntaxTerm::At {
            selector,
            expression: Box::new(synthesize_byte_offset(*expression, bytes)?),
        },
        SyntaxTerm::Old(expression) => {
            SyntaxTerm::Old(Box::new(synthesize_byte_offset(*expression, bytes)?))
        }
        expression => crate::surface::lowering::byte_offset_term(expression, bytes),
    })
}

fn synthesize_surface_pointer_expression(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    crate::surface::proof::raise_lower_audit::spelling(
        || crate::surface::proof::raise_lower_audit::term_head("pointer", &pointer),
        || {
            synthesize_surface_pointer_expression_unaudited(
                pointer,
                parameter_binding,
                state,
                bound_variables,
            )
        },
    )
}

fn synthesize_surface_pointer_expression_unaudited(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let raised = synthesize_surface_pointer_expression_routes(
        pointer,
        parameter_binding,
        state,
        bound_variables,
    );
    if raised.is_none() {
        crate::surface::proof::raise_lower_audit::note_reason(|| {
            let variant = |text: String| {
                text.split(|c: char| !c.is_alphanumeric())
                    .next()
                    .unwrap_or("")
                    .to_string()
            };
            format!(
                "pointer unspelled: base {}, offset {}",
                variant(format!("{:?}", pointer.base)),
                variant(format!("{:?}", pointer.offset))
            )
        });
    }
    if raised.is_none()
        && let Some(read) = pointer.as_loaded_value()
    {
        // Audit only: say what kind of loaded pointer no route spelled.
        crate::surface::proof::raise_lower_audit::note_reason(|| {
            SYNTHESIS_RECORDED_POINTS.with(|slot| {
                let slot = slot.borrow();
                let points = slot.as_ref();
                if let Some(id) = read.point.read_version_id() {
                    let named = points.is_some_and(|points| points.point_name(id).is_some());
                    return format!(
                        "pointer load at a point: {}",
                        if named {
                            "its point is named, no route spelled it"
                        } else {
                            "its version point has no name"
                        }
                    );
                }
                let recorded =
                    points.is_some_and(|points| points.point_naming_read(&read.point).is_some());
                format!(
                    "pointer load at a snapshot: memory matches {} recorded point (read site: {})",
                    if recorded { "a" } else { "no" },
                    if read.point.read_site().is_some() {
                        "yes"
                    } else {
                        "no"
                    }
                )
            })
        });
    }
    raised
}

fn synthesize_surface_pointer_expression_routes(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    // One frame per pointer across both pointer routes: an offset that
    // asks for this pointer again, through either route, is refused.
    let _pointer_frame =
        SurfacePointerFrame::enter(pointer, parameter_binding, state, bound_variables)?;
    let _frame = SurfaceSynthesisFrame::enter("pointer-expression")?;
    // A slice's data pointer is `s.as_ptr()` of the slice that names it.
    if let Some(data) =
        slices::slice_data_pointer(pointer, parameter_binding, state, bound_variables)
    {
        return Some(data);
    }
    // A call's prepared parameter object is `R.parameter(name)`, which
    // lowers to the object's address as an aggregate local does.
    if let Some(object) = prepared_parameter_object(pointer) {
        return Some(object);
    }
    if matches!(pointer.offset.view(), OffsetView::Constant(0))
        && let Some((name, pointer_type)) =
            crate::surface::proof_diagnostics::render::c_library_pointer_name(pointer)
    {
        return Some(SyntaxTerm::QualifiedC {
            name,
            lowered: ProgramExpression::value(ProgramValue::typed_pointer(
                pointer.clone(),
                pointer_type,
            )),
        });
    }
    if let Some(read) = pointer.as_loaded_value()
        && let Some((base, value_type)) = synthesize_copied_parameter_pointer(&read, state)
    {
        if matches!(read.displacement.view(), OffsetView::Constant(0)) {
            return Some(base);
        }
        let origin = pointer.with_offset(AddressOffset::constant(0));
        let width = value_type.pointee_type()?.byte_width();
        let index = synthesis_element_index(pointer, &origin, width)?;
        let index = pointer_indices::raise(
            index.operand_view(),
            parameter_binding,
            state,
            bound_variables,
        )?;
        return Some(SyntaxTerm::Add(Box::new(base), Box::new(index)));
    }
    // A pointer load nested in an address has no type of its own: it raises
    // through the place that names it (field, static slot, parameter), at
    // that declaration's type, object or function pointer, or as
    // `load<Pointer>(cell)` where none does (`design/loads.md`, "Raising").
    if let Some(read) = pointer.as_loaded_value()
        && read.identity.is_point_named()
    {
        let (base, spelled_type) = synthesize_spelled_point_read(
            &read.point,
            &read.defining_address,
            ProgramType::Pointer,
            parameter_binding,
            state,
            bound_variables,
        )?;
        if matches!(read.displacement.view(), OffsetView::Constant(0)) {
            return Some(base);
        }
        let origin = pointer.with_offset(AddressOffset::constant(0));
        // Element arithmetic at the declaration's pointee width.
        if let Some(width) = spelled_type
            .pointee_type()
            .map(ProgramType::byte_width)
            .filter(|width| *width != 0)
            && let Some(index) = synthesis_element_index(pointer, &origin, width)
        {
            let index = pointer_indices::raise(
                index.operand_view(),
                parameter_binding,
                state,
                bound_variables,
            )?;
            return Some(SyntaxTerm::Add(Box::new(base), Box::new(index)));
        }
        // The address holds a byte displacement: a constant one is
        // `byte_offset`, and a scaled index steps a pointer of its stride.
        if let OffsetView::Constant(bytes) = read.displacement.view() {
            return synthesize_byte_offset(base, u32::try_from(bytes).ok()?);
        }
        let stride = match read.displacement.view() {
            OffsetView::Int32Scaled { byte_width, .. }
            | OffsetView::Int64Scaled { byte_width, .. } => byte_width,
            _ => return None,
        };
        // `read.displacement` is the pointer's offset from its load base,
        // the same offset `synthesis_element_index` divides by
        // the stride below: the load base is the undisplaced `origin`.
        let stride_type = match stride {
            1 => ProgramType::UInt8Pointer,
            2 => ProgramType::UInt16Pointer,
            4 => ProgramType::UInt32Pointer,
            8 => ProgramType::UInt64Pointer,
            16 => ProgramType::UInt128Pointer,
            _ => return None,
        };
        let index = synthesis_element_index(pointer, &origin, stride as u32)?;
        let index = pointer_indices::raise(
            index.operand_view(),
            parameter_binding,
            state,
            bound_variables,
        )?;
        let base = synthesize_observation_operand(base, stride_type)?;
        return Some(SyntaxTerm::Add(Box::new(base), Box::new(index)));
    }
    if matches!(
        pointer.offset.view(),
        OffsetView::Int32Scaled { byte_width: 1, .. }
            | OffsetView::Int64Scaled { byte_width: 1, .. }
    ) && let Some(read) = pointer.as_loaded_value()
        && !read.identity.is_point_named()
    {
        // The raw read's address carrier has no pointee type. Its stored
        // displacement is in bytes, so reproduce it with a byte pointer.
        let origin = pointer.with_offset(AddressOffset::constant(0));
        let cell = pointer_read_address_in_state(&origin, state)?;
        let cell = synthesize_surface_pointer_expression(
            &cell,
            parameter_binding,
            state,
            bound_variables,
        )?;
        let base = synthesize_memory_load(cell, ProgramType::UInt8Pointer);
        let index = synthesis_element_index(pointer, &origin, 1)?;
        let index = pointer_indices::raise(
            index.operand_view(),
            parameter_binding,
            state,
            bound_variables,
        )?;
        return Some(SyntaxTerm::Add(Box::new(base), Box::new(index)));
    }
    // A pointer a pure function returns is that call: its base retains the
    // function and the arguments it was applied to. A kernel-internal
    // function (`$...`) has no Surface spelling.
    if let (AddressBase::PureFunctionApplication(application), OffsetView::Constant(0)) =
        (&pointer.base, pointer.offset.view())
        && !application.name().starts_with('$')
    {
        return synthesize_surface_call(
            application.name(),
            application.arguments(),
            parameter_binding,
            state,
            bound_variables,
        );
    }
    if let Some(region) = SYNTHESIS_RECORDED_POINTS
        .with(|points| points.borrow().as_ref()?.read_event_naming_pointer(pointer))
    {
        return Some(SyntaxTerm::RegionResult(region));
    }
    if let Some(expression) = SYNTHESIS_RECORDED_POINTS.with(|points| {
        points
            .borrow()
            .as_ref()?
            .produced_address_expression(pointer)
    }) {
        return Some(expression);
    }
    if let Some(field) = synthesize_owned_pointer_field(pointer, state) {
        return Some(field);
    }
    if let Some((selector, recorded)) = recorded_point_of_pointer_read(pointer, state) {
        let expression = synthesize_surface_pointer_expression(
            pointer,
            parameter_binding,
            &recorded,
            bound_variables,
        )?;
        return Some(SyntaxTerm::At {
            selector,
            expression: Box::new(expression),
        });
    }
    if let Some(pointer) =
        synthesize_surface_pointer_in_frame(pointer, parameter_binding, state, bound_variables)
    {
        if let ProgramExpression::Variable(name) = &pointer
            && let Some(result) = synthesize_call_capture(state, name)
        {
            return Some(result);
        }
        // `synthesize_surface_pointer` names a program parameter or local,
        // never the contract result: one named like a Click value is
        // `program::name`, as the load route above spells it.
        return Some(program_operand(pointer));
    }
    // An element whose index only a recorded point names, `p + at(L, i)`,
    // has no program-expression spelling; it is the Surface sum.
    if let Some(sum) = parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
        .find_map(|(parameter, argument)| {
            parameter_element_pointer(
                pointer,
                parameter,
                argument,
                parameter_binding,
                state,
                bound_variables,
            )
        })
    {
        return Some(sum);
    }
    // The same through a pointer local, as the locals route above spells
    // it when the index is a program expression.
    if let Some((name, base, Ok(element_width))) = derivation_holder(pointer, state)
        && let Some(sum) = named_element_pointer(
            pointer,
            base.address(),
            element_width,
            name,
            parameter_binding,
            state,
            bound_variables,
        )
    {
        return Some(sum);
    }
    if let Some(expression) =
        call_result_pointer_expression(pointer, parameter_binding, state, bound_variables)
    {
        return Some(expression);
    }
    if parameter_binding.arguments.iter().any(|argument| {
        argument
            .pointer_literal()
            .is_some_and(|base| base.base == pointer.base)
    }) && let Some(offset) = synthesize_surface_pointer_offset(
        &pointer.offset,
        parameter_binding,
        state,
        bound_variables,
    ) {
        return Some(offset);
    }
    synthesize_state_pointer_expression(pointer, parameter_binding, bound_variables)
        .or_else(|| {
            synthesize_entry_pointer_expression(pointer, parameter_binding, state, bound_variables)
        })
        .or_else(|| {
            synthesize_recorded_pointer_expression(pointer, parameter_binding, bound_variables)
        })
        .or_else(|| {
            // A pointer a constant number of bytes past one that has a
            // spelling: that spelling, offset in bytes. Last, so no pointer
            // another route spells (a field, an element) changes.
            let OffsetView::Constant(bytes) = pointer.offset.view() else {
                return None;
            };
            let bytes = u32::try_from(bytes).ok().filter(|bytes| *bytes != 0)?;
            let origin = pointer.with_offset(AddressOffset::constant(0));
            let base = synthesize_surface_pointer_expression(
                &origin,
                parameter_binding,
                state,
                bound_variables,
            )?;
            synthesize_byte_offset(base, bytes)
        })
}

/// A pointer read from the call's private parameter object is named by
/// that call and field: the object is the prepared argument the caller
/// passes as that parameter, `R.parameter(name)`. Like a local it is read in
/// the current state; a read in another recorded memory is spelled at the
/// point that holds it.
fn synthesize_copied_parameter_pointer(
    read: &crate::kernel::LoadedPointerView,
    state: &ExecutionState,
) -> Option<(SyntaxTerm, ProgramType)> {
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let points = slot.borrow();
        let points = points.as_ref()?;
        let object = read
            .defining_address
            .with_offset(AddressOffset::constant(0));
        let name =
            crate::kernel::BindingName::from(object.base.prepared_argument_binding()?.clone());
        let (region, parameter, layout) = points.prepared_parameter(&name)?;
        let field = layout.fields().iter().find(|field| {
            let field_type = field.program_type();
            field_type.is_pointer()
                && object.offset_by_layout(field.offset()) == read.defining_address
        })?;
        let value_type = field.program_type();
        let term = SyntaxTerm::Field {
            pointee_struct: None,
            base: Box::new(SyntaxTerm::RegionParameter {
                region,
                name: parameter,
            }),
            field: field.name().to_owned(),
            field_type: None,
            lowered: typed_load_expression(
                owner_field_pointer(&ProgramExpression::Variable(name.clone()), field.offset()),
                value_type,
            ),
            offset_bytes: field.offset(),
        };
        if crate::kernel::interned_storage_of(state.memory())?.read_identity()
            == read.point.seen_memory().read_identity()
        {
            return Some((term, value_type));
        }
        let (selector, _) = points.point_naming_read(&read.point)?;
        Some((
            SyntaxTerm::At {
                selector: selector.clone(),
                expression: Box::new(term),
            },
            value_type,
        ))
    })
}

/// `at(point, e)` for a pointer no nearer state names, at a recorded point
/// where a local held a pointer into its block: the point that introduced
/// the value, found by the block in one index range.
fn synthesize_recorded_pointer_expression(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let candidates = SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let slot = slot.borrow();
        let points = slot.as_ref()?;
        Some(
            points
                .points_holding_address_base(&pointer.base)
                .map(|(selector, state)| (selector.clone(), state.clone()))
                .collect::<Vec<_>>(),
        )
    })?;
    candidates.into_iter().find_map(|(selector, state)| {
        let expression =
            synthesize_surface_pointer(pointer, parameter_binding, &state, bound_variables)?;
        if let ProgramExpression::Variable(name) = &expression
            && let Some(result) = SYNTHESIS_RECORDED_POINTS.with(|slot| {
                slot.borrow().as_ref()?.call_capture_expression(
                    name,
                    state.locals().get(name)?,
                    Some(&selector),
                )
            })
        {
            return Some(result);
        }
        Some(SyntaxTerm::At {
            selector,
            expression: Box::new(SyntaxTerm::ProgramExpression(expression)),
        })
    })
}

/// `old(e)` for a pointer the entry state names and this state does not.
/// The entry scope is cleared for the inner synthesis, so it never nests.
fn synthesize_entry_pointer_expression(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let _ = state;
    let entry = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())?;
    let _cleared = SynthesisEntryScope(SYNTHESIS_ENTRY_STATE.with(|slot| slot.replace(None)));
    let expression =
        synthesize_surface_pointer_expression(pointer, parameter_binding, &entry, bound_variables)?;
    Some(SyntaxTerm::Old(Box::new(expression)))
}

/// A pointer value read from a struct field, whose block is the read itself
/// as a loaded pointer to a heap object is, spelled `local->field` where this
/// state, or failing that the state state as `at(<selector>, ..)`,
/// registers that read.
fn synthesize_loaded_pointer_value(
    pointer: &crate::kernel::Pointer,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    let at_state = |state: &ExecutionState| {
        let address = pointer_read_address_in_state(pointer.address(), state)?;
        synthesize_struct_field_load(&address, pointer.program_type(), parameter_binding, state)
    };
    at_state(state)
        .or_else(|| {
            let (retained_state, selector) =
                SYNTHESIS_REFERENCE_STATE.with(|slot| slot.borrow().clone())?;
            let expression = at_state(&retained_state)?;
            Some(SyntaxTerm::At {
                selector,
                expression: Box::new(expression),
            })
        })
        .or_else(|| {
            let (selector, recorded) = recorded_point_of_pointer_read(pointer.address(), state)?;
            Some(SyntaxTerm::At {
                selector,
                expression: Box::new(at_state(&recorded)?),
            })
        })
}

/// The recorded point whose memory holds the pointer read `pointer` is,
/// when `state` does not read it. The read is checked there with the
/// kernel's naming law, as [`pointer_read_address_in_state`] decides it.
fn recorded_point_of_pointer_read(
    pointer: &Address,
    state: &ExecutionState,
) -> Option<(ProgramPointSelector, ExecutionState)> {
    if !matches!(pointer.offset.view(), OffsetView::Constant(0)) {
        return None;
    }
    enum Origin {
        Memory(crate::kernel::SharedMemory),
        Point(crate::kernel::ProgramPoint),
    }
    let origin = match &pointer.base {
        AddressBase::Symbolic(variable) => {
            Origin::Memory(crate::kernel::registered_load_for_variable(variable)?.0)
        }
        AddressBase::Load(_) => Origin::Point(pointer.as_loaded_value()?.point),
        _ => return None,
    };
    use crate::surface::proof::raise_lower_audit::note_reason;
    if pointer_read_address_in_state(pointer, state).is_some() {
        note_reason(|| {
            "pointer load at a snapshot: the current state reads it, no current route spelled it"
                .to_string()
        });
        return None;
    }
    // Read at the recorded point that names it.
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let slot = slot.borrow();
        let points = slot.as_ref()?;
        let (selector, recorded) = match &origin {
            Origin::Memory(memory) => points.point_reading_memory(memory)?,
            Origin::Point(point) => points.point_naming_read(point)?,
        };
        if pointer_read_address_in_state(pointer, recorded).is_none() {
            note_reason(|| {
                "pointer load at a snapshot: the recorded point with its memory does not read it"
                    .to_string()
            });
            return None;
        }
        Some((selector.clone(), recorded.clone()))
    })
}

/// The source spelling of a scalar model-field variable: `o.size` where the
/// current state's instance holds it at that field, and otherwise the
/// spelling its mint gives it (`spell_minted_model_field`).
fn synthesize_scalar_model_field(variable: Variable, state: &ExecutionState) -> Option<SyntaxTerm> {
    let origin = model_field_origin_on_path(variable, state)?;
    // The current state holds the value where its last recorded move put it;
    // the earlier states read below hold it where it was minted.
    let field_at = |holder: &crate::kernel::model_fields::ModelFieldHolder,
                    state: &ExecutionState| {
        let owner = holder.owner.as_ref()?;
        let instance = state.resource_instance_at_path(holder.identity, &[])?;
        if scalar_model_field_variable(instance.fields(), holder.field_index)? != variable {
            return None;
        }
        // The field's declared C type, as the parser's elaboration records it.
        let crate::kernel::ResourceFieldType::Program(interface_type) =
            instance.schema().fields().get(holder.field_index)?.1
        else {
            return None;
        };
        Some(SyntaxTerm::ResourceField(ResourceFieldAccess {
            owner: owner.to_string(),
            resource_name: instance.name().to_string(),
            identity: holder.identity.into(),
            children: vec![],
            field: holder.field.to_string(),
            field_index: holder.field_index,
            click_type: Some(ClickType::Program(
                crate::surface::generics::interface_type_from_program_type(interface_type),
            )),
            point_scoped: false,
        }))
    };
    if let Some(field) = field_at(&current_holder_in_scope(&origin), state) {
        return Some(field);
    }
    spell_minted_model_field(&origin, |holder, state| field_at(holder, state))
}

fn scalar_model_field_variable(
    fields: &crate::kernel::ResourceFieldValues,
    index: usize,
) -> Option<Variable> {
    if let Some(slot) = fields.retained_program_slot(index)
        && MachineIntegerType::from_program_type(slot.program_type()).is_some()
        && let Some(root) = slot.root()
        && let crate::kernel::KernelTermNode::Variable(variable) = root.node()
    {
        return Some(*variable);
    }

    let value = fields.get(index)?.as_program_value()?;
    if matches!(value, ProgramValue::PointerInteger(_)) {
        return None;
    }
    MachineIntegerType::from_program_type(value.program_type())?;
    crate::kernel::proof::term_rewrite::program_declaration_variable(value)
}

/// The instance field that holds a model-field value in the state being
/// read, spelled by the binder that names that instance in the proof's
/// current scope. Raising outside a proof has no scope and keeps the
/// holder's own spelling.
fn current_holder_in_scope(
    origin: &crate::kernel::model_fields::ModelFieldOrigin,
) -> crate::kernel::model_fields::ModelFieldHolder {
    let mut holder = origin.current_holder();
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        if let Some(points) = slot.borrow().as_ref() {
            holder.owner = points
                .scope_names()
                .name_of(holder.identity)
                .map(std::sync::Arc::from);
        }
    });
    holder
}

/// The spelling of a model-field value the state being read no longer
/// holds, decided by the mint that introduced it: `old(o.f)` for a
/// contract-entry mint, `at(<call>.exit, o.f)` for a call's mint, and
/// `at(<point>, o.f)` at the loop head or join it was minted at. One name
/// lookup, and `field_at` confirms in O(1) that the state there holds this
/// very value; otherwise the raise is refused with a reason naming why.
/// Outside a contract entry, the instance is spelled by the binder that named
/// it in the proof scope recorded at that point.
fn spell_minted_model_field(
    origin: &crate::kernel::model_fields::ModelFieldOrigin,
    field_at: impl Fn(
        &crate::kernel::model_fields::ModelFieldHolder,
        &ExecutionState,
    ) -> Option<SyntaxTerm>,
) -> Option<SyntaxTerm> {
    use crate::kernel::model_fields::ModelMint;
    let refuse = |reason: &'static str| {
        crate::surface::proof::raise_lower_audit::note_reason(|| reason.to_string());
        None
    };
    match &origin.minted_by {
        // A contract-entry value is read at the entry, as `old`.
        ModelMint::ContractEntry { .. } => {
            let minted = origin.minted_holder();
            let field =
                SYNTHESIS_ENTRY_STATE.with(|slot| field_at(&minted, slot.borrow().as_ref()?));
            match field {
                Some(field) => Some(SyntaxTerm::Old(Box::new(field))),
                None => refuse("model field: the contract entry it was minted at does not hold it"),
            }
        }
        ModelMint::Refinement => refuse("model field: a refinement mint records no point"),
        minted_by => {
            let Some(mint) = origin.mint_id else {
                return refuse("model field: its mint drew no fresh value");
            };
            SYNTHESIS_RECORDED_POINTS.with(|slot| {
                let points = slot.borrow();
                let Some((selector, state)) = points
                    .as_ref()
                    .and_then(|points| points.minted_point(mint))
                else {
                    crate::surface::proof::raise_lower_audit::note_reason(|| {
                        format!(
                            "model field: no recorded transition of this path made its {minted_by:?} mint"
                        )
                    });
                    return None;
                };
                let Some(owner) = points
                    .as_ref()
                    .and_then(|points| points.scope_binder_at(&selector, origin.identity))
                else {
                    crate::surface::proof::raise_lower_audit::note_reason(|| {
                        format!(
                            "model field: no proof binder names its instance at `{}`, where its {minted_by:?} mint is named",
                            crate::surface::diagnostics::describe_program_point_selector(&selector)
                        )
                    });
                    return None;
                };
                let holder = crate::kernel::model_fields::ModelFieldHolder {
                    identity: origin.identity,
                    field: origin.field.clone(),
                    field_index: origin.field_index,
                    owner: Some(std::sync::Arc::from(owner)),
                };
                let Some(field) = field_at(&holder, state) else {
                    crate::surface::proof::raise_lower_audit::note_reason(|| {
                        format!(
                            "model field: the state named `{}` by its {minted_by:?} mint does not hold it",
                            crate::surface::diagnostics::describe_program_point_selector(&selector)
                        )
                    });
                    return None;
                };
                Some(SyntaxTerm::At {
                    selector,
                    expression: Box::new(field),
                })
            })
        }
    }
}

/// The `at(<selector>, e)` spelling of a pointer the current state cannot
/// name but the state state can, such as a call's `old(p->kid)` read at
/// that call's entry. The state scope is cleared for the inner synthesis,
/// so the state spelling never nests.
fn synthesize_state_pointer_expression(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let (retained_state, selector) =
        SYNTHESIS_REFERENCE_STATE.with(|slot| slot.borrow().clone())?;
    let _cleared =
        SynthesisReferenceStateScope(SYNTHESIS_REFERENCE_STATE.with(|slot| slot.replace(None)));
    let expression = synthesize_surface_pointer_expression(
        pointer,
        parameter_binding,
        &retained_state,
        bound_variables,
    )?;
    Some(SyntaxTerm::At {
        selector,
        expression: Box::new(expression),
    })
}

/// A float load states its width with an existing pointer cast. This keeps the
/// spelling exact even when the available address name is a byte pointer.
fn raise_float_read(
    read: &crate::kernel::KernelMemoryRead,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let (point, address) = read.parts();
    if point.read_version_id().is_some() {
        return synthesize_at_program_point(point, state, |state| {
            let place = raise_float_read_place(
                address,
                value_type,
                parameter_binding,
                state,
                bound_variables,
            )?;
            Some(SyntaxTerm::Exact(Box::new(place)))
        });
    }
    let memory = point.seen_memory();
    // Float producers retain the raw state, rather than the integer load's
    // canonical selection. Spelling must reproduce that same producer input.
    let reads_state = |state: &ExecutionState| {
        crate::kernel::intern_memory_ref(state.memory()).arena_id() == memory.arena_id()
    };
    if !reads_state(state) {
        if let Some(entry) = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())
            && reads_state(&entry)
        {
            return Some(SyntaxTerm::Old(Box::new(raise_float_read(
                read,
                value_type,
                parameter_binding,
                &entry,
                bound_variables,
            )?)));
        }
        let (selector, recorded) = SYNTHESIS_RECORDED_POINTS.with(|slot| {
            let slot = slot.borrow();
            let points = slot.as_ref()?;
            let (selector, recorded) = points.point_reading_memory(&memory)?;
            reads_state(recorded).then(|| (selector.clone(), recorded.clone()))
        })?;
        return Some(SyntaxTerm::At {
            selector,
            expression: Box::new(raise_float_read(
                read,
                value_type,
                parameter_binding,
                &recorded,
                bound_variables,
            )?),
        });
    }
    raise_float_read_place(
        address,
        value_type,
        parameter_binding,
        state,
        bound_variables,
    )
}

fn raise_float_read_place(
    address: &crate::kernel::SharedAddress,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let pointer = synthesize_surface_pointer(
        address.written().expect("retained read address"),
        parameter_binding,
        state,
        bound_variables,
    )?;
    Some(SyntaxTerm::Index(
        Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::Cast {
            expression: Box::new(ProgramExpression::Cast {
                expression: Box::new(pointer),
                target_type: ProgramType::VoidPointer,
                integer_mode: crate::kernel::IntegerCastMode::Standard,
                pointee_struct: None,
                pointee_struct_size: None,
                pointee_volatile: false,
                pointee_constant: false,
                explicit_qualification: false,
            }),
            target_type: match value_type {
                ProgramType::Float32 => ProgramType::Float32Pointer,
                ProgramType::Float64 => ProgramType::Float64Pointer,
                _ => unreachable!("float read type"),
            },
            integer_mode: crate::kernel::IntegerCastMode::Standard,
            pointee_struct: None,
            pointee_struct_size: None,
            pointee_volatile: false,
            pointee_constant: false,
            explicit_qualification: false,
        })),
        Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::value(
            int32(0),
        ))),
    ))
}

/// The source spelling of an algebraic value: a held instance's model field
/// as `instance.field`, from the origin the state's path recorded for it and
/// the instance the state holds under that identity, and a constructor as
/// `Type::Variant(fields)`. Historical fields use their recorded introduction
/// point; a candidate is admitted only after it re-lowers exactly.
fn synthesize_surface_algebraic(
    term: &crate::kernel::AlgebraicTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    crate::surface::proof::raise_lower_audit::spelling(
        || crate::surface::proof::raise_lower_audit::term_head("algebraic", &term),
        || synthesize_surface_algebraic_unaudited(term, parameter_binding, state, bound_variables),
    )
}

fn synthesize_surface_algebraic_unaudited(
    term: &crate::kernel::AlgebraicTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let _frame = SurfaceSynthesisFrame::enter("algebraic")?;
    if let crate::kernel::AlgebraicTermNode::Variable(variable) = &term.node
        && let Some(name) = folds::scoped_binder_name(folds::BinderCarrier::Algebraic, *variable)
    {
        return Some(name.reference());
    }
    match &term.node {
        crate::kernel::AlgebraicTermNode::If { .. } => {
            let root = crate::kernel::KernelTermImport::default().algebraic(term);
            raise_kernel_term(&root, parameter_binding, state, bound_variables)
        }
        crate::kernel::AlgebraicTermNode::Match { .. } => {
            let matched = crate::kernel::KernelMatch::import_algebraic(
                &mut crate::kernel::KernelTermImport::default(),
                term,
            )?;
            matches::raise_match(&matched, parameter_binding, state, bound_variables)
        }

        crate::kernel::AlgebraicTermNode::Variable(variable)
            if let Some(name) = bound_variables.get(variable) =>
        {
            Some(name.reference())
        }
        crate::kernel::AlgebraicTermNode::PureFunctionApplication { name, arguments } => {
            synthesize_surface_call(name, arguments, parameter_binding, state, bound_variables)
        }
        crate::kernel::AlgebraicTermNode::Variable(variable) => {
            if let Some(name) = proof_binder_name(*variable) {
                return Some(name.reference());
            }
            let matches_variable = |value: &crate::kernel::ExecutionValue| {
                use crate::kernel::{
                    ExecutionValue, KernelTermNode, KernelType, PureFunctionArgument,
                };
                if !matches!(value.program_type(), ProgramType::Parameter(_)) {
                    return false;
                }
                let matches_written = |held: &ProgramValue| matches!(held, ProgramValue::Parameter(held) if held.as_ref() == term);
                match value {
                    ExecutionValue::Native(held) => matches_written(held),
                    ExecutionValue::Shared(root) => {
                        let root = match root.node() {
                            KernelTermNode::ProgramParameter { operand } => operand,
                            _ => root,
                        };
                        if let (KernelType::Algebraic(ty), KernelTermNode::Variable(held)) =
                            (root.ty(), root.node())
                        {
                            return ty == &term.algebraic_type && held == variable;
                        }
                        matches!(
                            root.written_argument(),
                            Some(PureFunctionArgument::Value(held)) if matches_written(held)
                        )
                    }
                }
            };
            // A parameter's own algebraic value is spelled by its name.
            if let Some((parameter, _)) = parameter_binding
                .parameters
                .iter()
                .zip(parameter_binding.arguments)
                .find(|(_, argument)| {
                    matches!(argument, ProgramExpression::Value(value) if matches_variable(value.value()))
                })
            {
                return Some(program_operand(ProgramExpression::Variable(
                    crate::surface::surface_parameter_binding(parameter.binding_name()),
                )));
            }
            // A value a call returned is spelled by its call.
            if let Some(result) = state_call_result(state, matches_variable) {
                return Some(result);
            }
            if let Some(region) = SYNTHESIS_RECORDED_POINTS
                .with(|slot| slot.borrow().as_ref()?.call_result_naming_algebraic(term))
            {
                return Some(SyntaxTerm::RegionResult(region));
            }
            // A value a local holds, a Rust local of an enum, a `Vec` or a
            // library iterator, is spelled by that local: now, or at the
            // state the goal reads.
            let held_by = |state: &ExecutionState| {
                state
                    .locals()
                    .names_holding_algebraic(term)
                    .first()
                    .map(|name| {
                        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                            surface_local_name(name),
                        ))
                    })
            };
            if let Some(local) = held_by(state) {
                return Some(local);
            }
            if let Some(local) = SYNTHESIS_REFERENCE_STATE.with(|slot| {
                let slot = slot.borrow();
                let (state, selector) = slot.as_ref()?;
                Some(SyntaxTerm::At {
                    selector: selector.clone(),
                    expression: Box::new(held_by(state)?),
                })
            }) {
                return Some(local);
            }
            let origin = model_field_origin_on_path(*variable, state)?;
            // As for a scalar field: the current state holds the value where
            // its last recorded move put it, earlier states where it was minted.
            let field_at = |holder: &crate::kernel::model_fields::ModelFieldHolder,
                            state: &ExecutionState| {
                let owner = holder.owner.as_ref()?;
                let instance = state.resource_instance_at_path(holder.identity, &[])?;
                let held = instance.fields().get(holder.field_index)?;
                let exact = match held {
                    crate::kernel::ResourceFieldValue::Algebraic(value) => value == term,
                    crate::kernel::ResourceFieldValue::Program(ProgramValue::Parameter(value)) => {
                        value.as_ref() == term
                    }
                    _ => false,
                };
                exact.then_some(())?;
                Some(SyntaxTerm::ResourceField(ResourceFieldAccess {
                    owner: owner.to_string(),
                    resource_name: instance.name().to_string(),
                    identity: holder.identity.into(),
                    children: vec![],
                    field: holder.field.to_string(),
                    field_index: holder.field_index,
                    click_type: Some(ClickType::Algebraic(surface_algebraic_type(
                        &term.algebraic_type,
                    )?)),
                    point_scoped: false,
                }))
            };
            if let Some(field) = field_at(&current_holder_in_scope(&origin), state) {
                return Some(field);
            }
            spell_minted_model_field(&origin, |holder, state| field_at(holder, state))
        }

        crate::kernel::AlgebraicTermNode::MemoryLoad { point, pointer }
            if point.read_version_id().is_some() =>
        {
            synthesize_point_algebraic_read(
                &term.algebraic_type,
                point,
                pointer,
                parameter_binding,
                state,
                bound_variables,
            )
        }
        // The value a reference parameter refers to is spelled `*r`.
        crate::kernel::AlgebraicTermNode::MemoryLoad { pointer, .. } => parameter_binding
            .parameters
            .iter()
            .zip(parameter_binding.arguments)
            .find(|(_, argument)| {
                argument
                    .pointer_literal()
                    .is_some_and(|value| value.address() == pointer.as_ref())
            })
            .map(|(parameter, _)| {
                SyntaxTerm::ProgramExpression(ProgramExpression::Load(Box::new(
                    ProgramExpression::Variable(crate::surface::surface_parameter_binding(
                        parameter.binding_name(),
                    )),
                )))
            })
            .or_else(|| synthesize_held_value_local(term, pointer, state))
            .or_else(|| synthesize_recorded_held_value_local(term, pointer)),
        crate::kernel::AlgebraicTermNode::Constructor { .. } => {
            let root = crate::kernel::KernelTermImport::for_exact_field_inputs().algebraic(term);
            raise_kernel_term(&root, parameter_binding, state, bound_variables)
        }
    }
}

/// The Surface application of a kernel datatype at its type arguments.
fn surface_algebraic_type(
    algebraic_type: &crate::kernel::AlgebraicType,
) -> Option<AlgebraicTypeApplication> {
    Some(AlgebraicTypeApplication {
        rigid: algebraic_type.rigid,
        name: algebraic_type.name.clone(),
        arguments: algebraic_type
            .arguments
            .iter()
            .map(super::pure_theorems::click_type_from_algebraic_value_type)
            .collect::<Result<_, _>>()
            .ok()?,
    })
}

/// A call's prepared parameter object, by its address: the call's
/// `R.parameter(name)`, which lowers to the object as a local does.
fn prepared_parameter_object(slot: &Address) -> Option<SyntaxTerm> {
    if !matches!(slot.offset.view(), OffsetView::Constant(0)) {
        return None;
    }
    let binding = slot.base.prepared_argument_binding()?;
    binding.call_parameter()?;
    let name = crate::kernel::BindingName::from(binding.clone());
    SYNTHESIS_RECORDED_POINTS.with(|points| {
        let (region, parameter, _) = points.borrow().as_ref()?.prepared_parameter(&name)?;
        Some(SyntaxTerm::RegionParameter {
            region,
            name: parameter,
        })
    })
}
