//! The environment a contract or proof-side expression is read in: the
//! values and array references in scope at a state, the state a selector
//! names, and the pointer-offset spelling contract-lowered ranges share with
//! kernel execution. Nothing here evaluates an expression; that is the
//! kernel's, through the elaborated spec form.

use super::*;
use crate::kernel::constant_u32;
use crate::kernel::{OffsetTree, OffsetView};
use crate::surface::diagnostics::describe_program_point_ref;

pub(in crate::surface) fn array_refs_at_point(
    array_refs: &ClickArrayRefs,
    point: &crate::kernel::ProgramPoint,
) -> ClickArrayRefs {
    array_refs
        .iter()
        .map(|(name, array_ref)| {
            (
                name.clone(),
                ClickArrayRef {
                    point: point.clone(),
                    pointer: array_ref.pointer.clone(),
                    element_type: array_ref.element_type,
                },
            )
        })
        .collect()
}

pub(in crate::surface) fn contract_environment_at_state(
    parameter_values: &ProgramValueBindings,
    array_refs: &ClickArrayRefs,
    state: &ExecutionState,
) -> (ProgramValueBindings, ClickArrayRefs) {
    let mut values = parameter_values.clone();
    for (name, value) in state.locals().object_values() {
        if let Some(name) = state.locals().active_source_name(name) {
            values.insert_retained(name.to_owned(), value.clone().into_value());
        }
    }

    let point = state.program_point();
    let mut state_array_refs = array_refs_at_point(array_refs, &point);
    // A parameter's array reference is read through the variable, exactly as
    // its value is above. `array_refs` was built from the caller's arguments,
    // so after the body assigns a pointer parameter it still holds the entry
    // pointer while `values` holds the current one; a pure function or theorem
    // argument naming that parameter then read two different pointers under
    // one name.
    for (name, value) in state.locals().object_values() {
        let Some(source_name) = state.locals().active_source_name(name) else {
            continue;
        };
        if let Some(pointer) = value.pointer()
            && let Some(array_ref) = state_array_refs.get_mut(source_name)
        {
            array_ref.pointer = pointer.address().clone();
        }
    }
    for (name, value, element_type) in state.locals().array_object_values() {
        let Some(source_name) = state.locals().active_source_name(name) else {
            continue;
        };
        let ProgramValue::Pointer(pointer) = value.clone() else {
            unreachable!("local array values are pointers")
        };
        // File-scope arrays remain in the state even when a parameter hides
        // their name. They must not replace that parameter's current value.
        if pointer.base.is_global_block() && parameter_values.contains_key(source_name) {
            continue;
        }
        values.insert(source_name.to_owned(), value);
        state_array_refs.insert(
            source_name.to_owned(),
            ClickArrayRef {
                point: point.clone(),
                pointer: pointer.address().clone(),
                element_type,
            },
        );
    }
    (values, state_array_refs)
}

/// [`contract_environment_at_state`] restricted to `names`: the same entry for
/// each named parameter or local, read by indexed lookups, so building it
/// costs the names a proposition mentions rather than every parameter and
/// local in scope. Without a parameter index, every parameter is read.
pub(in crate::surface) fn contract_environment_for_names(
    parameter_binding: ParameterBinding<'_>,
    names: &BTreeSet<String>,
    state: &ExecutionState,
) -> Result<(ProgramValueBindings, ClickArrayRefs), ClickError> {
    let mut values = parameter_values_named(parameter_binding, names)?;
    let point = state.program_point();
    let mut array_refs = array_refs_for_values(parameter_binding, &values, &point);
    for name in names {
        crate::instrumentation::record_deterministic_work(1);
        if let Some(value) = state.locals().get(name) {
            // As in `contract_environment_at_state`, a parameter's array
            // reference follows the variable's current pointer.
            if let Some(pointer) = value.pointer()
                && let Some(array_ref) = array_refs.get_mut(name)
            {
                array_ref.pointer = pointer.address().clone();
            }
            values.insert_retained(name.clone(), value.clone().into_value());
        } else if let Some((value, element_type)) = state.locals().array_object_value(name) {
            let ProgramValue::Pointer(pointer) = &value else {
                unreachable!("local array values are pointers")
            };
            if pointer.base.is_global_block() && values.contains_key(name) {
                continue;
            }
            array_refs.insert(
                name.clone(),
                ClickArrayRef {
                    point: point.clone(),
                    pointer: pointer.address().clone(),
                    element_type,
                },
            );
            values.insert(name.clone(), value);
        }
    }
    Ok((values, array_refs))
}

pub(in crate::surface) fn selected_program_state<'a>(
    selector: &ProgramPointSelector,
    function_entry_state: &'a ExecutionState,
    recorded_states: &'a RecordedStates,
) -> Result<&'a ExecutionState, String> {
    match selector {
        ProgramPointSelector::ProgramPoint(ProgramPointRef {
            region: CodeRegionRef::Function,
            kind: ProgramPointKind::Entry,
        }) => Ok(function_entry_state),
        ProgramPointSelector::ProgramPoint(point @ ProgramPointRef {
            region:
                CodeRegionRef::Region(_)
                | CodeRegionRef::Loop(_)
                | CodeRegionRef::Label(_),
            ..
        }) => recorded_states.get(selector).ok_or_else(|| {
            recorded_states
                .unavailable_point_refusal(selector)
                .unwrap_or_else(|| format!(
                    "no symbolic state was recorded for `{}`; run `step()` across that statement before using it in `at(...)`",
                    describe_program_point_ref(point)
                ))
        }),
        ProgramPointSelector::ProgramPoint(
            point @ ProgramPointRef {
                region: CodeRegionRef::Path(_),
                ..
            },
        ) => {
            let region = recorded_states.source_point(point)?;
            recorded_states.get(selector).ok_or_else(|| {
                if let Some(refusal) = recorded_states
                    .unavailable_point_refusal(&ProgramPointSelector::ProgramPoint(region.clone()))
                {
                    return refusal;
                }
                format!(
                    "no symbolic state was recorded for `{}`, which is `{}`; run `step()` across that statement before using it in `at(...)`",
                    describe_program_point_ref(point),
                    crate::surface::diagnostics::describe_program_point_ref_as_recorded(&region)
                )
            })
        }
        ProgramPointSelector::ProgramPoint(point) => Err(format!(
            "`at({}, ...)` is not supported in concrete evaluation yet",
            describe_program_point_ref(point)
        )),
    }
}

pub(in crate::surface) fn contract_array_ref_element_type(
    array_refs: &ClickArrayRefs,
    expression: &SyntaxTerm,
) -> Option<ProgramType> {
    match expression {
        SyntaxTerm::Binding(name)
        | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::BindingName::Named(name),
        ))
        | SyntaxTerm::ProgramBinding(name) => {
            array_refs.get(name).map(|array_ref| array_ref.element_type)
        }
        SyntaxTerm::Old(expression) | SyntaxTerm::Exact(expression) => {
            contract_array_ref_element_type(array_refs, expression)
        }
        SyntaxTerm::At { expression, .. } => {
            contract_array_ref_element_type(array_refs, expression)
        }
        SyntaxTerm::Add(left, right) => contract_array_ref_element_type(array_refs, left)
            .or_else(|| contract_array_ref_element_type(array_refs, right)),
        SyntaxTerm::Subtract(left, _) => contract_array_ref_element_type(array_refs, left),
        _ => None,
    }
}

pub(in crate::surface) fn retained_value_matches_click_type(
    value: &crate::kernel::ExecutionValue,
    interface_type: InterfaceType,
) -> bool {
    if let Some(ty) = value.pointer_type() {
        return fixed_value_type_matches(ty, true, interface_type);
    }
    if let Some(native) = value.native_payload() {
        return program_value_matches_click_type(native, interface_type);
    }
    fixed_value_type_matches(
        value.program_type(),
        value.pointer().is_some(),
        interface_type,
    )
}

pub(in crate::surface) fn program_value_matches_click_type(
    value: &ProgramValue,
    interface_type: InterfaceType,
) -> bool {
    let value = value.numeric_value();
    fixed_value_type_matches(
        value.program_type(),
        matches!(value, ProgramValue::Pointer(_)),
        interface_type,
    )
}

fn fixed_value_type_matches(ty: ProgramType, pointer: bool, interface_type: InterfaceType) -> bool {
    let target = interface_type.to_kernel_type();
    if pointer {
        // A slice is a wide pointer of exactly its slice type.
        return if matches!(
            interface_type,
            InterfaceType::ParameterPointer(_) | InterfaceType::Slice(_)
        ) {
            ty == target
        } else {
            interface_type.is_pointer() && ty.pointer_types_compatible(target)
        };
    }
    ty == target
        && (crate::kernel::MachineIntegerType::from_program_type(ty).is_some()
            || matches!(
                ty,
                ProgramType::Bool
                    | ProgramType::Float32
                    | ProgramType::Float64
                    // A value of an abstract type, `v: T`.
                    | ProgramType::Parameter(_)
            ))
}

/// The built-in allocation authority is byte-addressed independently of the
/// pointer type used by the C caller. Its public declaration keeps the
/// historical `int32*` spelling, but allocator contracts may name any
/// modeled data pointer (including `void *` and pointer-to-pointer storage).
pub(in crate::surface) fn resource_value_matches_allocation_pointer(
    value: &crate::kernel::ExecutionValue,
) -> bool {
    value.pointer().is_some_and(|pointer| {
        let ty = pointer.program_type();
        ty == ProgramType::VoidPointer || ty.pointee_type().is_some()
    })
}

/// An `allocation` byte count: an `int32` or a `uint64` allocation size
/// (`design/heap-allocation-sizes.md`, D4).
pub(in crate::surface) fn resource_value_matches_allocation_size(
    value: &crate::kernel::ExecutionValue,
) -> bool {
    matches!(
        value.program_type(),
        ProgramType::Int32 | ProgramType::UInt64
    )
}

#[cfg(test)]
pub(in crate::surface) fn offset_pointer_by_int32_elements(
    pointer: Address,
    elements: OldMachineTerm,
) -> Address {
    offset_pointer_by_elements(pointer, elements, 4)
}

pub(in crate::surface) fn offset_pointer_by_elements(
    pointer: Address,
    elements: OldMachineTerm,
    element_width: u32,
) -> Address {
    // Contract and execution indices retain the same shared structure,
    // including a loaded index's state and read kind. The common producer
    // unwraps transitional registered names before constructing that index.
    let mut discarded_facts = crate::kernel::ExecutionFacts::new();
    let elements = crate::kernel::canonicalized_offset_index_term(elements, &mut discarded_facts);
    pointer.with_offset(add_pointer_offset(
        pointer.offset.clone(),
        scale_int32_offset(elements, i64::from(element_width)),
    ))
}

pub(in crate::surface) fn add_pointer_offset(
    left: AddressOffset,
    right: AddressOffset,
) -> AddressOffset {
    let constant = |offset: &AddressOffset| match offset.view() {
        OffsetView::Constant(value) => Some(value),
        _ => None,
    };
    match (constant(&left), constant(&right)) {
        (Some(left), Some(right)) => AddressOffset::constant(left + right),
        (Some(0), _) => right,
        (_, Some(0)) => left,
        _ => AddressOffset::raw_add(left, right),
    }
}

pub(in crate::surface) fn scale_int32_offset(
    value: OldMachineTerm,
    byte_width: i64,
) -> AddressOffset {
    match value {
        literal_word if let Some(value) = literal_word.written_word32_bits() => {
            AddressOffset::constant((constant_u32(value) as i32 as i64) * byte_width)
        }
        value => AddressOffset::scaled_int32_node(value, byte_width),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn globals(unrelated: usize) -> ExecutionState {
        let arrays = std::iter::once("bytes".to_string())
            .chain((0..unrelated).map(|i| format!("other_{i}")))
            .map(|name| {
                crate::kernel::GlobalArray::new_with_kernel_name(
                    &name,
                    &name,
                    ProgramType::UInt8,
                    2,
                    vec![crate::kernel::uint8(0); 2],
                )
            })
            .collect();
        let function = crate::kernel::ProgramFunction::new(
            ProgramType::Void,
            "shadow",
            vec![],
            crate::kernel::ProgramStatement::Skip,
        )
        .with_global_arrays(arrays);
        crate::kernel::program_function_entry_state(&ExecutionState::new(), &function, &[]).unwrap()
    }

    fn assert_bytes(
        values: &ProgramValueBindings,
        arrays: &ClickArrayRefs,
        value: &ProgramValue,
        element_type: ProgramType,
    ) {
        assert_eq!(values.get("bytes"), Some(value));
        let ProgramValue::Pointer(pointer) = value else {
            unreachable!()
        };
        assert_eq!(arrays["bytes"].pointer, *pointer.address());
        assert_eq!(arrays["bytes"].element_type, element_type);
    }

    #[test]
    fn parameter_array_binding_hides_global_and_follows_reassignment() {
        let state = globals(0);
        let value = ProgramValue::typed_pointer(
            Address::new("parameter-bytes".into(), AddressOffset::constant(0)),
            ProgramType::Int32Pointer,
        );
        let parameters = [crate::languages::interface::ImportedParameter::new(
            InterfaceType::Int32Pointer,
            "bytes".into(),
            None,
        )];
        let arguments = [ProgramExpression::value(value.clone())];
        let binding = ParameterBinding::new(&parameters, &arguments);
        let values = ProgramValueBindings::from([("bytes".to_string(), value.clone())]);
        let arrays = array_refs_for_parameters(&parameters, &values, &state.program_point());
        let names = BTreeSet::from(["bytes".to_string()]);
        let reassigned = ProgramValue::typed_pointer(
            Address::new("reassigned-bytes".into(), AddressOffset::constant(0)),
            ProgramType::Int32Pointer,
        );
        for (state, expected) in [
            (state.clone(), value),
            (
                state.clone().with_local("bytes", reassigned.clone()),
                reassigned,
            ),
        ] {
            let (all_values, all_arrays) = contract_environment_at_state(&values, &arrays, &state);
            assert_bytes(&all_values, &all_arrays, &expected, ProgramType::Int32);
            let (named_values, named_arrays) =
                contract_environment_for_names(binding, &names, &state).unwrap();
            assert_bytes(&named_values, &named_arrays, &expected, ProgramType::Int32);
        }
        // Without a shadowing parameter, the same name still denotes the global.
        let expected = ProgramValue::typed_pointer(
            SymbolicMemory::global_pointer("bytes"),
            ProgramType::UInt8Pointer,
        );
        let (values, arrays) =
            contract_environment_at_state(&ProgramValueBindings::new(), &BTreeMap::new(), &state);
        assert_bytes(&values, &arrays, &expected, ProgramType::UInt8);
        let (values, arrays) =
            contract_environment_for_names(ParameterBinding::default(), &names, &state).unwrap();
        assert_bytes(&values, &arrays, &expected, ProgramType::UInt8);
    }

    #[test]
    fn float_argument_types_preserve_their_width() {
        let single = crate::kernel::float32(OldMachineTerm::var(Variable(41501)));
        let double = crate::kernel::float64(OldMachineTerm::var(Variable(41502)));
        assert!(program_value_matches_click_type(
            &single,
            InterfaceType::Float32
        ));
        assert!(program_value_matches_click_type(
            &double,
            InterfaceType::Float64
        ));
        assert!(!program_value_matches_click_type(
            &single,
            InterfaceType::Float64
        ));
        assert!(!program_value_matches_click_type(
            &double,
            InterfaceType::Float32
        ));
        assert!(!program_value_matches_click_type(
            &single,
            InterfaceType::Int32
        ));
        assert!(!program_value_matches_click_type(
            &double,
            InterfaceType::Int64(syntax::LongRank::Long)
        ));
    }

    mod scaling_tests {
        include!("../../scaling_tests/surface/lowering/contract_environment.rs");
    }
}
