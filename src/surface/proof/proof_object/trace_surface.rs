//! Source names for the individual values in a rejected child argument.
//! This is presentation, never proof authority.

use super::*;

const MAX_TRACE_FACT_DEPTH: usize = 24;
const MAX_TRACE_STATES: usize = 32;

impl Proof<'_> {
    pub(super) fn trace_pointer_pair(
        &self,
        left: &Address,
        right: &Address,
    ) -> Option<[crate::surface::proof_trace::PointerTraceView; 2]> {
        let view = self.execution_fixed_state_view()?;
        let locals = self.proof_local_values();
        let fact = Proposition::condition_is(
            crate::kernel::StoredConditionTerm::address_equal(left, right),
            true,
        );
        let surface = crate::kernel::search::ProofSearch::available_surface_fact(
            self,
            view.surface_propositions,
            &fact,
        )
        .or_else(|| {
            let reversed = Proposition::condition_is(
                crate::kernel::StoredConditionTerm::address_equal(right, left),
                true,
            );
            crate::kernel::search::ProofSearch::available_surface_fact(
                self,
                view.surface_propositions,
                &reversed,
            )
        });
        let surface = surface.or_else(|| {
            self.branch_execution()?;
            crate::kernel::search::ProofSearch::available_surface_fact(
                self,
                view.surface_propositions,
                &fact,
            )
        });
        let hints = match &surface {
            Some(SyntaxProposition::Comparison { left, right, .. }) => vec![left, right],
            _ => vec![],
        };
        let recent = view.fixed_state.recorded_states.recent(MAX_TRACE_STATES);
        let function = match self.context.as_ref() {
            ProofContext::Execution(context) => Some(context.parsed_function),
            _ => None,
        };
        let name = |pointer: &Address| {
            use crate::surface::proof_trace::{PointerTraceView, pointer_definition};
            if pointer == &Address::null() {
                return Some(PointerTraceView {
                    text: "0".into(),
                    retained_state: None,
                });
            }
            // Proof-local values are immutable, unlike C locals. A direct
            // name for a value does not move a memory read to the current state.
            let immutable_name = locals
                .iter()
                .find_map(|(name, expression)| match expression {
                    SyntaxTerm::ProgramExpression(ProgramExpression::Value(literal_value))
                        if let Some(value) = literal_value.value().pointer()
                            && value.address() == pointer =>
                    {
                        Some(name.clone())
                    }
                    _ => None,
                });
            if let Some(text) = immutable_name {
                return Some(PointerTraceView {
                    text: text.to_string(),
                    retained_state: None,
                });
            }
            let definition = pointer_definition(pointer)?;
            let (read_point, address, _) = definition.borrowed_read_descriptor()?;
            let states = recent.iter().filter(|(_, state)| {
                // A version can identify the bytes without identifying the
                // lexical view that gave the pointer base its name. Use an
                // unqualified field spelling only in the defining view.
                state
                    .memory()
                    .same_storage_roots(read_point.seen_memory().memory())
                    && (read_point.read_version_id().is_none()
                        || state.program_point().names_exact_read(read_point))
            });
            let matching: Vec<_> = states.collect();
            let point = matching.first().map(|(selector, _)| {
                crate::surface::diagnostics::describe_program_point_selector(selector)
            });
            // A checked field spelling through an immutable proof local is
            // usable even when the defining state has no retained C locals.
            // Check the field's address and pointer type, not merely its text.
            for hint in &hints {
                if let Some(text) = immutable_field_hint(hint, address, &locals) {
                    return Some(PointerTraceView {
                        text: text.to_string(),
                        retained_state: Some((read_point.clone(), point)),
                    });
                }
            }
            for (selector, state) in matching {
                let (parameters, arguments) =
                    crate::surface::diagnostics::local_naming_tables_with_source(state, function);
                if let Some(text) = crate::surface::diagnostics::diagnostic_source_pointer_cell(
                    address,
                    ParameterBinding::new(&parameters, &arguments),
                    None,
                ) {
                    return Some(PointerTraceView {
                        text: text.to_string(),
                        retained_state: Some((
                            read_point.clone(),
                            Some(
                                crate::surface::diagnostics::describe_program_point_selector(
                                    selector,
                                ),
                            ),
                        )),
                    });
                }
            }
            // A local can still name this address in another recorded state.
            // Qualify that base separately; do not pretend that the local's
            // state is the state from which the field value was read.
            for (selector, state) in recent.iter() {
                let (parameters, arguments) =
                    crate::surface::diagnostics::local_naming_tables_with_source(state, function);
                let base_point =
                    crate::surface::diagnostics::describe_program_point_selector(selector);
                if let Some(text) = crate::surface::diagnostics::diagnostic_source_pointer_cell(
                    address,
                    ParameterBinding::new(&parameters, &arguments),
                    Some(&base_point),
                ) {
                    return Some(PointerTraceView {
                        text: text.to_string(),
                        retained_state: Some((read_point.clone(), point)),
                    });
                }
            }
            None
        };
        Some([name(left)?, name(right)?])
    }
}

fn immutable_field_hint(
    expression: &SyntaxTerm,
    address: &Address,
    locals: &BinderMap<SyntaxTerm>,
) -> Option<String> {
    let mut expression = expression;
    for _ in 0..MAX_TRACE_FACT_DEPTH {
        match expression {
            SyntaxTerm::At {
                expression: inner, ..
            }
            | SyntaxTerm::Old(inner) => expression = inner,
            _ => break,
        }
    }
    let SyntaxTerm::Field {
        base,
        field,
        offset_bytes,
        lowered,
        ..
    } = expression
    else {
        return None;
    };
    let ProgramExpression::TypedLoad { value_type, .. } = lowered else {
        return None;
    };
    if !value_type.is_pointer() {
        return None;
    }
    let (name, base) = match base.as_ref() {
        SyntaxTerm::Binding(name)
        | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::BindingName::Named(name),
        )) => {
            let base = locals.get(name)?.pointer_literal()?;
            (SurfaceBinder::from(name), base)
        }
        // Checked surface forms substitute model binders with their exact
        // values. Recover the immutable binder before spelling the field.
        SyntaxTerm::ProgramExpression(ProgramExpression::Value(literal_value))
            if let Some(base) = literal_value.value().pointer() =>
        {
            let (name, _) = locals
                .iter()
                .find(|(_, value)| value.pointer_literal() == Some(base))?;
            (name.clone(), base)
        }
        _ => return None,
    };
    let expected = base.address().offset_by_layout(*offset_bytes);
    (expected.base == address.base
        && crate::kernel::offsets_have_same_canonical_form(&expected.offset, &address.offset))
    .then(|| crate::surface::diagnostics::describe_field_place(&name.to_string(), field))
}

#[cfg(test)]
mod pointer_trace_tests {
    use super::*;

    #[test]
    fn field_hint_recovers_substituted_immutable_binders_only_at_their_exact_address() {
        let base = Address::symbolic(Variable(990001));
        let value = ProgramValue::typed_pointer(base.clone(), ProgramType::Int32Pointer);
        let local = SyntaxTerm::ProgramExpression(ProgramExpression::value(value.clone()));
        let locals: BinderMap<_> = (BTreeMap::from([("zid".to_string(), local.clone())])).into();
        let hint = |base_expression, value_type| SyntaxTerm::Field {
            pointee_struct: None,
            base: Box::new(base_expression),
            field: "left".into(),
            field_type: None,
            offset_bytes: 8.into(),
            lowered: ProgramExpression::TypedLoad {
                pointer: Box::new(ProgramExpression::value(value.clone())),
                value_type,
                volatile: false,
                pointee_constant: false,
                access_class: None,
                source: Default::default(),
            },
        };
        let address = base.offset_by_bytes(8);
        let substituted = hint(local.clone(), ProgramType::Int32Pointer);
        assert_eq!(
            immutable_field_hint(&substituted, &address, &locals),
            Some("zid->left".into())
        );
        assert_eq!(
            immutable_field_hint(&substituted, &base.offset_by_bytes(16), &locals),
            None
        );
        assert_eq!(
            immutable_field_hint(&hint(local, ProgramType::UInt64), &address, &locals),
            None
        );
        assert_eq!(
            immutable_field_hint(&substituted, &address, &BinderMap::new()),
            None
        );
        let reassigned: BinderMap<_> = (BTreeMap::from([(
            "zid".to_string(),
            SyntaxTerm::ProgramExpression(ProgramExpression::value(ProgramValue::typed_pointer(
                Address::symbolic(Variable(990002)),
                ProgramType::Int32Pointer,
            ))),
        )]))
        .into();
        assert_eq!(
            immutable_field_hint(&substituted, &address, &reassigned),
            None
        );
        // A C-local spelling is not enough to make it an immutable binder.
        assert_eq!(
            immutable_field_hint(
                &hint(
                    SyntaxTerm::ProgramBinding("zid".into()),
                    ProgramType::Int32Pointer
                ),
                &address,
                &locals
            ),
            None
        );
    }
}
