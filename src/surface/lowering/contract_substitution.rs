use super::*;
use std::borrow::Cow;
use std::sync::Arc;

pub(in crate::surface) fn unfold_surface_predicates(
    predicate_environment: &PredicateEnvironment,
    proposition: &SyntaxProposition,
    selected_definitions: &[String],
) -> Result<SyntaxProposition, String> {
    for name in selected_definitions {
        if predicate_environment.get(name).is_none() {
            return Err(format!("unknown predicate `{name}`"));
        }
    }

    unfold_selected_predicates_in_proposition(
        predicate_environment,
        &|name| selected_definitions.contains(name),
        proposition,
        &mut BTreeSet::new(),
        false,
    )
}

pub(in crate::surface) fn unfold_click_predicates_in_proposition_with_active(
    predicate_environment: &PredicateEnvironment,
    selected_definitions: &[String],
    proposition: &SyntaxProposition,
    active: &mut BTreeSet<String>,
) -> Result<SyntaxProposition, String> {
    unfold_selected_predicates_in_proposition(
        predicate_environment,
        &|name| {
            selected_definitions
                .iter()
                .any(|predicate| predicate == name)
        },
        proposition,
        active,
        true,
    )
}

/// Uses the caller's membership index without exporting its unfolding history.
pub(in crate::surface) fn unfold_selected_predicates_in_proposition(
    predicate_environment: &PredicateEnvironment,
    selected: &impl Fn(&String) -> bool,
    proposition: &SyntaxProposition,
    active: &mut BTreeSet<String>,
    recursive: bool,
) -> Result<SyntaxProposition, String> {
    match proposition {
        SyntaxProposition::Value(expression) => {
            let reduced = lambdas::reduce_head_fully(expression)?;
            if let SyntaxTerm::Proposition(body) = reduced.as_ref() {
                unfold_selected_predicates_in_proposition(
                    predicate_environment,
                    selected,
                    body,
                    active,
                    recursive,
                )
            } else {
                Ok(SyntaxProposition::Value(reduced.into_owned()))
            }
        }

        SyntaxProposition::PredicateCall { name, arguments } if selected(name) => {
            if !active.insert(name.clone()) {
                return Err(format!("recursive unfold of predicate `{name}`"));
            }
            let definition = predicate_environment
                .get(name)
                .ok_or_else(|| format!("unknown predicate `{name}`"))?;
            let unfolded = instantiate_click_predicate_definition(definition, arguments)?;
            let unfolded = if recursive {
                unfold_selected_predicates_in_proposition(
                    predicate_environment,
                    selected,
                    &unfolded,
                    active,
                    true,
                )?
            } else {
                unfolded
            };
            active.remove(name);
            Ok(unfolded)
        }
        SyntaxProposition::Comparison {
            left,
            operator,
            right,
        } => Ok(SyntaxProposition::Comparison {
            left: left.clone(),
            operator: *operator,
            right: right.clone(),
        }),
        SyntaxProposition::FloatClassification {
            expression,
            classification,
        } => Ok(SyntaxProposition::FloatClassification {
            expression: expression.clone(),
            classification: *classification,
        }),
        SyntaxProposition::Separate { left, right } => Ok(SyntaxProposition::Separate {
            left: left.clone(),
            right: right.clone(),
        }),
        SyntaxProposition::Contains { parent, child } => Ok(SyntaxProposition::Contains {
            parent: parent.clone(),
            child: child.clone(),
        }),
        SyntaxProposition::ResourceViewable { resource } => {
            Ok(SyntaxProposition::ResourceViewable {
                resource: resource.clone(),
            })
        }
        SyntaxProposition::Loadable { segment } => Ok(SyntaxProposition::Loadable {
            segment: segment.clone(),
        }),
        SyntaxProposition::Defined { expression } => Ok(SyntaxProposition::Defined {
            expression: expression.clone(),
        }),
        SyntaxProposition::IsA { class, pointer } => Ok(SyntaxProposition::IsA {
            class: class.clone(),
            pointer: pointer.clone(),
        }),
        SyntaxProposition::At {
            selector,
            proposition,
        } => Ok(SyntaxProposition::At {
            selector: selector.clone(),
            proposition: Box::new(unfold_selected_predicates_in_proposition(
                predicate_environment,
                selected,
                proposition,
                active,
                recursive,
            )?),
        }),
        SyntaxProposition::And(left, right) => Ok(SyntaxProposition::And(
            Box::new(unfold_selected_predicates_in_proposition(
                predicate_environment,
                selected,
                left,
                active,
                recursive,
            )?),
            Box::new(unfold_selected_predicates_in_proposition(
                predicate_environment,
                selected,
                right,
                active,
                recursive,
            )?),
        )),
        SyntaxProposition::Or(left, right) => Ok(SyntaxProposition::Or(
            Box::new(unfold_selected_predicates_in_proposition(
                predicate_environment,
                selected,
                left,
                active,
                recursive,
            )?),
            Box::new(unfold_selected_predicates_in_proposition(
                predicate_environment,
                selected,
                right,
                active,
                recursive,
            )?),
        )),
        SyntaxProposition::Not(body) => Ok(SyntaxProposition::Not(Box::new(
            unfold_selected_predicates_in_proposition(
                predicate_environment,
                selected,
                body,
                active,
                recursive,
            )?,
        ))),
        SyntaxProposition::Implies(left, right) => Ok(SyntaxProposition::Implies(
            Box::new(unfold_selected_predicates_in_proposition(
                predicate_environment,
                selected,
                left,
                active,
                recursive,
            )?),
            Box::new(unfold_selected_predicates_in_proposition(
                predicate_environment,
                selected,
                right,
                active,
                recursive,
            )?),
        )),
        SyntaxProposition::ForAll {
            click_type: interface_type,
            name,
            written_name,
            body,
        } => Ok(SyntaxProposition::ForAll {
            click_type: interface_type.clone(),
            name: name.clone(),
            written_name: written_name.clone(),
            body: Box::new(unfold_selected_predicates_in_proposition(
                predicate_environment,
                selected,
                body,
                active,
                recursive,
            )?),
        }),
        SyntaxProposition::Exists {
            click_type: interface_type,
            name,
            written_name,
            body,
        } => Ok(SyntaxProposition::Exists {
            click_type: interface_type.clone(),
            name: name.clone(),
            written_name: written_name.clone(),
            body: Box::new(unfold_selected_predicates_in_proposition(
                predicate_environment,
                selected,
                body,
                active,
                recursive,
            )?),
        }),
        SyntaxProposition::RangeAll {
            start,
            end,
            item,
            written_item,
            body,
        } => Ok(SyntaxProposition::RangeAll {
            start: start.clone(),
            end: end.clone(),
            item: item.clone(),
            written_item: written_item.clone(),
            body: Box::new(unfold_selected_predicates_in_proposition(
                predicate_environment,
                selected,
                body,
                active,
                recursive,
            )?),
        }),
        SyntaxProposition::RangeAny {
            start,
            end,
            item,
            written_item,
            body,
        } => Ok(SyntaxProposition::RangeAny {
            start: start.clone(),
            end: end.clone(),
            item: item.clone(),
            written_item: written_item.clone(),
            body: Box::new(unfold_selected_predicates_in_proposition(
                predicate_environment,
                selected,
                body,
                active,
                recursive,
            )?),
        }),
        SyntaxProposition::PredicateCall { name, arguments } => {
            Ok(SyntaxProposition::PredicateCall {
                name: name.clone(),
                arguments: arguments.clone(),
            })
        }
    }
}

pub(in crate::surface) fn instantiate_click_predicate_definition(
    definition: &PredicateDefinition,
    arguments: &[SyntaxTerm],
) -> Result<SyntaxProposition, String> {
    if arguments.len() != definition.parameters().len() {
        return Err(format!(
            "predicate `{}` expects {} argument(s), got {}",
            definition.name(),
            definition.parameters().len(),
            arguments.len()
        ));
    }

    // Surface-only rewriting may not carry the surrounding C type
    // environment (for example `same(value, value)`). Kernel unfolding
    // independently reconstructs and checks the concrete instance from its
    // typed arguments. Keep the generic surface body when syntax alone cannot
    // recover the instance; parameter substitution can still eliminate every
    // generic binding from bodies such as `left == right`.
    let instantiated;
    let definition = match generics::instantiate_predicate_for_surface_call(
        definition,
        arguments,
        &BTreeMap::new(),
    ) {
        Ok(value) => {
            instantiated = value;
            &instantiated
        }
        Err(_) => definition,
    };
    let substitutions = definition
        .parameters()
        .iter()
        .zip(arguments)
        // Retain the call's declared machine conversion in its surface body,
        // just as pure function unfolding does. In particular, a range bound
        // must not infer its binder type from the literal's original type.
        .map(|(parameter, argument)| {
            (
                parameter.name().to_string(),
                pure_function_parameter_argument(parameter, argument),
            )
        })
        .collect::<BTreeMap<_, _>>();
    substitute_click_proposition(definition.body(), &substitutions)
}

/// Substitutes into a proposition. A `&BTreeMap` of value substitutions
/// converts on its own; a caller whose pass also renames resource instances
/// builds a [`ContractSubstitutions`] and passes that.
///
/// Throughout the substitution family, the `_in` twin of an entry point takes
/// an already-built pass: that is what the recursion uses, and what a caller
/// holding a `&ContractSubstitutions` calls.
pub(in crate::surface) fn substitute_click_proposition<'a>(
    proposition: &SyntaxProposition,
    substitutions: impl Into<ContractSubstitutions<'a>>,
) -> Result<SyntaxProposition, String> {
    substitute_click_proposition_in(proposition, &substitutions.into())
}

pub(in crate::surface) fn substitute_click_proposition_in(
    proposition: &SyntaxProposition,
    substitutions: &ContractSubstitutions<'_>,
) -> Result<SyntaxProposition, String> {
    if substitutions.source.is_some() {
        let mut names = BTreeSet::<crate::kernel::BindingName>::new();
        collect_click_proposition_referenced_bindings(proposition, &mut names);
        let selected = substitutions.selected(names);
        return substitute_click_proposition_in(proposition, &selected);
    }

    match proposition {
        proposition @ (SyntaxProposition::At { .. }
        | SyntaxProposition::And(..)
        | SyntaxProposition::Or(..)
        | SyntaxProposition::Not(..)
        | SyntaxProposition::Implies(..)) => {
            substitute_click_proposition_logical(proposition, substitutions)
        }
        proposition => substitute_click_proposition_nonlogical(proposition, substitutions),
    }
}

#[inline(never)]
fn substitute_click_proposition_logical(
    proposition: &SyntaxProposition,
    substitutions: &ContractSubstitutions<'_>,
) -> Result<SyntaxProposition, String> {
    let mut pending = vec![(proposition, false)];
    let mut values = Vec::new();
    while let Some((proposition, finish)) = pending.pop() {
        crate::instrumentation::record_deterministic_work(1);
        if finish {
            let right = values.pop().expect("a logical child was substituted");
            let value = match proposition {
                SyntaxProposition::At { selector, .. } => SyntaxProposition::At {
                    selector: selector.clone(),
                    proposition: Box::new(right),
                },
                SyntaxProposition::Not(_) => SyntaxProposition::Not(Box::new(right)),
                SyntaxProposition::And(..)
                | SyntaxProposition::Or(..)
                | SyntaxProposition::Implies(..) => {
                    let left = values
                        .pop()
                        .expect("both logical children were substituted");
                    let (left, right) = (Box::new(left), Box::new(right));
                    match proposition {
                        SyntaxProposition::And(..) => SyntaxProposition::And(left, right),
                        SyntaxProposition::Or(..) => SyntaxProposition::Or(left, right),
                        SyntaxProposition::Implies(..) => SyntaxProposition::Implies(left, right),
                        _ => unreachable!(),
                    }
                }
                _ => unreachable!("only logical nodes have a finish frame"),
            };
            values.push(value);
            continue;
        }
        match proposition {
            SyntaxProposition::At {
                proposition: body, ..
            }
            | SyntaxProposition::Not(body) => {
                pending.push((proposition, true));
                pending.push((body, false));
            }
            SyntaxProposition::And(left, right)
            | SyntaxProposition::Or(left, right)
            | SyntaxProposition::Implies(left, right) => {
                pending.push((proposition, true));
                pending.push((right, false));
                pending.push((left, false));
            }
            proposition => values.push(substitute_click_proposition_nonlogical(
                proposition,
                substitutions,
            )?),
        }
    }
    Ok(values
        .pop()
        .expect("the selected proposition was substituted"))
}

fn substitute_click_proposition_nonlogical(
    proposition: &SyntaxProposition,
    substitutions: &ContractSubstitutions<'_>,
) -> Result<SyntaxProposition, String> {
    match proposition {
        SyntaxProposition::Value(expression) => Ok(SyntaxProposition::Value(
            substitute_contract_expression_in(expression, substitutions)?,
        )),

        SyntaxProposition::Comparison {
            left,
            operator,
            right,
        } => Ok(SyntaxProposition::Comparison {
            left: substitute_contract_expression_in(left, substitutions)?,
            operator: *operator,
            right: substitute_contract_expression_in(right, substitutions)?,
        }),
        SyntaxProposition::FloatClassification {
            expression,
            classification,
        } => Ok(SyntaxProposition::FloatClassification {
            expression: substitute_contract_expression_in(expression, substitutions)?,
            classification: *classification,
        }),
        SyntaxProposition::Separate { left, right } => Ok(SyntaxProposition::Separate {
            left: substitute_resource_subject(left, substitutions)?,
            right: substitute_resource_subject(right, substitutions)?,
        }),
        SyntaxProposition::Contains { parent, child } => Ok(SyntaxProposition::Contains {
            parent: substitute_resource_subject(parent, substitutions)?,
            child: substitute_resource_subject(child, substitutions)?,
        }),
        SyntaxProposition::ResourceViewable { resource } => {
            Ok(SyntaxProposition::ResourceViewable {
                resource: substitute_resource_subject(resource, substitutions)?,
            })
        }
        SyntaxProposition::Loadable { segment } => {
            // A saved array argument is a Surface pointer expression. Keep
            // current-memory viewability through that saved pointer rather
            // than forcing it back into a C-only segment spelling.
            match substitute_resource_subject(
                &ResourceSubject::Memory(segment.clone()),
                substitutions,
            )? {
                ResourceSubject::Memory(segment) => Ok(SyntaxProposition::Loadable { segment }),
                resource => Ok(SyntaxProposition::ResourceViewable { resource }),
            }
        }
        SyntaxProposition::Defined { expression } => Ok(SyntaxProposition::Defined {
            expression: substitute_contract_expression_in(expression, substitutions)?,
        }),
        SyntaxProposition::IsA { class, pointer } => Ok(SyntaxProposition::IsA {
            class: class.clone(),
            pointer: substitute_contract_expression_in(pointer, substitutions)?,
        }),
        SyntaxProposition::ForAll {
            click_type: interface_type,
            name,
            written_name,
            body,
        } => {
            let scoped = substitutions.without_binding(name);
            let original_name = name.clone();
            let (name, body) = prepare_click_proposition_binding_body(name, body, &scoped)?;
            Ok(SyntaxProposition::ForAll {
                click_type: interface_type.clone(),
                written_name: written_name.clone().or_else(|| {
                    (name != original_name)
                        .then(|| original_name.written().map(str::to_owned))
                        .flatten()
                }),
                name,
                body: Box::new(body),
            })
        }
        SyntaxProposition::Exists {
            click_type: interface_type,
            name,
            written_name,
            body,
        } => {
            let scoped = substitutions.without_binding(name);
            let original_name = name.clone();
            let (name, body) = prepare_click_proposition_binding_body(name, body, &scoped)?;
            Ok(SyntaxProposition::Exists {
                click_type: interface_type.clone(),
                written_name: written_name.clone().or_else(|| {
                    (name != original_name)
                        .then(|| original_name.written().map(str::to_owned))
                        .flatten()
                }),
                name,
                body: Box::new(body),
            })
        }
        SyntaxProposition::RangeAll {
            start,
            end,
            item,
            written_item,
            body,
        } => {
            let scoped = substitutions.without_binding(item);
            let original_item = item.clone();
            let (item, body) = prepare_click_proposition_binding_body(item, body, &scoped)?;
            let written_item = written_item.clone().or_else(|| {
                (item != original_item)
                    .then(|| original_item.written().map(str::to_owned))
                    .flatten()
            });
            Ok(SyntaxProposition::RangeAll {
                start: substitute_contract_expression_in(start, substitutions)?,
                end: substitute_contract_expression_in(end, substitutions)?,
                item,
                written_item,
                body: Box::new(body),
            })
        }
        SyntaxProposition::RangeAny {
            start,
            end,
            item,
            written_item,
            body,
        } => {
            let scoped = substitutions.without_binding(item);
            let original_item = item.clone();
            let (item, body) = prepare_click_proposition_binding_body(item, body, &scoped)?;
            let written_item = written_item.clone().or_else(|| {
                (item != original_item)
                    .then(|| original_item.written().map(str::to_owned))
                    .flatten()
            });
            Ok(SyntaxProposition::RangeAny {
                start: substitute_contract_expression_in(start, substitutions)?,
                end: substitute_contract_expression_in(end, substitutions)?,
                item,
                written_item,
                body: Box::new(body),
            })
        }
        SyntaxProposition::PredicateCall { name, .. }
            if crate::kernel::TerminationAtomKind::from_spelling(name).is_some() =>
        {
            Ok(proposition.clone())
        }
        SyntaxProposition::PredicateCall { name, arguments } => {
            Ok(SyntaxProposition::PredicateCall {
                name: name.clone(),
                arguments: arguments
                    .iter()
                    .map(|argument| substitute_contract_expression_in(argument, substitutions))
                    .collect::<Result<Vec<_>, _>>()?,
            })
        }
        _ => unreachable!("logical proposition dispatched to nonlogical substitution"),
    }
}

fn prepare_click_proposition_binding_body(
    binder: &SurfaceBinder,
    body: &SyntaxProposition,
    substitutions: &ContractSubstitutions<'_>,
) -> Result<(SurfaceBinder, SyntaxProposition), String> {
    if !substitutions_reference_name(substitutions, binder) {
        return Ok((
            binder.clone(),
            substitute_click_proposition_in(body, substitutions)?,
        ));
    }
    let fresh = SurfaceBinder::fresh();
    let mut scoped = substitutions.clone();
    scoped.insert_value(binder.clone(), fresh.reference());
    Ok((fresh, substitute_click_proposition_in(body, &scoped)?))
}
fn prepare_contract_expression_binding_body(
    binder: &SurfaceBinder,
    body: &SyntaxTerm,
    substitutions: &ContractSubstitutions<'_>,
) -> Result<(SurfaceBinder, SyntaxTerm), String> {
    if !substitutions_reference_name(substitutions, binder) {
        return Ok((
            binder.clone(),
            substitute_contract_expression_in(body, substitutions)?,
        ));
    }
    let fresh = SurfaceBinder::fresh();
    let mut scoped = substitutions.clone();
    scoped.insert_value(binder.clone(), fresh.reference());
    Ok((fresh, substitute_contract_expression_in(body, &scoped)?))
}
fn prepare_contract_range_fold_body(
    accumulator: &SurfaceBinder,
    item: &SurfaceBinder,
    body: &SyntaxTerm,
    substitutions: &ContractSubstitutions<'_>,
) -> Result<(SurfaceBinder, SurfaceBinder, SyntaxTerm), String> {
    let mut scoped = substitutions.clone();
    let fresh_acc = if substitutions_reference_name(substitutions, accumulator) {
        let fresh = SurfaceBinder::fresh();
        scoped.insert_value(accumulator.clone(), fresh.reference());
        fresh
    } else {
        accumulator.clone()
    };
    let fresh_item = if item == accumulator {
        fresh_acc.clone()
    } else if substitutions_reference_name(substitutions, item) {
        let fresh = SurfaceBinder::fresh();
        scoped.insert_value(item.clone(), fresh.reference());
        fresh
    } else {
        item.clone()
    };
    Ok((
        fresh_acc,
        fresh_item,
        substitute_contract_expression_in(body, &scoped)?,
    ))
}

/// Only live replacements in this arm can capture its payload binders.
fn prepare_contract_match_arm(
    arm: &AlgebraicMatchArm,
    substitutions: &ContractSubstitutions<'_>,
) -> Result<AlgebraicMatchArm, String> {
    let mut scoped = substitutions.clone();
    for name in &arm.bindings {
        scoped = scoped.without_binding(name);
    }
    let mut captures = BTreeSet::new();
    for name in contract_expression_referenced_bindings(&arm.body) {
        if let Some(references) = scoped.references.get(&name) {
            captures.extend(references.iter().cloned());
        }
    }
    let bindings = arm
        .bindings
        .iter()
        .map(|name| {
            if !captures.contains(&name.kernel_name()) {
                return name.clone();
            }
            let fresh = SurfaceBinder::fresh();
            scoped.insert_value(name.clone(), fresh.reference());
            fresh
        })
        .collect();
    Ok(AlgebraicMatchArm {
        bindings,
        body: substitute_contract_expression_in(&arm.body, &scoped)?,
        type_name: arm.type_name.clone(),
        variant: arm.variant.clone(),
    })
}

fn substitutions_reference_name(
    substitutions: &ContractSubstitutions<'_>,
    name: &SurfaceBinder,
) -> bool {
    substitutions
        .free_references
        .contains_key(&name.kernel_name())
}

pub(in crate::surface) fn rewrite_click_proposition_by_surface_equality(
    proposition: &SyntaxProposition,
    equality: &SyntaxProposition,
) -> Option<SyntaxProposition> {
    rewrite_surface_equality_candidate(proposition, equality, false)
}

/// Rewrite only the selected read when planning an alias transport.
pub(in crate::surface) fn rewrite_term_by_surface_equality(
    term: &SyntaxTerm,
    equality: &SyntaxProposition,
) -> Option<SyntaxTerm> {
    let (left, right) = surface_equality_expression_sides(equality)?;
    let (rewritten, changed) = rewrite_contract_expression_exact(term, &left, &right, false);
    changed.then_some(rewritten)
}

// A current native value can differ from its historical reading even when
// both use the same variable spelling. Offer this bounded alternative when
// the ordinary candidate does not present the checked kernel rewrite.
pub(in crate::surface) fn rewrite_surface_equality_preserving_states(
    proposition: &SyntaxProposition,
    equality: &SyntaxProposition,
) -> Option<SyntaxProposition> {
    rewrite_surface_equality_candidate(proposition, equality, true)
}

fn rewrite_surface_equality_candidate(
    proposition: &SyntaxProposition,
    equality: &SyntaxProposition,
    preserve_states: bool,
) -> Option<SyntaxProposition> {
    let (left, right) = surface_equality_expression_sides(equality)?;
    let (rewritten, changed) =
        rewrite_click_proposition_expression(proposition, &left, &right, preserve_states);
    changed.then_some(rewritten)
}

/// Views an equality recorded at a program point as an equality between two
/// expressions at that point. This is the expression-level form needed by a
/// checked rewrite: `at(s, x == y)` permits replacing `at(s, x)` with
/// `at(s, y)`, but does not permit replacing an unqualified `x`.
fn surface_equality_expression_sides(
    equality: &SyntaxProposition,
) -> Option<(SyntaxTerm, SyntaxTerm)> {
    match equality {
        SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::Equal,
            right,
        } => Some((left.clone(), right.clone())),
        SyntaxProposition::At {
            selector,
            proposition,
        } => {
            let (left, right) = surface_equality_expression_sides(proposition)?;
            Some((
                expression_at_program_point(selector, left),
                expression_at_program_point(selector, right),
            ))
        }
        _ => None,
    }
}

fn expression_at_program_point(
    selector: &ProgramPointSelector,
    expression: SyntaxTerm,
) -> SyntaxTerm {
    match expression {
        // `old` and an explicitly selected `at` are already absolute
        // states; an enclosing proposition state does not rebase them.
        SyntaxTerm::Old(_) | SyntaxTerm::At { .. } => expression,
        expression => SyntaxTerm::At {
            selector: selector.clone(),
            expression: Box::new(expression),
        },
    }
}

fn rewrite_click_proposition_expression(
    proposition: &SyntaxProposition,
    source: &SyntaxTerm,
    target: &SyntaxTerm,
    preserve_states: bool,
) -> (SyntaxProposition, bool) {
    let expression = |value: &SyntaxTerm| {
        rewrite_contract_expression_exact(value, source, target, preserve_states)
    };
    let rewrite_proposition = |value: &SyntaxProposition| {
        rewrite_click_proposition_expression(value, source, target, preserve_states)
    };
    match proposition {
        SyntaxProposition::Value(value) => {
            let (value, changed) = expression(value);
            (SyntaxProposition::Value(value), changed)
        }

        SyntaxProposition::Comparison {
            left,
            operator,
            right,
        } => {
            let (left, left_changed) = expression(left);
            let (right, right_changed) = expression(right);
            (
                SyntaxProposition::Comparison {
                    left,
                    operator: *operator,
                    right,
                },
                left_changed || right_changed,
            )
        }
        SyntaxProposition::FloatClassification {
            expression: value,
            classification,
        } => {
            let (value, changed) = expression(value);
            (
                SyntaxProposition::FloatClassification {
                    expression: value,
                    classification: *classification,
                },
                changed,
            )
        }
        SyntaxProposition::Separate { left, right } => {
            let (left, left_changed) =
                rewrite_resource_subject_exact(left, source, target, preserve_states);
            let (right, right_changed) =
                rewrite_resource_subject_exact(right, source, target, preserve_states);
            (
                SyntaxProposition::Separate { left, right },
                left_changed || right_changed,
            )
        }
        SyntaxProposition::ResourceViewable { resource } => {
            let (resource, changed) =
                rewrite_resource_subject_exact(resource, source, target, preserve_states);
            (SyntaxProposition::ResourceViewable { resource }, changed)
        }
        SyntaxProposition::Contains { parent, child } => {
            let (parent, parent_changed) =
                rewrite_resource_subject_exact(parent, source, target, preserve_states);
            let (child, child_changed) =
                rewrite_resource_subject_exact(child, source, target, preserve_states);
            (
                SyntaxProposition::Contains { parent, child },
                parent_changed || child_changed,
            )
        }
        SyntaxProposition::Loadable { segment } => {
            let ContractSegmentSurface::Range { base, start, end } = &segment.surface else {
                return (proposition.clone(), false);
            };
            // Range bases retain a C fragment even when an equality names a
            // matched model binding. Propose the same fragment substitution;
            // the caller's kernel comparison still decides whether the names
            // denote the checked pointer, including under shadowing.
            let (base, changed) = if contract_expression_as_program_expression(source).as_ref()
                == Some(&segment.base)
            {
                (target.clone(), true)
            } else {
                expression(base)
            };
            if !changed {
                return (proposition.clone(), false);
            }
            let Some(lowered_base) = contract_expression_as_program_expression(&base) else {
                return (proposition.clone(), false);
            };
            // Keep the state and both spans exactly as written. This is
            // only a proposed presentation: finish_rewrite lowers it and asks
            // the kernel to match its checked successor before retaining it.
            let mut rewritten = segment.clone();
            rewritten.base = lowered_base;
            rewritten.surface = ContractSegmentSurface::Range {
                base,
                start: start.clone(),
                end: end.clone(),
            };
            (SyntaxProposition::Loadable { segment: rewritten }, true)
        }
        SyntaxProposition::Defined { expression: value } => {
            let (value, changed) = expression(value);
            (SyntaxProposition::Defined { expression: value }, changed)
        }
        SyntaxProposition::IsA { class, pointer } => {
            let (pointer, changed) = expression(pointer);
            (
                SyntaxProposition::IsA {
                    class: class.clone(),
                    pointer,
                },
                changed,
            )
        }
        SyntaxProposition::At {
            selector,
            proposition: body,
        } => {
            let (body, changed) = rewrite_proposition(body);
            (
                SyntaxProposition::At {
                    selector: selector.clone(),
                    proposition: Box::new(body),
                },
                changed,
            )
        }
        SyntaxProposition::And(left, right)
        | SyntaxProposition::Or(left, right)
        | SyntaxProposition::Implies(left, right) => {
            let (left, left_changed) = rewrite_proposition(left);
            let (right, right_changed) = rewrite_proposition(right);
            let rewritten = match proposition {
                SyntaxProposition::And(_, _) => {
                    SyntaxProposition::And(Box::new(left), Box::new(right))
                }
                SyntaxProposition::Or(_, _) => {
                    SyntaxProposition::Or(Box::new(left), Box::new(right))
                }
                SyntaxProposition::Implies(_, _) => {
                    SyntaxProposition::Implies(Box::new(left), Box::new(right))
                }
                _ => unreachable!(),
            };
            (rewritten, left_changed || right_changed)
        }
        SyntaxProposition::Not(body) => {
            let (body, changed) = rewrite_proposition(body);
            (SyntaxProposition::Not(Box::new(body)), changed)
        }
        SyntaxProposition::ForAll {
            click_type: interface_type,
            name,
            body,
            ..
        }
        | SyntaxProposition::Exists {
            click_type: interface_type,
            name,
            body,
            ..
        } => {
            let (body, changed) = rewrite_proposition(body);
            let rewritten = match proposition {
                SyntaxProposition::ForAll { .. } => SyntaxProposition::ForAll {
                    click_type: interface_type.clone(),
                    name: name.clone(),
                    written_name: proposition.written_quantifier_name().map(str::to_string),
                    body: Box::new(body),
                },
                SyntaxProposition::Exists { .. } => SyntaxProposition::Exists {
                    click_type: interface_type.clone(),
                    name: name.clone(),
                    written_name: proposition.written_quantifier_name().map(str::to_string),
                    body: Box::new(body),
                },
                _ => unreachable!(),
            };
            (rewritten, changed)
        }
        SyntaxProposition::RangeAll {
            start,
            end,
            item,
            body,
            ..
        }
        | SyntaxProposition::RangeAny {
            start,
            end,
            item,
            body,
            ..
        } => {
            let (start, start_changed) = expression(start);
            let (end, end_changed) = expression(end);
            let (body, body_changed) = rewrite_proposition(body);
            let rewritten = match proposition {
                SyntaxProposition::RangeAll { .. } => SyntaxProposition::RangeAll {
                    start,
                    end,
                    item: item.clone(),
                    written_item: proposition.written_quantifier_name().map(str::to_string),
                    body: Box::new(body),
                },
                SyntaxProposition::RangeAny { .. } => SyntaxProposition::RangeAny {
                    start,
                    end,
                    item: item.clone(),
                    written_item: proposition.written_quantifier_name().map(str::to_string),
                    body: Box::new(body),
                },
                _ => unreachable!(),
            };
            (rewritten, start_changed || end_changed || body_changed)
        }
        SyntaxProposition::PredicateCall { name, arguments } => {
            let mut changed = false;
            let arguments = arguments
                .iter()
                .map(|argument| {
                    let (argument, argument_changed) = expression(argument);
                    changed |= argument_changed;
                    argument
                })
                .collect();
            (
                SyntaxProposition::PredicateCall {
                    name: name.clone(),
                    arguments,
                },
                changed,
            )
        }
    }
}

fn rewrite_resource_subject_exact(
    subject: &ResourceSubject,
    source: &SyntaxTerm,
    target: &SyntaxTerm,
    preserve_states: bool,
) -> (ResourceSubject, bool) {
    match subject {
        ResourceSubject::At { selector, resource } => {
            let (source, target) = if preserve_states {
                let (
                    SyntaxTerm::At {
                        selector: from,
                        expression: source,
                    },
                    SyntaxTerm::At {
                        selector: to,
                        expression: target,
                    },
                ) = (source, target)
                else {
                    return (subject.clone(), false);
                };
                if from != selector || to != selector {
                    return (subject.clone(), false);
                }
                (source.as_ref(), target.as_ref())
            } else {
                (source, target)
            };
            let (resource, changed) =
                rewrite_resource_subject_exact(resource, source, target, preserve_states);
            (
                ResourceSubject::At {
                    selector: selector.clone(),
                    resource: Box::new(resource),
                },
                changed,
            )
        }
        ResourceSubject::Emp => (ResourceSubject::Emp, false),
        ResourceSubject::Star(left, right) => {
            let (a, x) = rewrite_resource_subject_exact(left, source, target, preserve_states);
            let (b, y) = rewrite_resource_subject_exact(right, source, target, preserve_states);
            (ResourceSubject::Star(Box::new(a), Box::new(b)), x || y)
        }
        ResourceSubject::Instance { .. }
        | ResourceSubject::Footprint(_)
        | ResourceSubject::Parameter { .. }
        | ResourceSubject::Captured { .. } => (subject.clone(), false),
        ResourceSubject::Memory(segment) => (ResourceSubject::Memory(segment.clone()), false),
        ResourceSubject::SavedMemory { base, start, end } => {
            let mut changed = false;
            let mut rewrite = |expression| {
                let (expression, did_change) =
                    rewrite_contract_expression_exact(expression, source, target, preserve_states);
                changed |= did_change;
                expression
            };
            let resource = ResourceSubject::SavedMemory {
                base: rewrite(base),
                start: rewrite(start),
                end: end.as_ref().map(&mut rewrite),
            };
            (resource, changed)
        }
        ResourceSubject::Declared {
            kind,
            name,
            arguments,
            parameter_types,
        } => {
            let mut changed = false;
            let arguments = arguments
                .iter()
                .map(|argument| {
                    let (argument, argument_changed) = rewrite_contract_expression_exact(
                        argument,
                        source,
                        target,
                        preserve_states,
                    );
                    changed |= argument_changed;
                    argument
                })
                .collect();
            (
                ResourceSubject::Declared {
                    kind: *kind,
                    name: name.clone(),
                    arguments,
                    parameter_types: parameter_types.clone(),
                },
                changed,
            )
        }
    }
}

fn rewrite_resource_clause_exact(
    resource: &ResourceClause,
    source: &SyntaxTerm,
    target: &SyntaxTerm,
    preserve_states: bool,
) -> (ResourceClause, bool) {
    match resource {
        ResourceClause::Conditional {
            condition,
            resource,
        } => {
            let (condition, condition_changed) =
                rewrite_click_proposition_expression(condition, source, target, preserve_states);
            let (resource, resource_changed) =
                rewrite_resource_clause_exact(resource, source, target, preserve_states);
            (
                ResourceClause::Conditional {
                    condition,
                    resource: Box::new(resource),
                },
                condition_changed || resource_changed,
            )
        }
        ResourceClause::Named { binding, resource } => {
            let (resource, changed) =
                rewrite_resource_clause_exact(resource, source, target, preserve_states);
            (
                ResourceClause::Named {
                    binding: binding.clone(),
                    resource: Box::new(resource),
                },
                changed,
            )
        }
        ResourceClause::ViewMemory(segment) => (ResourceClause::ViewMemory(segment.clone()), false),
        ResourceClause::OwnMemory(segment) => (ResourceClause::OwnMemory(segment.clone()), false),
        ResourceClause::Iterated(clause) => (ResourceClause::Iterated(clause.clone()), false),
        ResourceClause::MemoryAggregate { access, segments } => (
            ResourceClause::MemoryAggregate {
                access: *access,
                segments: segments.clone(),
            },
            false,
        ),
        ResourceClause::Quantified { quantity, resource } => {
            let (quantity, quantity_changed) =
                rewrite_contract_expression_exact(quantity, source, target, preserve_states);
            let (resource, resource_changed) =
                rewrite_resource_clause_exact(resource, source, target, preserve_states);
            (
                ResourceClause::Quantified {
                    quantity,
                    resource: Box::new(resource),
                },
                quantity_changed || resource_changed,
            )
        }
        ResourceClause::Declared {
            type_schema,
            resource_type_arguments,
            resource_arguments,
            access,
            kind,
            name,
            arguments,
            parameter_types,
        } => {
            let mut changed = false;
            let arguments = arguments
                .iter()
                .map(|argument| {
                    let (argument, argument_changed) = rewrite_contract_expression_exact(
                        argument,
                        source,
                        target,
                        preserve_states,
                    );
                    changed |= argument_changed;
                    argument
                })
                .collect();
            (
                ResourceClause::Declared {
                    type_schema: type_schema.clone(),
                    resource_type_arguments: resource_type_arguments
                        .iter()
                        .map(|resource| {
                            let (resource, resource_changed) = rewrite_resource_clause_exact(
                                resource,
                                source,
                                target,
                                preserve_states,
                            );
                            changed |= resource_changed;
                            resource
                        })
                        .collect(),
                    resource_arguments: resource_arguments.clone(),
                    access: *access,
                    kind: *kind,
                    name: name.clone(),
                    arguments,
                    parameter_types: parameter_types.clone(),
                },
                changed,
            )
        }
    }
}

fn rewrite_contract_expression_exact(
    expression: &SyntaxTerm,
    source: &SyntaxTerm,
    target: &SyntaxTerm,
    preserve_states: bool,
) -> (SyntaxTerm, bool) {
    if expression == source {
        return (target.clone(), true);
    }
    let unary = |value: &SyntaxTerm| {
        rewrite_contract_expression_exact(value, source, target, preserve_states)
    };
    let binary = |left: &SyntaxTerm, right: &SyntaxTerm| {
        let (left, left_changed) = unary(left);
        let (right, right_changed) = unary(right);
        (left, right, left_changed || right_changed)
    };
    match expression {
        SyntaxTerm::IntegerContext(value) => {
            let (value, changed) = unary(value);
            (SyntaxTerm::IntegerContext(Box::new(value)), changed)
        }

        SyntaxTerm::Proposition(proposition) => {
            let (proposition, changed) =
                rewrite_click_proposition_expression(proposition, source, target, preserve_states);
            (SyntaxTerm::Proposition(Box::new(proposition)), changed)
        }
        SyntaxTerm::Resource(_) => (expression.clone(), false),
        SyntaxTerm::RegionResult(_)
        | SyntaxTerm::RegionAllocation(_)
        | SyntaxTerm::RegionParameter { .. } => (expression.clone(), false),
        // A rewrite does not cross a lambda binder: applying it first
        // exposes its body with the established capture-avoiding rules.
        SyntaxTerm::Lambda { .. } => (expression.clone(), false),
        SyntaxTerm::Apply {
            function,
            arguments,
        } => {
            let (function, mut changed) = unary(function);
            let arguments = arguments
                .iter()
                .map(|argument| {
                    let (argument, did_change) = unary(argument);
                    changed |= did_change;
                    argument
                })
                .collect();
            (
                SyntaxTerm::Apply {
                    function: Box::new(function),
                    arguments,
                },
                changed,
            )
        }

        SyntaxTerm::ResourceField(_)
        | SyntaxTerm::AlgebraicVariable { .. }
        | SyntaxTerm::Binding(_)
        | SyntaxTerm::IntegerLiteral(_) => (expression.clone(), false),
        SyntaxTerm::CUnary { operand, lowered } => {
            let (operand, changed) = unary(operand);
            let fragment = match contract_expression_as_program_expression(&operand) {
                Some(fragment) => fragment,
                None if keeps_placeholder_operand(lowered) => {
                    crate::kernel::program_expression::int32_literal(0)
                }
                None => return (expression.clone(), false),
            };
            (
                SyntaxTerm::CUnary {
                    lowered: c_unary_with_operand(lowered, fragment),
                    operand: Box::new(operand),
                },
                changed,
            )
        }
        SyntaxTerm::MemoryLoad {
            pointer,
            value_type,
            volatile,
            pointee_constant,
        } => {
            let (pointer, changed) = unary(pointer);
            (
                SyntaxTerm::MemoryLoad {
                    pointer: Box::new(pointer),
                    value_type: *value_type,
                    volatile: *volatile,
                    pointee_constant: *pointee_constant,
                },
                changed,
            )
        }
        SyntaxTerm::Negate(inner) => {
            let (inner, changed) = unary(inner);
            (SyntaxTerm::Negate(Box::new(inner)), changed)
        }
        // An exact read is read in the surrounding state.
        SyntaxTerm::Exact(inner) => {
            let (inner, changed) = unary(inner);
            (SyntaxTerm::Exact(Box::new(inner)), changed)
        }
        SyntaxTerm::AlgebraicConstructor {
            algebraic_type,
            variant,
            arguments,
        } => {
            let mut changed = false;
            let arguments = arguments
                .iter()
                .map(|argument| {
                    let (argument, argument_changed) = unary(argument);
                    changed |= argument_changed;
                    argument
                })
                .collect();
            (
                SyntaxTerm::AlgebraicConstructor {
                    algebraic_type: algebraic_type.clone(),
                    variant: variant.clone(),
                    arguments,
                },
                changed,
            )
        }
        SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
            let (scrutinee, mut changed) = unary(scrutinee);
            let arms = arms
                .iter()
                .map(|arm| {
                    let (body, body_changed) = unary(&arm.body);
                    changed |= body_changed;
                    AlgebraicMatchArm {
                        type_name: arm.type_name.clone(),
                        variant: arm.variant.clone(),
                        bindings: arm.bindings.clone(),
                        body,
                    }
                })
                .collect();
            (
                SyntaxTerm::AlgebraicMatch {
                    scrutinee: Box::new(scrutinee),
                    arms,
                },
                changed,
            )
        }
        SyntaxTerm::SequenceLiteral(elements) => {
            let mut changed = false;
            let elements = elements
                .iter()
                .map(|element| {
                    let (element, element_changed) = unary(element);
                    changed |= element_changed;
                    element
                })
                .collect();
            (SyntaxTerm::SequenceLiteral(elements), changed)
        }
        SyntaxTerm::SequenceConcat(left, right) => {
            let (left, right, changed) = binary(left, right);
            (
                SyntaxTerm::SequenceConcat(Box::new(left), Box::new(right)),
                changed,
            )
        }
        SyntaxTerm::ProgramExpression(
            lowered @ (ProgramExpression::Cast {
                expression: operand,
                ..
            }
            | ProgramExpression::TypedLoad {
                pointer: operand, ..
            }
            | ProgramExpression::Load(operand)),
        ) => {
            let (operand, changed) = unary(&SyntaxTerm::ProgramExpression((**operand).clone()));
            if !changed {
                return (expression.clone(), false);
            }
            let Some(fragment) = contract_expression_as_program_expression(&operand) else {
                return (expression.clone(), false);
            };
            (
                SyntaxTerm::CUnary {
                    operand: Box::new(operand),
                    lowered: c_unary_with_operand(lowered, fragment),
                },
                changed,
            )
        }
        SyntaxTerm::QualifiedC { .. }
        | SyntaxTerm::ProgramExpression(_)
        | SyntaxTerm::Field { .. }
        | SyntaxTerm::ProgramBinding(_)
        | SyntaxTerm::ResourceWildcard => (expression.clone(), false),
        SyntaxTerm::ArrayIndex {
            base,
            indexes,
            dimensions,
            lowered,
        } => {
            let (base, base_changed) = unary(base);
            let mut indexes_changed = false;
            let indexes = indexes
                .iter()
                .map(|index| {
                    let (index, rewritten) = unary(index);
                    indexes_changed |= rewritten;
                    index
                })
                .collect::<Vec<_>>();
            let changed = base_changed || indexes_changed;
            if !changed {
                return (expression.clone(), false);
            }
            let Some(lowered_base) = contract_expression_as_program_expression(&base) else {
                return (expression.clone(), false);
            };
            let Some(lowered_indexes) = indexes
                .iter()
                .map(contract_expression_as_program_expression)
                .collect::<Option<Vec<_>>>()
            else {
                return (expression.clone(), false);
            };
            let offset = if indexes_changed {
                crate::surface::parser::flatten_array_indices(lowered_indexes, dimensions)
            } else {
                match lowered {
                    ProgramExpression::Index(_, offset) => (**offset).clone(),
                    ProgramExpression::Add(_, stride) => {
                        let ProgramExpression::Multiply(offset, _) = stride.as_ref() else {
                            return (expression.clone(), false);
                        };
                        (**offset).clone()
                    }
                    _ => return (expression.clone(), false),
                }
            };
            let lowered = match lowered {
                ProgramExpression::Index(_, _) => {
                    ProgramExpression::Index(Box::new(lowered_base), Box::new(offset))
                }
                ProgramExpression::Add(_, stride) => {
                    let ProgramExpression::Multiply(_, width) = stride.as_ref() else {
                        return (expression.clone(), false);
                    };
                    ProgramExpression::Add(
                        Box::new(lowered_base),
                        Box::new(ProgramExpression::Multiply(Box::new(offset), width.clone())),
                    )
                }
                _ => return (expression.clone(), false),
            };
            (
                SyntaxTerm::ArrayIndex {
                    base: Box::new(base),
                    indexes,
                    dimensions: dimensions.clone(),
                    lowered,
                },
                changed,
            )
        }
        SyntaxTerm::ResourceCount(resource) => {
            let (resource, changed) =
                rewrite_resource_clause_exact(resource, source, target, preserve_states);
            (SyntaxTerm::ResourceCount(Box::new(resource)), changed)
        }
        // Historical reads are absolute. An equality about the current
        // variable cannot rewrite the same spelling inside another state.
        // Same-state operands may still rewrite within a compound read.
        SyntaxTerm::Old(value) => {
            if !preserve_states {
                let (value, changed) = unary(value);
                return (SyntaxTerm::Old(Box::new(value)), changed);
            }
            let (SyntaxTerm::Old(source), SyntaxTerm::Old(target)) = (source, target) else {
                return (expression.clone(), false);
            };
            let (value, changed) =
                rewrite_contract_expression_exact(value, source, target, preserve_states);
            (SyntaxTerm::Old(Box::new(value)), changed)
        }
        SyntaxTerm::At {
            selector,
            expression: value,
        } => {
            if !preserve_states {
                let (value, changed) = unary(value);
                return (
                    SyntaxTerm::At {
                        selector: selector.clone(),
                        expression: Box::new(value),
                    },
                    changed,
                );
            }
            let (
                SyntaxTerm::At {
                    selector: source_selector,
                    expression: source,
                },
                SyntaxTerm::At {
                    selector: target_selector,
                    expression: target,
                },
            ) = (source, target)
            else {
                return (expression.clone(), false);
            };
            if selector != source_selector || selector != target_selector {
                return (expression.clone(), false);
            }
            let (value, changed) =
                rewrite_contract_expression_exact(value, source, target, preserve_states);
            (
                SyntaxTerm::At {
                    selector: selector.clone(),
                    expression: Box::new(value),
                },
                changed,
            )
        }
        crate::surface::binary_contract_expression!(left, right) => {
            let (left, right, changed) = binary(left, right);
            let rewritten = match expression {
                SyntaxTerm::Add(_, _) => SyntaxTerm::Add(Box::new(left), Box::new(right)),
                SyntaxTerm::Subtract(_, _) => SyntaxTerm::Subtract(Box::new(left), Box::new(right)),
                SyntaxTerm::Multiply(_, _) => SyntaxTerm::Multiply(Box::new(left), Box::new(right)),
                SyntaxTerm::Divide(_, _) => SyntaxTerm::Divide(Box::new(left), Box::new(right)),
                SyntaxTerm::Remainder(_, _) => {
                    SyntaxTerm::Remainder(Box::new(left), Box::new(right))
                }
                SyntaxTerm::ShiftLeft(_, _) => {
                    SyntaxTerm::ShiftLeft(Box::new(left), Box::new(right))
                }
                SyntaxTerm::RustShiftLeft(_, _) => {
                    SyntaxTerm::RustShiftLeft(Box::new(left), Box::new(right))
                }
                SyntaxTerm::ShiftRight(_, _) => {
                    SyntaxTerm::ShiftRight(Box::new(left), Box::new(right))
                }
                SyntaxTerm::RustShiftRight(_, _) => {
                    SyntaxTerm::RustShiftRight(Box::new(left), Box::new(right))
                }
                SyntaxTerm::BitwiseAnd(_, _) => {
                    SyntaxTerm::BitwiseAnd(Box::new(left), Box::new(right))
                }
                SyntaxTerm::BitwiseOr(_, _) => {
                    SyntaxTerm::BitwiseOr(Box::new(left), Box::new(right))
                }
                SyntaxTerm::BitwiseXor(_, _) => {
                    SyntaxTerm::BitwiseXor(Box::new(left), Box::new(right))
                }
                SyntaxTerm::Index(_, _) => SyntaxTerm::Index(Box::new(left), Box::new(right)),
                _ => unreachable!(),
            };
            (rewritten, changed)
        }
        SyntaxTerm::BitwiseNot(value) => {
            let (value, changed) = unary(value);
            (SyntaxTerm::BitwiseNot(Box::new(value)), changed)
        }
        SyntaxTerm::If {
            condition,
            then_branch,
            else_branch,
        } => {
            let (condition, condition_changed) =
                rewrite_click_proposition_expression(condition, source, target, preserve_states);
            let (then_branch, then_changed) = unary(then_branch);
            let (else_branch, else_changed) = unary(else_branch);
            (
                SyntaxTerm::If {
                    condition: Box::new(condition),
                    then_branch: Box::new(then_branch),
                    else_branch: Box::new(else_branch),
                },
                condition_changed || then_changed || else_changed,
            )
        }
        SyntaxTerm::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } => {
            let (start, start_changed) = unary(start);
            let (end, end_changed) = unary(end);
            let (initial, initial_changed) = unary(initial);
            let (body, body_changed) = unary(body);
            (
                SyntaxTerm::RangeFold {
                    start: Box::new(start),
                    end: Box::new(end),
                    initial: Box::new(initial),
                    accumulator: accumulator.clone(),
                    item: item.clone(),
                    body: Box::new(body),
                },
                start_changed || end_changed || initial_changed || body_changed,
            )
        }
        SyntaxTerm::Let {
            name,
            click_type,
            value,
            body,
        } => {
            let (value, value_changed) = unary(value);
            let (body, body_changed) = unary(body);
            (
                SyntaxTerm::Let {
                    name: name.clone(),
                    click_type: click_type.clone(),
                    value: Box::new(value),
                    body: Box::new(body),
                },
                value_changed || body_changed,
            )
        }
        SyntaxTerm::MethodCall {
            receiver,
            method,
            arguments,
        } => {
            let (receiver, mut changed) = unary(receiver);
            let arguments = arguments
                .iter()
                .map(|argument| {
                    let (argument, argument_changed) = unary(argument);
                    changed |= argument_changed;
                    argument
                })
                .collect();
            (
                SyntaxTerm::MethodCall {
                    receiver: Box::new(receiver),
                    method: method.clone(),
                    arguments,
                },
                changed,
            )
        }
        SyntaxTerm::Call { name, arguments } => {
            let mut changed = false;
            let arguments = arguments
                .iter()
                .map(|argument| {
                    let (argument, argument_changed) = unary(argument);
                    changed |= argument_changed;
                    argument
                })
                .collect();
            (
                SyntaxTerm::Call {
                    name: name.clone(),
                    arguments,
                },
                changed,
            )
        }
    }
}

fn substitute_contract_segment(
    segment: &ContractSegment,
    substitutions: &ContractSubstitutions<'_>,
) -> Result<ContractSegment, String> {
    let surface = match &segment.surface {
        ContractSegmentSurface::Range { base, start, end } => ContractSegmentSurface::Range {
            base: substitute_contract_expression_in(base, substitutions)?,
            start: substitute_contract_expression_in(start, substitutions)?,
            end: substitute_contract_expression_in(end, substitutions)?,
        },
        ContractSegmentSurface::StructRange {
            base,
            start,
            end,
            layout,
        } => ContractSegmentSurface::StructRange {
            base: substitute_contract_expression_in(base, substitutions)?,
            start: substitute_contract_expression_in(start, substitutions)?,
            end: substitute_contract_expression_in(end, substitutions)?,
            layout: layout.clone(),
        },
        ContractSegmentSurface::Field {
            base,
            name,
            element_width,
            element_type,
            value_bytes,
        } => ContractSegmentSurface::Field {
            base: base
                .as_ref()
                .map(|base| substitute_contract_expression_in(base, substitutions).map(Box::new))
                .transpose()?,
            name: name.clone(),
            element_width: *element_width,
            element_type: *element_type,
            value_bytes: *value_bytes,
        },
        surface => surface.clone(),
    };
    Ok(ContractSegment {
        uninitialized: segment.uninitialized,
        state: segment.state,
        base: substitute_program_expression_in(&segment.base, substitutions)?,
        start: substitute_program_expression_in(&segment.start, substitutions)?,
        end: substitute_program_expression_in(&segment.end, substitutions)?,
        surface,
    })
}

fn substitute_resource_subject(
    resource: &ResourceSubject,
    substitutions: &ContractSubstitutions<'_>,
) -> Result<ResourceSubject, String> {
    if substitutions.source.is_some() {
        let mut names = BTreeSet::<crate::kernel::BindingName>::new();
        collect_resource_subject_referenced_bindings(resource, &mut names);
        let selected = substitutions.selected(names);
        return substitute_resource_subject(resource, &selected);
    }

    match resource {
        ResourceSubject::At { selector, resource } => Ok(ResourceSubject::At {
            selector: selector.clone(),
            resource: Box::new(substitute_resource_subject(resource, substitutions)?),
        }),
        ResourceSubject::Emp => Ok(ResourceSubject::Emp),
        ResourceSubject::Star(left, right) => Ok(ResourceSubject::Star(
            Box::new(substitute_resource_subject(left, substitutions)?),
            Box::new(substitute_resource_subject(right, substitutions)?),
        )),
        ResourceSubject::Instance { .. } | ResourceSubject::Footprint(_) => Ok(resource.clone()),
        ResourceSubject::Parameter { name, .. } => match substitutions.values.get(name) {
            Some(SyntaxTerm::Resource(subject)) => Ok(subject.as_ref().clone()),
            Some(_) => Err(format!(
                "resource parameter `{name}` requires a Resource argument"
            )),
            None => Ok(resource.clone()),
        },
        ResourceSubject::Captured { .. } => Ok(resource.clone()),
        ResourceSubject::Memory(segment) => {
            if let Some((base, start, end)) = segment.surface_range() {
                let base = substitute_contract_expression_in(base, substitutions)?;
                let start = substitute_contract_expression_in(start, substitutions)?;
                let end = substitute_contract_expression_in(end, substitutions)?;
                if [&base, &start, &end]
                    .iter()
                    .any(|value| contract_expression_as_program_expression(value).is_none())
                {
                    // SymbolicMemory state-valued arguments are Surface expressions, not
                    // C fragments. Retain them in the same resource form used
                    // by written `memory(old(p)[lo..hi])` facts.
                    let at_state = |value| match segment.state {
                        ContractSegmentState::Current => value,
                        ContractSegmentState::Old => SyntaxTerm::Old(Box::new(value)),
                    };
                    return Ok(ResourceSubject::SavedMemory {
                        base: at_state(base),
                        start: at_state(start),
                        end: Some(at_state(end)),
                    });
                }
            }
            Ok(ResourceSubject::Memory(substitute_contract_segment(
                segment,
                substitutions,
            )?))
        }
        ResourceSubject::SavedMemory { base, start, end } => Ok(ResourceSubject::SavedMemory {
            base: substitute_contract_expression_in(base, substitutions)?,
            start: substitute_contract_expression_in(start, substitutions)?,
            end: end
                .as_ref()
                .map(|end| substitute_contract_expression_in(end, substitutions))
                .transpose()?,
        }),
        ResourceSubject::Declared {
            kind,
            name,
            arguments,
            parameter_types,
        } => Ok(ResourceSubject::Declared {
            kind: *kind,
            name: name.clone(),
            arguments: arguments
                .iter()
                .map(|argument| substitute_contract_expression_in(argument, substitutions))
                .collect::<Result<Vec<_>, _>>()?,
            parameter_types: parameter_types.clone(),
        }),
    }
}

pub(in crate::surface) fn apply_contract_lets_to_requirement(
    requirement: Requirement,
    bindings: &[ContractLetBinding],
) -> Result<Requirement, String> {
    match requirement {
        Requirement::LoadableSegment { segment } => Ok(Requirement::LoadableSegment {
            segment: apply_contract_lets_to_segment(segment, bindings)?,
        }),
        Requirement::Resource(resource) => Ok(Requirement::Resource(
            apply_contract_lets_to_resource_clause(resource, bindings)?,
        )),
        Requirement::Proposition(proposition) => Ok(Requirement::Proposition(
            apply_contract_lets_to_proposition(proposition, bindings)?,
        )),
    }
}

pub(in crate::surface) fn apply_contract_lets_to_ensure_clause(
    clause: EnsureClause,
    bindings: &[ContractLetBinding],
) -> Result<EnsureClause, String> {
    let EnsureClause {
        refinement,
        proof_bindings: _,
        name,
        ensure,
        proof,
        borrowed,
        view_source,
        condition,
    } = clause;
    let ensure = match ensure {
        Ensure::Proposition(proposition) => {
            Ensure::Proposition(apply_contract_lets_to_proposition(proposition, bindings)?)
        }
        Ensure::Resource(resource) => {
            Ensure::Resource(apply_contract_lets_to_resource_clause(resource, bindings)?)
        }
    };
    Ok(EnsureClause {
        refinement,
        proof_bindings: bindings
            .iter()
            .filter_map(|binding| {
                binding.value().map(|value| {
                    (
                        binding.name.clone(),
                        binding.click_type.clone(),
                        value.clone(),
                    )
                })
            })
            .collect(),
        name,
        ensure,
        proof,
        borrowed,
        view_source,
        condition: condition
            .map(|condition| apply_contract_lets_to_proposition(condition, bindings))
            .transpose()?,
    })
}

pub(in crate::surface) fn apply_contract_lets_to_resource_clause(
    resource: ResourceClause,
    bindings: &[ContractLetBinding],
) -> Result<ResourceClause, String> {
    match resource {
        ResourceClause::Conditional {
            condition,
            resource,
        } => Ok(ResourceClause::Conditional {
            condition: apply_contract_lets_to_proposition(condition, bindings)?,
            resource: Box::new(apply_contract_lets_to_resource_clause(*resource, bindings)?),
        }),
        ResourceClause::Named { binding, resource } => Ok(ResourceClause::Named {
            binding,
            resource: Box::new(apply_contract_lets_to_resource_clause(*resource, bindings)?),
        }),
        ResourceClause::Quantified { quantity, resource } => Ok(ResourceClause::Quantified {
            quantity: apply_contract_lets_to_expression(quantity, bindings)?,
            resource: Box::new(apply_contract_lets_to_resource_clause(*resource, bindings)?),
        }),
        ResourceClause::ViewMemory(segment) => Ok(ResourceClause::ViewMemory(
            apply_contract_lets_to_segment(segment, bindings)?,
        )),
        ResourceClause::OwnMemory(segment) => Ok(ResourceClause::OwnMemory(
            apply_contract_lets_to_segment(segment, bindings)?,
        )),
        ResourceClause::Iterated(clause) => Ok(ResourceClause::Iterated(clause)),
        ResourceClause::MemoryAggregate { access, segments } => {
            Ok(ResourceClause::MemoryAggregate {
                access,
                segments: segments
                    .into_iter()
                    .map(|segment| apply_contract_lets_to_segment(segment, bindings))
                    .collect::<Result<Vec<_>, _>>()?,
            })
        }
        ResourceClause::Declared {
            type_schema,
            resource_type_arguments,
            resource_arguments,
            access,
            kind,
            name,
            arguments,
            parameter_types,
        } => Ok(ResourceClause::Declared {
            type_schema: type_schema.clone(),
            resource_type_arguments: resource_type_arguments
                .into_iter()
                .map(|resource| apply_contract_lets_to_resource_clause(resource, bindings))
                .collect::<Result<_, _>>()?,
            resource_arguments: resource_arguments.clone(),
            access,
            kind,
            name,
            arguments: arguments
                .into_iter()
                .map(|argument| apply_contract_lets_to_expression(argument, bindings))
                .collect::<Result<Vec<_>, _>>()?,
            parameter_types,
        }),
    }
}

fn apply_contract_lets_to_resource_subject(
    resource: ResourceSubject,
    bindings: &[ContractLetBinding],
) -> Result<ResourceSubject, String> {
    match resource {
        ResourceSubject::At { selector, resource } => Ok(ResourceSubject::At {
            selector,
            resource: Box::new(apply_contract_lets_to_resource_subject(
                *resource, bindings,
            )?),
        }),
        ResourceSubject::Emp => Ok(ResourceSubject::Emp),
        ResourceSubject::Star(left, right) => Ok(ResourceSubject::Star(
            Box::new(apply_contract_lets_to_resource_subject(*left, bindings)?),
            Box::new(apply_contract_lets_to_resource_subject(*right, bindings)?),
        )),
        ResourceSubject::Instance { .. }
        | ResourceSubject::Footprint(_)
        | ResourceSubject::Parameter { .. }
        | ResourceSubject::Captured { .. } => Ok(resource),
        ResourceSubject::Memory(segment) => Ok(ResourceSubject::Memory(
            apply_contract_lets_to_segment(segment, bindings)?,
        )),
        ResourceSubject::SavedMemory { base, start, end } => Ok(ResourceSubject::SavedMemory {
            base: apply_contract_lets_to_expression(base, bindings)?,
            start: apply_contract_lets_to_expression(start, bindings)?,
            end: end
                .map(|end| apply_contract_lets_to_expression(end, bindings))
                .transpose()?,
        }),
        ResourceSubject::Declared {
            kind,
            name,
            arguments,
            parameter_types,
        } => Ok(ResourceSubject::Declared {
            kind,
            name,
            arguments: arguments
                .into_iter()
                .map(|argument| apply_contract_lets_to_expression(argument, bindings))
                .collect::<Result<Vec<_>, _>>()?,
            parameter_types,
        }),
    }
}

pub(in crate::surface) fn apply_contract_lets_to_segment(
    segment: ContractSegment,
    bindings: &[ContractLetBinding],
) -> Result<ContractSegment, String> {
    let substitutions = contract_let_substitutions(bindings);
    let surface = match segment.surface {
        ContractSegmentSurface::Range { base, start, end } => ContractSegmentSurface::Range {
            base: substitute_contract_expression(&base, &substitutions)?,
            start: substitute_contract_expression(&start, &substitutions)?,
            end: substitute_contract_expression(&end, &substitutions)?,
        },
        ContractSegmentSurface::StructRange {
            base,
            start,
            end,
            layout,
        } => ContractSegmentSurface::StructRange {
            base: substitute_contract_expression(&base, &substitutions)?,
            start: substitute_contract_expression(&start, &substitutions)?,
            end: substitute_contract_expression(&end, &substitutions)?,
            layout: layout.clone(),
        },
        ContractSegmentSurface::Field {
            base,
            name,
            element_width,
            element_type,
            value_bytes,
        } => ContractSegmentSurface::Field {
            base: base
                .map(|base| substitute_contract_expression(&base, &substitutions).map(Box::new))
                .transpose()?,
            name,
            element_width,
            element_type,
            value_bytes,
        },
        surface => surface,
    };
    let segment = ContractSegment {
        uninitialized: segment.uninitialized,
        state: segment.state,
        base: substitute_program_expression(&segment.base, &substitutions)?,
        start: substitute_program_expression(&segment.start, &substitutions)?,
        end: substitute_program_expression(&segment.end, &substitutions)?,
        surface,
    };
    reject_contract_where_let_references(
        &contract_segment_referenced_names(&segment),
        bindings,
        "memory segment expressions",
    )?;
    Ok(segment)
}

pub(in crate::surface) fn reject_contract_where_let_references(
    referenced_names: &BTreeSet<String>,
    bindings: &[ContractLetBinding],
    context: &str,
) -> Result<(), String> {
    if let Some(binding) = bindings.iter().find(|binding| {
        binding.where_condition().is_some() && referenced_names.contains(&binding.name)
    }) {
        return Err(format!(
            "`let ... where` `{}` cannot be used in {context} yet",
            binding.name
        ));
    }
    Ok(())
}

pub(in crate::surface) fn apply_contract_lets_to_proposition(
    proposition: SyntaxProposition,
    bindings: &[ContractLetBinding],
) -> Result<SyntaxProposition, String> {
    let proposition = apply_contract_let_expressions_to_proposition(proposition, bindings)?;
    wrap_contract_where_lets_proposition(proposition, bindings)
}

pub(in crate::surface) fn apply_contract_let_expressions_to_proposition(
    proposition: SyntaxProposition,
    bindings: &[ContractLetBinding],
) -> Result<SyntaxProposition, String> {
    if bindings.is_empty() {
        return Ok(proposition);
    }
    let mut capture_names = BTreeSet::new();
    for binding in bindings {
        if let Some(value) = binding.value() {
            collect_contract_expression_referenced_bindings(value, &mut capture_names);
        }
    }
    apply_contract_let_expressions_inner(proposition, bindings, &capture_names)
}

fn apply_contract_let_expressions_inner(
    proposition: SyntaxProposition,
    bindings: &[ContractLetBinding],
    capture_names: &BTreeSet<crate::kernel::BindingName>,
) -> Result<SyntaxProposition, String> {
    match proposition {
        SyntaxProposition::Value(expression) => Ok(SyntaxProposition::Value(
            apply_contract_lets_to_expression(expression, bindings)?,
        )),

        SyntaxProposition::Comparison {
            left,
            operator,
            right,
        } => Ok(SyntaxProposition::Comparison {
            left: apply_contract_lets_to_expression(left, bindings)?,
            operator,
            right: apply_contract_lets_to_expression(right, bindings)?,
        }),
        SyntaxProposition::FloatClassification {
            expression,
            classification,
        } => Ok(SyntaxProposition::FloatClassification {
            expression: apply_contract_lets_to_expression(expression, bindings)?,
            classification,
        }),
        SyntaxProposition::Separate { left, right } => Ok(SyntaxProposition::Separate {
            left: apply_contract_lets_to_resource_subject(left, bindings)?,
            right: apply_contract_lets_to_resource_subject(right, bindings)?,
        }),
        SyntaxProposition::Contains { parent, child } => Ok(SyntaxProposition::Contains {
            parent: apply_contract_lets_to_resource_subject(parent, bindings)?,
            child: apply_contract_lets_to_resource_subject(child, bindings)?,
        }),
        SyntaxProposition::ResourceViewable { resource } => {
            Ok(SyntaxProposition::ResourceViewable {
                resource: apply_contract_lets_to_resource_subject(resource, bindings)?,
            })
        }
        SyntaxProposition::Loadable { segment } => Ok(SyntaxProposition::Loadable {
            segment: apply_contract_lets_to_segment(segment, bindings)?,
        }),
        SyntaxProposition::Defined { expression } => Ok(SyntaxProposition::Defined {
            expression: apply_contract_lets_to_expression(expression, bindings)?,
        }),
        SyntaxProposition::IsA { class, pointer } => Ok(SyntaxProposition::IsA {
            class,
            pointer: apply_contract_lets_to_expression(pointer, bindings)?,
        }),
        SyntaxProposition::At {
            selector,
            proposition,
        } => Ok(SyntaxProposition::At {
            selector,
            proposition: Box::new(apply_contract_let_expressions_inner(
                *proposition,
                bindings,
                capture_names,
            )?),
        }),
        SyntaxProposition::And(left, right) => Ok(SyntaxProposition::And(
            Box::new(apply_contract_let_expressions_inner(
                *left,
                bindings,
                capture_names,
            )?),
            Box::new(apply_contract_let_expressions_inner(
                *right,
                bindings,
                capture_names,
            )?),
        )),
        SyntaxProposition::Or(left, right) => Ok(SyntaxProposition::Or(
            Box::new(apply_contract_let_expressions_inner(
                *left,
                bindings,
                capture_names,
            )?),
            Box::new(apply_contract_let_expressions_inner(
                *right,
                bindings,
                capture_names,
            )?),
        )),
        SyntaxProposition::Not(body) => Ok(SyntaxProposition::Not(Box::new(
            apply_contract_let_expressions_inner(*body, bindings, capture_names)?,
        ))),
        SyntaxProposition::Implies(left, right) => Ok(SyntaxProposition::Implies(
            Box::new(apply_contract_let_expressions_inner(
                *left,
                bindings,
                capture_names,
            )?),
            Box::new(apply_contract_let_expressions_inner(
                *right,
                bindings,
                capture_names,
            )?),
        )),
        SyntaxProposition::ForAll {
            click_type: interface_type,
            name,
            written_name,
            body,
        } => {
            let scoped = contract_lets_without_name(bindings, &name);
            let original_name = name.clone();
            let (name, body) = prepare_contract_let_binding_body(
                &name,
                *body,
                &scoped,
                capture_names,
                interface_type == ClickType::Integer,
            )?;
            let written_name = written_name.or_else(|| {
                (name != original_name)
                    .then(|| original_name.written().map(str::to_owned))
                    .flatten()
            });
            Ok(SyntaxProposition::ForAll {
                click_type: interface_type,
                name,
                written_name,
                body: Box::new(apply_contract_let_expressions_inner(
                    body,
                    &scoped,
                    capture_names,
                )?),
            })
        }
        SyntaxProposition::Exists {
            click_type: interface_type,
            name,
            written_name,
            body,
        } => {
            let scoped = contract_lets_without_name(bindings, &name);
            let original_name = name.clone();
            let (name, body) = prepare_contract_let_binding_body(
                &name,
                *body,
                &scoped,
                capture_names,
                interface_type == ClickType::Integer,
            )?;
            let written_name = written_name.or_else(|| {
                (name != original_name)
                    .then(|| original_name.written().map(str::to_owned))
                    .flatten()
            });
            Ok(SyntaxProposition::Exists {
                click_type: interface_type,
                name,
                written_name,
                body: Box::new(apply_contract_let_expressions_inner(
                    body,
                    &scoped,
                    capture_names,
                )?),
            })
        }
        SyntaxProposition::RangeAll {
            start,
            end,
            item,
            written_item,
            body,
        } => {
            let scoped = contract_lets_without_name(bindings, &item);
            let original_item = item.clone();
            let (item, body) =
                prepare_contract_let_binding_body(&item, *body, &scoped, capture_names, false)?;
            let written_item = written_item.or_else(|| {
                (item != original_item)
                    .then(|| original_item.written().map(str::to_owned))
                    .flatten()
            });
            Ok(SyntaxProposition::RangeAll {
                start: apply_contract_lets_to_expression(start, bindings)?,
                end: apply_contract_lets_to_expression(end, bindings)?,
                item,
                written_item,
                body: Box::new(apply_contract_let_expressions_inner(
                    body,
                    &scoped,
                    capture_names,
                )?),
            })
        }
        SyntaxProposition::RangeAny {
            start,
            end,
            item,
            written_item,
            body,
        } => {
            let scoped = contract_lets_without_name(bindings, &item);
            let original_item = item.clone();
            let (item, body) =
                prepare_contract_let_binding_body(&item, *body, &scoped, capture_names, false)?;
            let written_item = written_item.or_else(|| {
                (item != original_item)
                    .then(|| original_item.written().map(str::to_owned))
                    .flatten()
            });
            Ok(SyntaxProposition::RangeAny {
                start: apply_contract_lets_to_expression(start, bindings)?,
                end: apply_contract_lets_to_expression(end, bindings)?,
                item,
                written_item,
                body: Box::new(apply_contract_let_expressions_inner(
                    body,
                    &scoped,
                    capture_names,
                )?),
            })
        }
        SyntaxProposition::PredicateCall { name, arguments } => {
            Ok(SyntaxProposition::PredicateCall {
                name,
                arguments: arguments
                    .into_iter()
                    .map(|argument| apply_contract_lets_to_expression(argument, bindings))
                    .collect::<Result<Vec<_>, _>>()?,
            })
        }
    }
}

/// Freshen a clause binder before alias expansion when an alias initializer
/// contains that name free. The initializer is inserted later, inside this
/// proposition, so performing the rename first preserves its declaration
/// meaning without expanding the initializer merely to detect capture.
fn prepare_contract_let_binding_body(
    binder: &SurfaceBinder,
    body: SyntaxProposition,
    bindings: &[ContractLetBinding],
    capture_names: &BTreeSet<crate::kernel::BindingName>,
    integer: bool,
) -> Result<(SurfaceBinder, SyntaxProposition), String> {
    if !capture_names.contains(&binder.kernel_name()) {
        return Ok((binder.clone(), body));
    }
    let mut referenced_names = BTreeSet::new();
    collect_click_proposition_referenced_names(&body, &mut referenced_names);
    let referenced_bindings = referenced_contract_let_bindings(bindings, referenced_names);
    let values = referenced_bindings
        .iter()
        .filter_map(|binding| {
            binding
                .value()
                .map(|value| (binding.name.clone(), value.clone()))
        })
        .collect::<BTreeMap<_, _>>();
    let substitutions = ContractSubstitutions::indexed(
        values
            .iter()
            .map(|(name, value)| (SurfaceBinder::from(name), value.clone())),
    );
    if !substitutions_reference_name(&substitutions, binder) {
        return Ok((binder.clone(), body));
    }

    let fresh = SurfaceBinder::fresh();
    let _ = integer;
    let renaming = BTreeMap::from([(binder.clone(), fresh.reference())]);
    Ok((fresh, substitute_click_proposition(&body, &renaming)?))
}

pub(in crate::surface) fn wrap_contract_where_lets_proposition(
    mut proposition: SyntaxProposition,
    bindings: &[ContractLetBinding],
) -> Result<SyntaxProposition, String> {
    for (index, binding) in bindings.iter().enumerate().rev() {
        let Some(condition) = binding.where_condition() else {
            continue;
        };
        let condition =
            apply_contract_let_expressions_to_proposition(condition.clone(), &bindings[..index])?;
        let Some(click_type) = &binding.click_type else {
            return Err(format!(
                "`let ... where` `{}` requires an explicit type annotation",
                binding.name
            ));
        };
        let ClickType::Program(interface_type) = click_type else {
            return Err(format!(
                "`let ... where` `{}` requires a C type annotation",
                binding.name
            ));
        };
        proposition = SyntaxProposition::Exists {
            click_type: ClickType::Program(*interface_type),
            name: binding.name.clone().into(),
            written_name: None,
            body: Box::new(SyntaxProposition::And(
                Box::new(condition),
                Box::new(proposition),
            )),
        };
    }
    Ok(proposition)
}

pub(in crate::surface) fn apply_contract_lets_to_expression(
    expression: SyntaxTerm,
    bindings: &[ContractLetBinding],
) -> Result<SyntaxTerm, String> {
    // Integer lets are deliberately retained as lexical aliases until the
    // mathematical lowering pass. Resolve the transitive dependency closure
    // with an indexed worklist: the old fixed-point loop rescanned every
    // binding once per dependency depth, which made a linear alias chain
    // quadratic before lowering even had a chance to preserve sharing.
    let referenced_names = contract_expression_referenced_lexical_names(&expression);
    let referenced_bindings = referenced_contract_let_bindings(bindings, referenced_names);
    let substitutions = contract_let_substitutions(bindings);
    let expression = substitute_contract_expression(&expression, &substitutions)?;
    Ok(wrap_contract_lets_expression(
        expression,
        &referenced_bindings,
    ))
}

fn referenced_contract_let_bindings(
    bindings: &[ContractLetBinding],
    mut referenced_names: BTreeSet<String>,
) -> Vec<ContractLetBinding> {
    let binding_indices = bindings
        .iter()
        .enumerate()
        .filter_map(|(index, binding)| binding.value().map(|_| (binding.name.as_str(), index)))
        .collect::<BTreeMap<_, _>>();
    let mut pending = referenced_names.iter().cloned().collect::<Vec<_>>();
    let mut referenced_indices = BTreeSet::new();
    while let Some(name) = pending.pop() {
        let Some(&index) = binding_indices.get(name.as_str()) else {
            continue;
        };
        if !referenced_indices.insert(index) {
            continue;
        }
        let Some(value) = bindings[index].value() else {
            continue;
        };
        for dependency in contract_expression_referenced_lexical_names(value) {
            if referenced_names.insert(dependency.clone()) {
                pending.push(dependency);
            }
        }
    }
    referenced_indices
        .into_iter()
        .map(|index| bindings[index].clone())
        .collect()
}

pub(in crate::surface) fn wrap_contract_lets_expression(
    mut expression: SyntaxTerm,
    bindings: &[ContractLetBinding],
) -> SyntaxTerm {
    for binding in bindings.iter().rev() {
        let Some(value) = binding.value() else {
            continue;
        };
        expression = SyntaxTerm::Let {
            name: binding.name.clone().into(),
            click_type: binding.click_type.clone(),
            value: Box::new(value.clone()),
            body: Box::new(expression),
        };
    }
    expression
}

pub(in crate::surface) fn contract_lets_without_name(
    bindings: &[ContractLetBinding],
    name: &SurfaceBinder,
) -> Vec<ContractLetBinding> {
    bindings
        .iter()
        .filter(|binding| name != &binding.name)
        .cloned()
        .collect()
}

fn contract_expression_referenced_lexical_names(expression: &SyntaxTerm) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    collect_contract_expression_referenced_bindings(expression, &mut names);
    names
}

pub(in crate::surface) fn contract_expression_referenced_names(
    expression: &SyntaxTerm,
) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    collect_contract_expression_referenced_names(expression, &mut names);
    names
}

pub(in crate::surface) fn collect_contract_expression_referenced_binders(
    expression: &SyntaxTerm,
    names: &mut BinderSet,
) {
    names.extend(
        contract_expression_referenced_bindings(expression)
            .into_iter()
            .filter_map(|name| match name {
                crate::kernel::BindingName::Named(name) => Some(SurfaceBinder::from(name)),
                crate::kernel::BindingName::Generated(id) => Some(SurfaceBinder::from(id)),
                _ => None,
            }),
    );
}
pub(in crate::surface) fn collect_click_proposition_referenced_binders(
    proposition: &SyntaxProposition,
    names: &mut BinderSet,
) {
    let mut bindings = BTreeSet::<crate::kernel::BindingName>::new();
    collect_click_proposition_referenced_bindings(proposition, &mut bindings);
    names.extend(bindings.into_iter().filter_map(|name| match name {
        crate::kernel::BindingName::Named(name) => Some(SurfaceBinder::from(name)),
        crate::kernel::BindingName::Generated(id) => Some(SurfaceBinder::from(id)),
        _ => None,
    }));
}
pub(in crate::surface) fn collect_contract_expression_referenced_names(
    expression: &SyntaxTerm,
    names: &mut BTreeSet<String>,
) {
    let bindings = contract_expression_referenced_bindings(expression);
    names.extend(
        bindings
            .iter()
            .filter_map(|binding| binding.metadata_name().map(str::to_owned)),
    );
}

pub(in crate::surface) fn collect_click_proposition_referenced_names(
    proposition: &SyntaxProposition,
    names: &mut BTreeSet<String>,
) {
    let mut bindings = BTreeSet::<crate::kernel::BindingName>::new();
    collect_click_proposition_referenced_bindings(proposition, &mut bindings);
    names.extend(
        bindings
            .iter()
            .filter_map(|binding| binding.metadata_name().map(str::to_owned)),
    );
}

/// Select lexical dependencies or exact program bindings with the same walk.
/// Lexical binders remove only named dependencies, never physical declarations.
pub(in crate::surface) trait ReferencedBinding: Ord + From<String> {
    fn program(binding: &crate::kernel::BindingName) -> Option<Self>;
    fn captured_value(_value: &crate::kernel::StoredProgramValue, _names: &mut BTreeSet<Self>)
    where
        Self: Sized,
    {
    }
    fn leave_scope(names: &mut BTreeSet<Self>, binder: &Self) -> bool
    where
        Self: Sized,
    {
        names.remove(binder)
    }
    fn binder(binding: &SurfaceBinder) -> Option<Self> {
        Self::program(&binding.kernel_name())
    }
}
impl ReferencedBinding for String {
    fn program(binding: &crate::kernel::BindingName) -> Option<Self> {
        binding.named().map(str::to_owned)
    }
}
impl ReferencedBinding for crate::kernel::BindingName {
    fn program(binding: &crate::kernel::BindingName) -> Option<Self> {
        Some(binding.clone())
    }
}

/// All referenced lexical identities, including references under their binder.
/// Used to choose deterministic capture-free local slots for beta elaboration.
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
pub(in crate::surface) struct LexicalBinding(pub crate::kernel::BindingName);
impl From<String> for LexicalBinding {
    fn from(name: String) -> Self {
        Self(name.into())
    }
}
impl ReferencedBinding for LexicalBinding {
    fn program(binding: &crate::kernel::BindingName) -> Option<Self> {
        Some(Self(binding.clone()))
    }
    fn leave_scope(names: &mut BTreeSet<Self>, binder: &Self) -> bool {
        // Unused declarations can capture inserted references too. Retain
        // every binder, so deterministic slots never trigger fresh renaming.
        crate::instrumentation::record_deterministic_work(1);
        names.insert(binder.clone());
        false
    }
}

pub(in crate::surface) fn contract_expression_referenced_bindings(
    expression: &SyntaxTerm,
) -> BTreeSet<crate::kernel::BindingName> {
    let mut bindings = BTreeSet::new();
    collect_contract_expression_referenced_bindings(expression, &mut bindings);
    bindings
}

pub(in crate::surface) fn collect_contract_expression_referenced_bindings<N: ReferencedBinding>(
    expression: &SyntaxTerm,
    names: &mut BTreeSet<N>,
) {
    // A lexical let chain is a sequence of scopes, not recursive syntax work.
    // Save each entry dependency so shadowing restores exactly its former set.
    if matches!(expression, SyntaxTerm::Let { .. }) {
        let mut current = expression;
        let mut scopes = Vec::new();
        while let SyntaxTerm::Let {
            name, value, body, ..
        } = current
        {
            collect_contract_expression_referenced_bindings(value, names);
            let previous = N::binder(name).is_some_and(|name| N::leave_scope(names, &name));
            scopes.push((name, previous));
            current = body;
        }
        collect_contract_expression_referenced_bindings(current, names);
        for (name, previous) in scopes.into_iter().rev() {
            if let Some(name) = N::binder(name) {
                N::leave_scope(names, &name);
                if previous {
                    names.insert(name);
                }
            }
        }
        return;
    }
    let mut depth = 0;
    let mut current = expression;
    while let SyntaxTerm::Add(left, _) = current {
        depth += 1;
        current = left;
    }
    if depth > 128 {
        let mut pending = vec![expression];
        while let Some(expression) = pending.pop() {
            match expression {
                crate::surface::binary_contract_expression!(left, right) => {
                    pending.push(right);
                    pending.push(left);
                }
                SyntaxTerm::CUnary { operand: inner, .. }
                | SyntaxTerm::MemoryLoad { pointer: inner, .. }
                | SyntaxTerm::Negate(inner)
                | SyntaxTerm::Old(inner)
                | SyntaxTerm::Exact(inner)
                | SyntaxTerm::BitwiseNot(inner)
                | SyntaxTerm::At {
                    expression: inner, ..
                } => pending.push(inner),
                expression => {
                    collect_contract_expression_referenced_bindings_one(expression, names)
                }
            }
        }
        return;
    }
    collect_contract_expression_referenced_bindings_one(expression, names);
}

fn collect_contract_expression_referenced_bindings_one<N: ReferencedBinding>(
    expression: &SyntaxTerm,
    names: &mut BTreeSet<N>,
) {
    match expression {
        SyntaxTerm::IntegerContext(value) => {
            collect_contract_expression_referenced_bindings(value, names)
        }

        SyntaxTerm::Proposition(proposition) => {
            collect_click_proposition_referenced_bindings(proposition, names)
        }
        SyntaxTerm::Resource(subject) => {
            collect_resource_subject_referenced_bindings(subject, names)
        }
        SyntaxTerm::RegionResult(_)
        | SyntaxTerm::RegionAllocation(_)
        | SyntaxTerm::RegionParameter { .. } => {}
        SyntaxTerm::Lambda {
            parameters, body, ..
        } => {
            let mut captures = BTreeSet::new();
            collect_contract_expression_referenced_bindings(body, &mut captures);
            for (name, _) in parameters {
                let _ = N::binder(name).is_some_and(|name| N::leave_scope(&mut captures, &name));
            }
            names.extend(captures);
        }
        SyntaxTerm::Apply {
            function,
            arguments,
        } => {
            collect_contract_expression_referenced_bindings(function, names);
            for argument in arguments {
                collect_contract_expression_referenced_bindings(argument, names);
            }
        }

        SyntaxTerm::ResourceField(_) | SyntaxTerm::IntegerLiteral(_) => {}
        SyntaxTerm::Negate(inner) | SyntaxTerm::Exact(inner) => {
            collect_contract_expression_referenced_bindings(inner, names);
        }
        SyntaxTerm::AlgebraicVariable { name, .. } => {
            if let Some(name) = N::binder(name) {
                names.insert(name);
            }
        }
        SyntaxTerm::AlgebraicConstructor { arguments, .. } => {
            for argument in arguments {
                collect_contract_expression_referenced_bindings(argument, names);
            }
        }
        SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
            collect_contract_expression_referenced_bindings(scrutinee, names);
            for arm in arms {
                let mut arm_names = BTreeSet::new();
                collect_contract_expression_referenced_bindings(&arm.body, &mut arm_names);
                for binding in &arm.bindings {
                    let _ = N::binder(binding)
                        .is_some_and(|name| N::leave_scope(&mut arm_names, &name));
                }
                names.extend(arm_names);
            }
        }
        SyntaxTerm::SequenceLiteral(elements) => {
            for element in elements {
                collect_contract_expression_referenced_bindings(element, names);
            }
        }
        SyntaxTerm::SequenceConcat(left, right) => {
            collect_contract_expression_referenced_bindings(left, names);
            collect_contract_expression_referenced_bindings(right, names);
        }
        // A qualified C object is referenced under its qualified spelling as
        // well as through whatever its lowering names, so a body that reads
        // one is seen to mention it (`reject_pure_bodies_reading_c_objects`).
        SyntaxTerm::QualifiedC { name, lowered } => {
            names.insert(name.clone().into());
            collect_program_expression_referenced_bindings(lowered, names);
        }
        SyntaxTerm::CUnary { operand, .. }
        | SyntaxTerm::MemoryLoad {
            pointer: operand, ..
        } => {
            collect_contract_expression_referenced_bindings(operand, names);
        }
        SyntaxTerm::ProgramExpression(expression) => {
            collect_program_expression_referenced_bindings(expression, names);
        }
        SyntaxTerm::Field { base, .. } => {
            collect_contract_expression_referenced_bindings(base, names);
        }
        SyntaxTerm::ArrayIndex { base, indexes, .. } => {
            collect_contract_expression_referenced_bindings(base, names);
            for index in indexes {
                collect_contract_expression_referenced_bindings(index, names);
            }
        }
        SyntaxTerm::Binding(name) | SyntaxTerm::ProgramBinding(name) => {
            names.insert(name.clone().into());
        }
        SyntaxTerm::ResourceCount(resource) => {
            if let ResourceClause::Declared { arguments, .. } = resource.as_ref() {
                for argument in arguments {
                    collect_contract_expression_referenced_bindings(argument, names);
                }
            }
        }
        SyntaxTerm::ResourceWildcard => {}
        SyntaxTerm::Old(expression) | SyntaxTerm::BitwiseNot(expression) => {
            collect_contract_expression_referenced_bindings(expression, names);
        }
        SyntaxTerm::At { expression, .. } => {
            collect_contract_expression_referenced_bindings(expression, names);
        }
        crate::surface::binary_contract_expression!(left, right) => {
            collect_contract_expression_referenced_bindings(left, names);
            collect_contract_expression_referenced_bindings(right, names);
        }
        SyntaxTerm::If {
            condition,
            then_branch,
            else_branch,
        } => {
            collect_click_proposition_referenced_bindings(condition, names);
            collect_contract_expression_referenced_bindings(then_branch, names);
            collect_contract_expression_referenced_bindings(else_branch, names);
        }
        SyntaxTerm::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } => {
            collect_contract_expression_referenced_bindings(start, names);
            collect_contract_expression_referenced_bindings(end, names);
            collect_contract_expression_referenced_bindings(initial, names);
            let mut body_names = BTreeSet::new();
            collect_contract_expression_referenced_bindings(body, &mut body_names);
            let _ =
                N::binder(accumulator).is_some_and(|name| N::leave_scope(&mut body_names, &name));
            let _ = N::binder(item).is_some_and(|name| N::leave_scope(&mut body_names, &name));
            names.extend(body_names);
        }
        SyntaxTerm::Let {
            name, value, body, ..
        } => {
            collect_contract_expression_referenced_bindings(value, names);
            let previous = N::binder(name).is_some_and(|name| N::leave_scope(names, &name));
            collect_contract_expression_referenced_bindings(body, names);
            let _ = N::binder(name).is_some_and(|name| N::leave_scope(names, &name));
            if previous && let Some(name) = N::binder(name) {
                names.insert(name);
            }
        }
        SyntaxTerm::MethodCall {
            receiver,
            arguments,
            ..
        } => {
            collect_contract_expression_referenced_bindings(receiver, names);
            for argument in arguments {
                collect_contract_expression_referenced_bindings(argument, names);
            }
        }
        SyntaxTerm::Call { arguments, .. } => {
            for argument in arguments {
                collect_contract_expression_referenced_bindings(argument, names);
            }
        }
    }
}

fn collect_resource_subject_referenced_bindings<N: ReferencedBinding>(
    subject: &ResourceSubject,
    names: &mut BTreeSet<N>,
) {
    match subject {
        ResourceSubject::At { resource, .. } => {
            collect_resource_subject_referenced_bindings(resource, names)
        }
        ResourceSubject::Emp => (),
        ResourceSubject::Star(left, right) => {
            collect_resource_subject_referenced_bindings(left, names);
            collect_resource_subject_referenced_bindings(right, names);
        }
        ResourceSubject::Parameter { name, .. } => {
            names.insert(N::from(name.clone()));
        }
        ResourceSubject::Instance { .. }
        | ResourceSubject::Footprint(_)
        | ResourceSubject::Captured { .. } => {}
        ResourceSubject::SavedMemory { base, start, end } => {
            for argument in [base, start].into_iter().chain(end.iter()) {
                collect_contract_expression_referenced_bindings(argument, names);
            }
        }
        ResourceSubject::Declared { arguments, .. } => {
            for argument in arguments {
                collect_contract_expression_referenced_bindings(argument, names);
            }
        }
        ResourceSubject::Memory(segment) => {
            collect_program_expression_referenced_bindings(&segment.base, names);
            collect_program_expression_referenced_bindings(&segment.start, names);
            collect_program_expression_referenced_bindings(&segment.end, names);
            match &segment.surface {
                ContractSegmentSurface::Range { base, start, end }
                | ContractSegmentSurface::StructRange {
                    base, start, end, ..
                } => {
                    for expression in [base, start, end] {
                        collect_contract_expression_referenced_bindings(expression, names);
                    }
                }
                ContractSegmentSurface::Field {
                    base: Some(base), ..
                } => {
                    collect_contract_expression_referenced_bindings(base, names);
                }
                _ => {}
            }
        }
    }
}

pub(in crate::surface) fn collect_click_proposition_referenced_bindings<N: ReferencedBinding>(
    proposition: &SyntaxProposition,
    names: &mut BTreeSet<N>,
) {
    let mut pending = vec![proposition];
    while let Some(proposition) = pending.pop() {
        match proposition {
            SyntaxProposition::And(left, right)
            | SyntaxProposition::Or(left, right)
            | SyntaxProposition::Implies(left, right) => {
                pending.push(right);
                pending.push(left);
            }
            proposition => collect_click_proposition_referenced_bindings_one(proposition, names),
        }
    }
}

fn collect_click_proposition_referenced_bindings_one<N: ReferencedBinding>(
    proposition: &SyntaxProposition,
    names: &mut BTreeSet<N>,
) {
    match proposition {
        SyntaxProposition::Value(expression) => {
            collect_contract_expression_referenced_bindings(expression, names)
        }

        SyntaxProposition::Comparison { left, right, .. } => {
            collect_contract_expression_referenced_bindings(left, names);
            collect_contract_expression_referenced_bindings(right, names);
        }
        SyntaxProposition::FloatClassification { expression, .. } => {
            collect_contract_expression_referenced_bindings(expression, names);
        }
        SyntaxProposition::Separate { left, right } => {
            collect_resource_subject_referenced_bindings(left, names);
            collect_resource_subject_referenced_bindings(right, names);
        }
        SyntaxProposition::Contains { parent, child } => {
            collect_resource_subject_referenced_bindings(parent, names);
            collect_resource_subject_referenced_bindings(child, names);
        }
        SyntaxProposition::ResourceViewable { resource } => {
            collect_resource_subject_referenced_bindings(resource, names);
        }
        SyntaxProposition::Loadable { segment } => {
            for expression in [&segment.base, &segment.start, &segment.end] {
                collect_program_expression_referenced_bindings(expression, names);
            }
        }
        SyntaxProposition::Defined { expression }
        | SyntaxProposition::IsA {
            pointer: expression,
            ..
        } => {
            collect_contract_expression_referenced_bindings(expression, names);
        }
        SyntaxProposition::At { proposition, .. } => {
            collect_click_proposition_referenced_bindings(proposition, names);
        }
        SyntaxProposition::And(left, right)
        | SyntaxProposition::Or(left, right)
        | SyntaxProposition::Implies(left, right) => {
            collect_click_proposition_referenced_bindings(left, names);
            collect_click_proposition_referenced_bindings(right, names);
        }
        SyntaxProposition::Not(body) => collect_click_proposition_referenced_bindings(body, names),
        SyntaxProposition::ForAll { name, body, .. }
        | SyntaxProposition::Exists { name, body, .. } => {
            let previous = N::binder(name).is_some_and(|name| N::leave_scope(names, &name));
            collect_click_proposition_referenced_bindings(body, names);
            let _ = N::binder(name).is_some_and(|name| N::leave_scope(names, &name));
            if previous && let Some(name) = N::binder(name) {
                names.insert(name);
            }
        }
        SyntaxProposition::RangeAll {
            start,
            end,
            item,
            body,
            ..
        }
        | SyntaxProposition::RangeAny {
            start,
            end,
            item,
            body,
            ..
        } => {
            collect_contract_expression_referenced_bindings(start, names);
            collect_contract_expression_referenced_bindings(end, names);
            let previous = N::binder(item).is_some_and(|name| N::leave_scope(names, &name));
            collect_click_proposition_referenced_bindings(body, names);
            let _ = N::binder(item).is_some_and(|name| N::leave_scope(names, &name));
            if previous && let Some(name) = N::binder(item) {
                names.insert(name);
            }
        }
        SyntaxProposition::PredicateCall { name, .. }
            if crate::kernel::TerminationAtomKind::from_spelling(name).is_some() => {}
        SyntaxProposition::PredicateCall { arguments, .. } => {
            for argument in arguments {
                collect_contract_expression_referenced_bindings(argument, names);
            }
        }
    }
}

pub(in crate::surface) fn contract_let_substitutions(
    bindings: &[ContractLetBinding],
) -> BTreeMap<String, SyntaxTerm> {
    bindings
        .iter()
        .filter_map(|binding| {
            // Mathematical lets remain abbreviations until Integer lowering.
            // Substituting them here duplicates every referenced tree and
            // makes repeated binary let chains exponential in source size.
            // A machine `let` at an 8- or 16-bit type whose value does
            // arithmetic stays a binding too: its value's operators are that
            // type's (G2), which only the typed binding records.
            (binding.click_type != Some(ClickType::Integer)
                && !narrow_typed_arithmetic_let(binding))
            .then(|| {
                binding
                    .value()
                    .map(|value| (binding.name.clone(), value.clone()))
            })
            .flatten()
        })
        .collect()
}

/// Whether `binding` is `let name: T = value;` at an 8- or 16-bit `T` with
/// arithmetic at the root of its value.
fn narrow_typed_arithmetic_let(binding: &ContractLetBinding) -> bool {
    binding
        .value()
        .is_some_and(|value| narrow_typed_arithmetic(binding.click_type.as_ref(), value))
}

/// Whether `value` at type `click_type` is arithmetic at an 8- or 16-bit
/// type: its operators are that type's (G2), which spelling the value
/// alone, outside its typed binding, would lose to C's promotion.
pub(in crate::surface) fn narrow_typed_arithmetic(
    click_type: Option<&ClickType>,
    value: &SyntaxTerm,
) -> bool {
    matches!(
        click_type,
        Some(ClickType::Program(
            InterfaceType::Int8
                | InterfaceType::UInt8
                | InterfaceType::Int16
                | InterfaceType::UInt16
        ))
    ) && matches!(
        value,
        SyntaxTerm::Add(..)
            | SyntaxTerm::Subtract(..)
            | SyntaxTerm::Multiply(..)
            | SyntaxTerm::BitwiseAnd(..)
            | SyntaxTerm::BitwiseOr(..)
            | SyntaxTerm::BitwiseXor(..)
            | SyntaxTerm::BitwiseNot(..)
    )
}

/// The new surface name an execution theorem's `as` map gives one resource
/// instance of the target contract. The identity is the semantic key: an
/// unrelated instance that happens to share the declared spelling keeps its
/// own name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::surface) struct InstanceRename {
    pub(in crate::surface) name: String,
    pub(in crate::surface) identity: crate::kernel::InstanceRef,
    /// The identity the renamed reads take, when the new name denotes a
    /// different instance: a caller's instance bound to a callee's binder.
    /// `None` keeps the identity.
    pub(in crate::surface) target_identity: Option<InstanceId>,
}

/// Nothing is renamed. A values-only pass borrows this instead of allocating
/// an empty map.
static NO_INSTANCE_RENAMES: BTreeMap<String, InstanceRename> = BTreeMap::new();

/// Borrow ambient maps until the selected term tells us which replacements
/// it actually reads. Preparing a substitution never enumerates unrelated keys.
pub(in crate::surface) trait SubstitutionSourceMap: std::fmt::Debug {
    fn replacement(&self, name: &crate::kernel::BindingName) -> Option<&SyntaxTerm>;
}
impl SubstitutionSourceMap for BTreeMap<crate::kernel::BindingName, SyntaxTerm> {
    fn replacement(&self, name: &crate::kernel::BindingName) -> Option<&SyntaxTerm> {
        self.get(name)
    }
}
impl SubstitutionSourceMap for BTreeMap<String, SyntaxTerm> {
    fn replacement(&self, name: &crate::kernel::BindingName) -> Option<&SyntaxTerm> {
        name.named().and_then(|name| self.get(name))
    }
}
impl SubstitutionSourceMap for BTreeMap<SurfaceBinder, SyntaxTerm> {
    fn replacement(&self, name: &crate::kernel::BindingName) -> Option<&SyntaxTerm> {
        match name {
            crate::kernel::BindingName::Named(name) => {
                self.get(&SurfaceBinder::Written(name.clone()))
            }
            crate::kernel::BindingName::Generated(id) => self.get(&SurfaceBinder::Generated(*id)),
            _ => None,
        }
    }
}
impl SubstitutionSourceMap for BinderMap<SyntaxTerm> {
    fn replacement(&self, name: &crate::kernel::BindingName) -> Option<&SyntaxTerm> {
        self.get(name)
    }
}
impl SubstitutionSourceMap for PersistentBinderMap<SyntaxTerm> {
    fn replacement(&self, name: &crate::kernel::BindingName) -> Option<&SyntaxTerm> {
        self.get(name)
    }
}
impl SubstitutionSourceMap for BTreeMap<&str, SyntaxTerm> {
    fn replacement(&self, name: &crate::kernel::BindingName) -> Option<&SyntaxTerm> {
        name.named().and_then(|name| self.get(name))
    }
}

/// What one substitution pass replaces: values keyed by the name they replace,
/// and instance renames keyed by the declared instance name.
///
/// The two are separate maps because they replace different things. A value
/// substitution rewrites a whole expression wherever that name is read; a
/// rename only respells a resource instance, in the owner of a resource field
/// and in the binder of a named clause, and only where the instance identity
/// matches. Encoding a rename as a value would need a sentinel expression
/// shape, which every other reader of the map would then have to know about.
#[derive(Clone, Debug)]
pub(in crate::surface) struct ContractSubstitutions<'a> {
    source: Option<&'a dyn SubstitutionSourceMap>,
    values: PersistentBinderMap<SyntaxTerm>,
    program_values:
        PersistentMap<crate::kernel::BindingName, (SyntaxTerm, Arc<[crate::kernel::BindingName]>)>,
    references: PersistentBinderMap<Arc<[crate::kernel::BindingName]>>,
    free_references: PersistentMap<crate::kernel::BindingName, usize>,
    instance_renames: Cow<'a, BTreeMap<String, InstanceRename>>,
    body_instance: Option<(String, InstanceId)>,
    /// Whether a scalar field of the resource body being defined is replaced
    /// by the C name the kernel binds it to (see `resource_body_program_expression`).
    body_fields_as_program_names: bool,
    body_field_values: Option<&'a BTreeMap<String, SyntaxTerm>>,
    contract_result_only: bool,
    current_program_values: bool,
    call_captures: Option<&'a crate::surface::RecordedStates>,
    /// When set, a C declaration is written by its source name wherever that
    /// name resolves to it in these locals and no binder here shadows it, as
    /// the parser reads a proof that writes the name.
    source_names: Option<(
        &'a crate::kernel::LocalEnvironment,
        Cow<'a, BTreeSet<String>>,
    )>,
}

impl<'a> ContractSubstitutions<'a> {
    /// Value substitutions with no instance renamed.
    pub(in crate::surface) fn new<M: SubstitutionSourceMap>(values: &'a M) -> Self {
        let mut result = Self::indexed(std::iter::empty());
        result.source = Some(values);
        result
    }
    fn selected(&self, names: impl IntoIterator<Item = crate::kernel::BindingName>) -> Self {
        let Some(source) = self.source else {
            return self.clone();
        };
        let mut selected = self.clone();
        selected.source = None;
        for name in names {
            if let Some(value) = source.replacement(&name) {
                if matches!(
                    name,
                    crate::kernel::BindingName::Named(_) | crate::kernel::BindingName::Generated(_)
                ) {
                    selected.insert_value(name.clone().into(), value.clone());
                } else {
                    selected.insert_program_value(name.clone(), value.clone());
                }
            }
            if name.named().is_none()
                && let Some(spelling) = name.source_spelling()
            {
                let spelling = crate::kernel::BindingName::from(spelling);
                if let Some(value) = source.replacement(&spelling) {
                    selected.insert_value(spelling.into(), value.clone());
                }
            }
        }
        if self.contract_result_only {
            let name = crate::kernel::BindingName::from("result");
            if let Some(value) = source.replacement(&name) {
                selected.insert_value(name.into(), value.clone());
            }
        }
        selected
    }
    fn indexed(values: impl Iterator<Item = (SurfaceBinder, SyntaxTerm)>) -> Self {
        let mut result = Self {
            source: None,
            values: PersistentBinderMap::default(),
            program_values: PersistentMap::default(),
            references: PersistentBinderMap::default(),
            free_references: PersistentMap::default(),
            instance_renames: Cow::Borrowed(&NO_INSTANCE_RENAMES),
            body_instance: None,
            body_fields_as_program_names: false,
            body_field_values: None,
            contract_result_only: false,
            current_program_values: false,
            source_names: None,
            call_captures: None,
        };
        for (name, value) in values {
            result.insert_value(name, value);
        }
        result
    }
    fn insert_program_value(&mut self, name: crate::kernel::BindingName, value: SyntaxTerm) {
        if let Some((_, references)) = self.program_values.get(&name) {
            for binding in references.iter() {
                let count = *self
                    .free_references
                    .get(binding)
                    .expect("indexed program replacement");
                if count == 1 {
                    self.free_references.remove(binding);
                } else {
                    self.free_references.insert(binding.clone(), count - 1);
                }
            }
        }
        let references: Arc<[_]> = contract_expression_referenced_bindings(&value)
            .into_iter()
            .collect();
        for binding in references.iter() {
            let count = self.free_references.get(binding).copied().unwrap_or(0);
            self.free_references.insert(binding.clone(), count + 1);
        }
        self.program_values.insert(name, (value, references));
    }

    fn program_value(&self, name: &crate::kernel::BindingName) -> Option<&SyntaxTerm> {
        self.program_values
            .get(name)
            .map(|(value, _)| value)
            .or_else(|| self.value(name))
    }

    fn remove_value(&mut self, name: &SurfaceBinder) {
        if let Some(references) = self.references.get(name) {
            for binding in references.iter() {
                let count = *self
                    .free_references
                    .get(binding)
                    .expect("indexed replacement reference");
                if count == 1 {
                    self.free_references.remove(binding);
                } else {
                    self.free_references.insert(binding.clone(), count - 1);
                }
            }
        }
        self.values.remove(name);
        self.references.remove(name);
    }
    fn insert_value(&mut self, name: SurfaceBinder, value: SyntaxTerm) {
        self.remove_value(&name);
        let references: Arc<[_]> = contract_expression_referenced_bindings(&value)
            .into_iter()
            .collect();
        for binding in references.iter() {
            let count = self.free_references.get(binding).copied().unwrap_or(0);
            self.free_references.insert(binding.clone(), count + 1);
        }
        self.references.insert(name.clone(), references);
        self.values.insert(name, value);
    }

    /// Write each C declaration by its source name where it resolves in
    /// `locals`, and exact call captures by their recorded call result.
    pub(in crate::surface) fn with_source_names(
        values: &'a BTreeMap<String, SyntaxTerm>,
        locals: &'a crate::kernel::LocalEnvironment,
        call_captures: Option<&'a crate::surface::RecordedStates>,
    ) -> Self {
        Self {
            call_captures,
            source_names: Some((locals, Cow::Owned(BTreeSet::new()))),
            ..Self::new(values)
        }
    }

    fn call_capture(&self, name: &crate::kernel::BindingName) -> Option<SyntaxTerm> {
        let points = self.call_captures?;
        let (locals, _) = self.source_names.as_ref()?;
        if !name
            .local_id()
            .is_some_and(crate::kernel::LocalBindingId::is_temporary)
        {
            return None;
        }
        points.call_capture_expression(name, locals.get(name)?, None)
    }

    /// The source name `name` is written as here, if any.
    fn source_name(&self, name: &crate::kernel::BindingName) -> Option<String> {
        let (locals, bound) = self.source_names.as_ref()?;
        let source = locals.active_source_name(name)?;
        (!bound.contains(source)).then(|| source.to_owned())
    }

    /// Bind the postcondition return value without changing source C bindings
    /// or expressions read in historical states.
    pub(in crate::surface) fn for_contract_result(
        values: &'a BTreeMap<String, SyntaxTerm>,
    ) -> Self {
        Self {
            contract_result_only: true,
            ..Self::new(values)
        }
    }

    pub(in crate::surface) fn is_contract_result_binding(&self) -> bool {
        self.contract_result_only
    }

    /// Capture current C values without replacing the storage named by `&x`
    /// or changing a value explicitly read from a historical state.
    pub(in crate::surface) fn for_current_program_values(
        values: &'a BTreeMap<String, SyntaxTerm>,
    ) -> Self {
        Self {
            current_program_values: true,
            ..Self::new(values)
        }
    }

    /// Value substitutions that also spell each scalar field of the resource
    /// body being defined as the C name the kernel binds it to while folding
    /// or unfolding. Definition validation reads a field-bearing body this
    /// way, so a field and a matched constructor payload are checked alike.
    pub(in crate::surface) fn with_body_fields_as_program_names(
        values: &'a BTreeMap<String, SyntaxTerm>,
    ) -> Self {
        Self {
            body_fields_as_program_names: true,
            ..Self::new(values)
        }
    }

    /// Value substitutions together with the renames an execution theorem's
    /// `as` map states for the target contract's proof parameters.
    pub(in crate::surface) fn with_instance_renames<M: SubstitutionSourceMap>(
        values: &'a M,
        instance_renames: &'a BTreeMap<String, InstanceRename>,
    ) -> Self {
        Self {
            instance_renames: Cow::Borrowed(instance_renames),
            ..Self::new(values)
        }
    }

    /// Instantiate a resource body's own field reads as reads of the opened instance.
    pub(in crate::surface) fn with_body_instance<M: SubstitutionSourceMap>(
        values: &'a M,
        name: String,
        identity: InstanceId,
    ) -> Self {
        Self {
            body_instance: Some((name, identity)),
            ..Self::new(values)
        }
    }

    /// Instantiate the body of an explicit fold with its written field
    /// initializers. These are definition-bound fields, not reads of a
    /// newly constructed (and not yet owned) instance.
    pub(in crate::surface) fn for_fold_body(
        values: &'a BTreeMap<String, SyntaxTerm>,
        instance_renames: &'a BTreeMap<String, InstanceRename>,
    ) -> Self {
        Self {
            body_field_values: Some(values),
            ..Self::with_instance_renames(values, instance_renames)
        }
    }

    fn value<Q: binders::BinderKey + ?Sized>(&self, name: &Q) -> Option<&SyntaxTerm> {
        self.values.get(name)
    }

    /// The new surface name for the instance `owner`, when a rename was
    /// recorded for exactly that instance identity.
    pub(in crate::surface) fn instance_rename(
        &self,
        owner: &str,
        identity: impl Into<crate::kernel::InstanceRef>,
    ) -> Option<String> {
        let identity = identity.into();
        self.instance_renames
            .get(owner)
            .filter(|rename| rename.identity == identity)
            .map(|rename| rename.name.clone())
    }

    /// The new name and identity of the instance `owner`, when a rename was
    /// recorded for exactly that instance identity.
    fn instance_rename_target(
        &self,
        owner: &str,
        identity: crate::kernel::InstanceRef,
    ) -> Option<(String, crate::kernel::InstanceRef)> {
        if identity == crate::kernel::InstanceRef::Body
            && let Some((name, target)) = &self.body_instance
        {
            return Some((name.clone(), (*target).into()));
        }
        self.instance_renames
            .get(owner)
            .filter(|rename| rename.identity == identity)
            .map(|rename| {
                (
                    rename.name.clone(),
                    rename.target_identity.map_or(identity, Into::into),
                )
            })
    }

    /// The same pass under a binder that shadows `name`: inside that body the
    /// name is a binding, not something this pass replaces.
    fn without_binding(&self, name: &SurfaceBinder) -> Self {
        let mut result = self.clone();
        result.remove_value(name);
        if let Some(name) = name.written() {
            if result.instance_renames.contains_key(name) {
                result.instance_renames.to_mut().remove(name);
            }
            if let Some((_, bound)) = &mut result.source_names {
                bound.to_mut().insert(name.to_owned());
            }
        }
        result
    }
}

impl<'a> From<&'a BinderMap<SyntaxTerm>> for ContractSubstitutions<'a> {
    fn from(values: &'a BinderMap<SyntaxTerm>) -> Self {
        Self::new(values)
    }
}
impl<'a, N> From<&'a BTreeMap<N, SyntaxTerm>> for ContractSubstitutions<'a>
where
    BTreeMap<N, SyntaxTerm>: SubstitutionSourceMap,
{
    fn from(values: &'a BTreeMap<N, SyntaxTerm>) -> Self {
        Self::new(values)
    }
}

pub(in crate::surface) fn substitute_contract_expression<'a>(
    expression: &SyntaxTerm,
    substitutions: impl Into<ContractSubstitutions<'a>>,
) -> Result<SyntaxTerm, String> {
    substitute_contract_expression_in(expression, &substitutions.into())
}

pub(in crate::surface) fn contract_expression_has_explicit_program_result_reference(
    expression: &SyntaxTerm,
) -> bool {
    let mut pending = vec![expression];
    while let Some(expression) = pending.pop() {
        match expression {
            SyntaxTerm::ProgramBinding(name) if name == "result" => return true,
            SyntaxTerm::CUnary { operand, .. }
            | SyntaxTerm::MemoryLoad {
                pointer: operand, ..
            }
            | SyntaxTerm::Field { base: operand, .. }
            | SyntaxTerm::Negate(operand)
            | SyntaxTerm::Exact(operand)
            | SyntaxTerm::BitwiseNot(operand) => pending.push(operand),
            SyntaxTerm::ArrayIndex { base, indexes, .. } => {
                pending.push(base);
                pending.extend(indexes.iter());
            }
            crate::surface::binary_contract_expression!(left, right) => {
                pending.extend([left.as_ref(), right.as_ref()])
            }
            _ => {}
        }
    }
    false
}

// Pure functions have declared machine parameter types just as C functions do.
// Keep the conversion in both the application and its unfolded body: otherwise
// f(0) and f(word) after word == 0 name different typed applications, and a
// narrowing call can unfold the unconverted argument.
pub(in crate::surface) fn pure_function_parameter_scalar_type(
    parameter: &FunctionParameter,
) -> Option<ProgramType> {
    pure_function_scalar_type(parameter.click_type())
}

fn pure_function_scalar_type(click_type: &ClickType) -> Option<ProgramType> {
    let interface_type = click_type.interface_type()?;
    let target_type = interface_type.to_kernel_type();
    if !matches!(
        target_type,
        ProgramType::Bool
            | ProgramType::Int8
            | ProgramType::Int16
            | ProgramType::Int32
            | ProgramType::UInt8
            | ProgramType::UInt16
            | ProgramType::UInt32
            | ProgramType::Int64
            | ProgramType::UInt64
            | ProgramType::Int128
            | ProgramType::UInt128
            | ProgramType::Float32
            | ProgramType::Float64
    ) {
        return None;
    }
    Some(target_type)
}

pub(in crate::surface) fn pure_function_result_scalar_type(
    definition: &ClickFunctionDefinition,
) -> Option<ProgramType> {
    pure_function_scalar_type(definition.return_type()).filter(|ty| *ty != ProgramType::Bool)
}

/// The defining equality uses the same numeric return conversion as the
/// registered body. Pointer results retain their existing selected views.
pub(in crate::surface) fn pure_function_result_value(
    definition: &ClickFunctionDefinition,
    value: SyntaxTerm,
) -> SyntaxTerm {
    if definition.return_type() == &ClickType::Integer {
        // The declaration supplies the carrier even when the body consists
        // only of contextual numerals (for example, `if P { 1 } else { 0 }`).
        // Keep that context in the defining equation used by `unfold`.
        return SyntaxTerm::IntegerContext(Box::new(value));
    }
    let Some(target_type) = pure_function_result_scalar_type(definition) else {
        return value;
    };
    let lowered = ProgramExpression::Cast {
        expression: Box::new(
            contract_expression_as_program_expression(&value)
                .unwrap_or(crate::kernel::program_expression::int32_literal(0)),
        ),
        target_type,
        // At an 8- or 16-bit result the body's arithmetic is at that type
        // (G2); any other result keeps C's conversion as before.
        integer_mode: if matches!(
            target_type,
            ProgramType::Int8 | ProgramType::UInt8 | ProgramType::Int16 | ProgramType::UInt16
        ) {
            crate::kernel::IntegerCastMode::ResultConversion
        } else {
            crate::kernel::IntegerCastMode::CConversion
        },
        pointee_struct: None,
        pointee_struct_size: None,
        pointee_volatile: false,
        pointee_constant: false,
        explicit_qualification: false,
    };
    SyntaxTerm::CUnary {
        operand: Box::new(value),
        lowered,
    }
}

/// [`pure_function_parameter_argument`] for an argument whose type is
/// known: an argument already of the parameter's type needs no conversion,
/// so the instantiated body reads it as written, `cd(n - 1)` rather than
/// `cd(n as int32 - 1)`. The conversion is a no-op there, so the lowered body
/// is the same either way; only its spelling differs.
pub(in crate::surface) fn pure_function_parameter_argument_of_type(
    parameter: &FunctionParameter,
    argument: &SyntaxTerm,
    argument_type: Option<&crate::surface::ClickType>,
) -> SyntaxTerm {
    if argument_type.is_some_and(|argument_type| argument_type == parameter.click_type()) {
        return argument.clone();
    }
    // A `uint8` byte parameter reads unsigned bytes through a signed
    // character pointer, as a predicate's does ([`character_byte_view`]):
    // a string literal passed for `s: uint8[]` is read as `uint8`.
    if let Some(crate::surface::ClickType::Program(actual)) = argument_type
        && let Some(expected) = parameter.click_type().interface_type()
        && needs_character_byte_view(*actual, expected.to_kernel_type())
        && let Some(pointer) = contract_expression_as_program_expression(argument)
    {
        return SyntaxTerm::CUnary {
            operand: Box::new(argument.clone()),
            lowered: ProgramExpression::Cast {
                expression: Box::new(pointer),
                target_type: crate::kernel::ProgramType::UInt8Pointer,
                integer_mode: crate::kernel::IntegerCastMode::PointerCoercion,
                pointee_struct: None,
                pointee_struct_size: None,
                pointee_volatile: false,
                pointee_constant: false,
                explicit_qualification: false,
            },
        };
    }
    pure_function_parameter_argument(parameter, argument)
}

pub(in crate::surface) fn pure_function_parameter_argument(
    parameter: &FunctionParameter,
    argument: &SyntaxTerm,
) -> SyntaxTerm {
    let mut literal = argument;
    while let SyntaxTerm::Old(inner) = literal {
        literal = inner;
    }
    if let Some(ty) = parameter.click_type().interface_type()
        && argument_is_null_pointer_constant(literal, ty)
    {
        return SyntaxTerm::ProgramExpression(ProgramExpression::value(
            ProgramValue::typed_pointer(Address::null(), ty.to_kernel_type()),
        ));
    }
    let Some((target_type, integer_mode)) = pure_function_parameter_conversion(parameter) else {
        return argument.clone();
    };
    SyntaxTerm::CUnary {
        operand: Box::new(argument.clone()),
        // CUnary's operand is authoritative during lowering. Retain an exact
        // C spelling when one exists for printing and C-fragment substitution.
        lowered: ProgramExpression::Cast {
            expression: Box::new(
                contract_expression_as_program_expression(argument)
                    .unwrap_or(crate::kernel::program_expression::int32_literal(0)),
            ),
            target_type,
            integer_mode,
            pointee_struct: None,
            pointee_struct_size: None,
            pointee_volatile: false,
            pointee_constant: false,
            explicit_qualification: false,
        },
    }
}

/// Implicit argument conversions also apply when a helper's body is unfolded.
/// Unlike an authored void-pointer cast, the object-pointer coercion retains
/// the caller's provenance and selected bounds.
pub(in crate::surface) fn pure_function_parameter_conversion(
    parameter: &FunctionParameter,
) -> Option<(ProgramType, crate::kernel::IntegerCastMode)> {
    let kernel_type = parameter.click_type().interface_type()?.to_kernel_type();
    if matches!(kernel_type, ProgramType::VoidPointer | ProgramType::Pointer) {
        Some((kernel_type, crate::kernel::IntegerCastMode::PointerCoercion))
    } else {
        pure_function_parameter_scalar_type(parameter)
            .map(|target| (target, crate::kernel::IntegerCastMode::CConversion))
    }
}

/// The compiler-inserted byte view of a C character pointer named `name`.
/// A `uint8` predicate parameter reads unsigned bytes even when the source
/// target's plain `char` is signed. The conversion changes that read type
/// while retaining the source pointer's selected bounds. An authored byte
/// cast uses the separate explicit-cast rule and can widen to the root.
pub(in crate::surface) fn character_byte_view(
    name: impl Into<crate::kernel::BindingName>,
) -> SyntaxTerm {
    let name = name.into();
    SyntaxTerm::CUnary {
        operand: Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            name.clone(),
        ))),
        lowered: ProgramExpression::Cast {
            expression: Box::new(ProgramExpression::Variable(name.clone())),
            target_type: crate::kernel::ProgramType::UInt8Pointer,
            integer_mode: crate::kernel::IntegerCastMode::PointerCoercion,
            pointee_struct: None,
            pointee_struct_size: None,
            pointee_volatile: false,
            pointee_constant: false,
            explicit_qualification: false,
        },
    }
}

/// The pointer a [`character_byte_view`] views, if `expression` is one.
pub(in crate::surface) fn character_byte_view_name(expression: &SyntaxTerm) -> Option<&str> {
    let SyntaxTerm::CUnary { operand, lowered } = expression else {
        return None;
    };
    let (
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)),
        ProgramExpression::Cast {
            expression,
            target_type: crate::kernel::ProgramType::UInt8Pointer,
            pointee_struct: None,
            pointee_volatile: false,
            ..
        },
    ) = (operand.as_ref(), lowered)
    else {
        return None;
    };
    matches!(expression.as_ref(), ProgramExpression::Variable(inner) if inner == name)
        .then(|| name.named())
        .flatten()
}

/// Whether a value of C type `actual` passed where kernel type `expected`
/// is read needs the explicit [`character_byte_view`]: `expected` is
/// `uint8` bytes and `actual` is a signed character pointer or array.
pub(in crate::surface) fn needs_character_byte_view(
    actual: InterfaceType,
    expected: crate::kernel::ProgramType,
) -> bool {
    use crate::languages::c::syntax::PlainChar;
    matches!(
        expected,
        crate::kernel::ProgramType::UInt8Pointer | crate::kernel::ProgramType::UInt8Array(_)
    ) && matches!(
        actual,
        InterfaceType::CharPointer(PlainChar::Signed)
            | InterfaceType::CharArray(PlainChar::Signed, _)
            | InterfaceType::Int8Pointer
            | InterfaceType::Int8Array(_)
    )
}

/// Elaborates the C-string bridge in the top-level predicate calls of a
/// proposition: an argument that directly names a C value of signed
/// character pointer type, passed to a parameter of `uint8` bytes, becomes the
/// explicit [`character_byte_view`] of that value. `type_of` gives the C type
/// of a name in scope. Calls under a binder are left alone, since a binder may
/// shadow the name; their arguments still lower through the same view.
pub(in crate::surface) fn elaborate_character_byte_views(
    proposition: &SyntaxProposition,
    predicates: &PredicateEnvironment,
    type_of: &dyn Fn(&str) -> Option<InterfaceType>,
) -> Option<SyntaxProposition> {
    match proposition {
        SyntaxProposition::PredicateCall { name, arguments } => {
            let definition = predicates.get(name)?;
            let mut changed = false;
            let arguments = arguments
                .iter()
                .zip(definition.parameters())
                .map(|(argument, parameter)| {
                    let named = match argument {
                        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                            crate::kernel::BindingName::Named(name),
                        ))
                        | SyntaxTerm::Binding(name)
                        | SyntaxTerm::ProgramBinding(name) => Some(name),
                        _ => None,
                    };
                    match (named, parameter.click_type()) {
                        (Some(named), ClickType::Program(expected))
                            if type_of(named).is_some_and(|actual| {
                                needs_character_byte_view(actual, expected.to_kernel_type())
                            }) =>
                        {
                            changed = true;
                            character_byte_view(named)
                        }
                        _ => argument.clone(),
                    }
                })
                .collect::<Vec<_>>();
            changed.then(|| SyntaxProposition::PredicateCall {
                name: name.clone(),
                arguments,
            })
        }
        _ => None,
    }
}

pub(in crate::surface) fn contract_c_unary(
    operand: SyntaxTerm,
    lowered: ProgramExpression,
) -> SyntaxTerm {
    // Keep member syntax through casts so later instantiation can substitute
    // a state value such as old(p) into the authoritative Surface base.
    // A flattened C fragment cannot represent that substitution.
    if contract_expression_has_explicit_program_result_reference(&operand)
        || matches!(
            &operand,
            SyntaxTerm::Field { .. } | SyntaxTerm::CUnary { .. }
        )
    {
        SyntaxTerm::CUnary {
            operand: Box::new(operand),
            lowered,
        }
    } else {
        SyntaxTerm::ProgramExpression(lowered)
    }
}

/// `operand as target_type`, the node the parser builds for a written Click
/// cast. `operand` is authoritative; `lowered` keeps the cast and the operand
/// as a C expression when it is one, else a placeholder (see
/// `SyntaxTerm::CUnary`). Raising builds casts here too, so a raised cast is
/// the node its printed text parses to.
pub(in crate::surface) fn click_cast_term(
    operand: SyntaxTerm,
    target_type: crate::kernel::ProgramType,
    pointee_constant: bool,
    pointee_volatile: bool,
) -> SyntaxTerm {
    let expression = contract_expression_as_program_expression(&operand)
        .unwrap_or(crate::kernel::program_expression::int32_literal(0));
    SyntaxTerm::CUnary {
        operand: Box::new(operand),
        lowered: ProgramExpression::Cast {
            expression: Box::new(expression),
            target_type,
            // This cast was written in the contract. Pointer targets
            // use the specification cast rule, not the C conversion
            // marker also used for inserted pointer coercions, so a
            // byte pointer cast from `void *` forms the byte view as
            // the C conversion does (C11 6.3.2.3p7).
            integer_mode: if target_type.is_pointer() {
                crate::kernel::IntegerCastMode::Standard
            } else {
                crate::kernel::IntegerCastMode::CConversion
            },
            pointee_struct: None,
            pointee_struct_size: None,
            pointee_volatile,
            pointee_constant,
            explicit_qualification: false,
        },
    }
}

/// `byte_offset(operand, bytes)`, the node the parser builds for it; raising
/// builds it here too, as for [`click_cast_term`].
pub(in crate::surface) fn byte_offset_term(operand: SyntaxTerm, bytes: u32) -> SyntaxTerm {
    let lowered = |pointer| ProgramExpression::PointerOffsetBytes {
        pointer: Box::new(pointer),
        bytes: bytes.into(),
    };
    match contract_expression_as_program_expression(&operand) {
        Some(pointer) => contract_c_unary(operand, lowered(pointer)),
        None => SyntaxTerm::CUnary {
            operand: Box::new(operand),
            lowered: lowered(crate::kernel::program_expression::int32_literal(0)),
        },
    }
}

/// Whether the parser keeps this unary C operation over a placeholder
/// operand when its operand is not a C expression, such as a recorded
/// `region(N).result` under a cast, a typed load or `byte_offset`.
fn keeps_placeholder_operand(lowered: &ProgramExpression) -> bool {
    matches!(
        lowered,
        ProgramExpression::Cast { .. }
            | ProgramExpression::TypedLoad { .. }
            | ProgramExpression::PointerOffsetBytes { .. }
    )
}

/// How many member narrowings are stacked at the top of a pointer.
fn subobject_depth(mut pointer: &ProgramExpression) -> usize {
    let mut depth = 0;
    while let ProgramExpression::Subobject { pointer: inner, .. } = pointer {
        depth += 1;
        pointer = inner;
    }
    depth
}

pub(in crate::surface) fn c_unary_with_operand(
    lowered: &ProgramExpression,
    operand: ProgramExpression,
) -> ProgramExpression {
    let mut lowered = lowered.clone();
    match &mut lowered {
        ProgramExpression::AddressOf(expression) => {
            let mut operand = operand;
            // A member address selects the field's own bounds. Rebuilding
            // its source operand must keep that selection around the new
            // field pointer, including after a binding substitution. The
            // rebuilt field load may already be narrowed to the member, as
            // the parser's field pointer is; the address's own selection
            // still stacks on it, as it does where the clause was parsed.
            if let (
                ProgramExpression::TypedLoad {
                    pointer: original, ..
                },
                ProgramExpression::TypedLoad {
                    pointer: replacement,
                    ..
                },
            ) = (expression.as_ref(), &mut operand)
                && let ProgramExpression::Subobject { width, .. } = original.as_ref()
                && subobject_depth(original) > subobject_depth(replacement)
            {
                **replacement = ProgramExpression::Subobject {
                    pointer: Box::new((**replacement).clone()),
                    width: *width,
                };
            }
            **expression = operand;
        }
        ProgramExpression::Cast { expression, .. }
        | ProgramExpression::CheckedObjectAddress(expression)
        | ProgramExpression::Load(expression) => **expression = operand,
        ProgramExpression::PointerOffsetBytes { pointer, .. }
        | ProgramExpression::Subobject { pointer, .. }
        | ProgramExpression::TypedLoad { pointer, .. } => **pointer = operand,
        _ => unreachable!("CUnary stores a unary C operation"),
    }
    lowered
}

/// A projection rooted at an explicit C binding keeps that namespace even
/// though its lowered C fragment no longer carries the surface wrapper.
pub(in crate::surface) fn contract_expression_has_explicit_program_result_base(
    mut expression: &SyntaxTerm,
) -> bool {
    loop {
        match expression {
            SyntaxTerm::ProgramBinding(name) => return name == "result",
            SyntaxTerm::CUnary { operand: base, .. }
            | SyntaxTerm::MemoryLoad { pointer: base, .. }
            | SyntaxTerm::Field { base, .. }
            | SyntaxTerm::ArrayIndex { base, .. }
            | SyntaxTerm::Index(base, _) => expression = base,
            _ => return false,
        }
    }
}

pub(in crate::surface) fn substitute_contract_expression_in(
    expression: &SyntaxTerm,
    substitutions: &ContractSubstitutions<'_>,
) -> Result<SyntaxTerm, String> {
    if substitutions.source.is_some() {
        let mut names = BTreeSet::<crate::kernel::BindingName>::new();
        collect_contract_expression_referenced_bindings(expression, &mut names);
        let selected = substitutions.selected(names);
        return substitute_contract_expression_in(expression, &selected);
    }

    if matches!(expression, SyntaxTerm::Let { .. }) {
        return substitute_contract_let_chain(expression, substitutions);
    }
    substitute_contract_expression_node(expression, substitutions)
}

/// Retain scope snapshots and rebuild from the tail, preserving the original
/// order of capture renaming and initializer substitution without recursive
/// frames for every declaration. Persistent binding maps share each prefix.
fn substitute_contract_let_chain(
    expression: &SyntaxTerm,
    substitutions: &ContractSubstitutions<'_>,
) -> Result<SyntaxTerm, String> {
    let mut current = expression;
    let mut scoped = substitutions.clone();
    let mut frames = Vec::new();
    while let SyntaxTerm::Let {
        name,
        click_type,
        value,
        body,
    } = current
    {
        let mut inside = scoped.without_binding(name);
        let renamed = if substitutions_reference_name(&inside, name) {
            let fresh = SurfaceBinder::fresh();
            inside.insert_value(name.clone(), fresh.reference());
            fresh
        } else {
            name.clone()
        };
        frames.push((renamed, click_type.clone(), value.as_ref(), scoped));
        scoped = inside;
        current = body;
    }
    let mut result = substitute_contract_expression_in(current, &scoped)?;
    for (name, click_type, value, before) in frames.into_iter().rev() {
        let value = substitute_contract_expression_in(value, &before)?;
        result = SyntaxTerm::Let {
            name,
            click_type,
            value: Box::new(value),
            body: Box::new(result),
        };
    }
    Ok(result)
}

// Keep the large ordinary expression match out of the frame of each fold.
fn substitute_contract_expression_node(
    expression: &SyntaxTerm,
    substitutions: &ContractSubstitutions<'_>,
) -> Result<SyntaxTerm, String> {
    if let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) = expression
        && let Some(value) = substitutions.program_value(name)
    {
        return Ok(value.clone());
    }
    match expression {
        SyntaxTerm::IntegerContext(value) => Ok(SyntaxTerm::IntegerContext(Box::new(
            substitute_contract_expression_in(value, substitutions)?,
        ))),

        SyntaxTerm::Proposition(proposition) => Ok(SyntaxTerm::Proposition(Box::new(
            substitute_click_proposition_in(proposition, substitutions)?,
        ))),
        SyntaxTerm::Resource(subject) => Ok(SyntaxTerm::Resource(Box::new(
            substitute_resource_subject(subject, substitutions)?,
        ))),
        SyntaxTerm::RegionResult(_)
        | SyntaxTerm::RegionAllocation(_)
        | SyntaxTerm::RegionParameter { .. } => Ok(expression.clone()),
        SyntaxTerm::Lambda {
            parameters,
            result,
            body,
        } => {
            let mut scoped = substitutions.clone();
            for (name, _) in parameters {
                scoped = scoped.without_binding(name);
            }
            let parameters = parameters
                .iter()
                .map(|(name, ty)| {
                    if !substitutions_reference_name(&scoped, name) {
                        return (name.clone(), ty.clone());
                    }
                    let fresh = SurfaceBinder::fresh();
                    scoped.insert_value(name.clone(), fresh.reference());
                    (fresh, ty.clone())
                })
                .collect();
            let body = substitute_contract_expression_in(body, &scoped)?;
            Ok(SyntaxTerm::Lambda {
                parameters,
                result: result.clone(),
                body: Box::new(body),
            })
        }
        SyntaxTerm::Apply {
            function,
            arguments,
        } => Ok(SyntaxTerm::Apply {
            function: Box::new(substitute_contract_expression_in(function, substitutions)?),
            arguments: arguments
                .iter()
                .map(|argument| substitute_contract_expression_in(argument, substitutions))
                .collect::<Result<Vec<_>, _>>()?,
        }),

        SyntaxTerm::Old(_) | SyntaxTerm::At { .. } if substitutions.current_program_values => {
            Ok(expression.clone())
        }
        SyntaxTerm::CUnary { operand, lowered }
            if substitutions.current_program_values
                && matches!(
                    lowered,
                    ProgramExpression::AddressOf(_) | ProgramExpression::CheckedObjectAddress(_)
                )
                && matches!(
                    contract_expression_as_program_expression(operand),
                    Some(ProgramExpression::Variable(_))
                ) =>
        {
            Ok(expression.clone())
        }
        SyntaxTerm::CUnary { operand, lowered } => {
            let operand = substitute_contract_expression_in(operand, substitutions)?;
            let fragment = match contract_expression_as_program_expression(&operand) {
                Some(fragment) => fragment,
                None if keeps_placeholder_operand(lowered) => {
                    crate::kernel::program_expression::int32_literal(0)
                }
                None => return Err("C unary operand is not a C expression".to_string()),
            };
            Ok(SyntaxTerm::CUnary {
                lowered: c_unary_with_operand(lowered, fragment),
                operand: Box::new(operand),
            })
        }
        SyntaxTerm::MemoryLoad {
            pointer,
            value_type,
            volatile,
            pointee_constant,
        } => Ok(SyntaxTerm::MemoryLoad {
            pointer: Box::new(substitute_contract_expression_in(pointer, substitutions)?),
            value_type: *value_type,
            volatile: *volatile,
            pointee_constant: *pointee_constant,
        }),

        SyntaxTerm::IntegerLiteral(_) => Ok(expression.clone()),
        SyntaxTerm::ResourceField(access)
            if let Some(fields) = substitutions.body_field_values
                && access.identity == crate::kernel::InstanceRef::Body
                && access.children.is_empty() =>
        {
            fields.get(&access.field).cloned().ok_or_else(|| {
                format!(
                    "fold body field `{}` has no written initializer",
                    access.field
                )
            })
        }
        SyntaxTerm::ResourceField(_)
            if substitutions.body_fields_as_program_names
                && let Some(name) = resource_body_program_expression(expression) =>
        {
            Ok(SyntaxTerm::ProgramExpression(name))
        }
        SyntaxTerm::ResourceField(access) => Ok(SyntaxTerm::ResourceField(
            match substitutions.instance_rename_target(&access.owner, access.identity) {
                Some((owner, identity)) => ResourceFieldAccess {
                    owner,
                    identity,
                    ..access.clone()
                },
                None => access.clone(),
            },
        )),
        SyntaxTerm::Negate(inner) => Ok(SyntaxTerm::Negate(Box::new(
            substitute_contract_expression_in(inner, substitutions)?,
        ))),
        SyntaxTerm::Exact(inner) => Ok(SyntaxTerm::Exact(Box::new(
            substitute_contract_expression_in(inner, substitutions)?,
        ))),
        SyntaxTerm::AlgebraicVariable { name, .. } => Ok(substitutions
            .value(name)
            .cloned()
            .unwrap_or_else(|| expression.clone())),
        SyntaxTerm::Binding(name) => Ok(substitutions
            .value(name)
            .cloned()
            .unwrap_or_else(|| expression.clone())),
        SyntaxTerm::AlgebraicConstructor {
            algebraic_type,
            variant,
            arguments,
        } => Ok(SyntaxTerm::AlgebraicConstructor {
            algebraic_type: algebraic_type.clone(),
            variant: variant.clone(),
            arguments: arguments
                .iter()
                .map(|argument| substitute_contract_expression_in(argument, substitutions))
                .collect::<Result<Vec<_>, _>>()?,
        }),
        SyntaxTerm::AlgebraicMatch { scrutinee, arms } => Ok(SyntaxTerm::AlgebraicMatch {
            scrutinee: Box::new(substitute_contract_expression_in(scrutinee, substitutions)?),
            arms: arms
                .iter()
                .map(|arm| prepare_contract_match_arm(arm, substitutions))
                .collect::<Result<Vec<_>, String>>()?,
        }),
        SyntaxTerm::SequenceLiteral(elements) => Ok(SyntaxTerm::SequenceLiteral(
            elements
                .iter()
                .map(|element| substitute_contract_expression_in(element, substitutions))
                .collect::<Result<Vec<_>, _>>()?,
        )),
        SyntaxTerm::SequenceConcat(left, right) => Ok(SyntaxTerm::SequenceConcat(
            Box::new(substitute_contract_expression_in(left, substitutions)?),
            Box::new(substitute_contract_expression_in(right, substitutions)?),
        )),
        SyntaxTerm::QualifiedC { .. } | SyntaxTerm::ProgramBinding(_) => Ok(expression.clone()),
        SyntaxTerm::ArrayIndex {
            base,
            indexes,
            dimensions,
            lowered,
        } => Ok(SyntaxTerm::ArrayIndex {
            base: Box::new(substitute_contract_expression_in(base, substitutions)?),
            indexes: indexes
                .iter()
                .map(|index| substitute_contract_expression_in(index, substitutions))
                .collect::<Result<Vec<_>, _>>()?,
            dimensions: dimensions.clone(),
            lowered: if substitutions.is_contract_result_binding()
                && (contract_expression_has_explicit_program_result_reference(base)
                    || indexes
                        .iter()
                        .any(contract_expression_has_explicit_program_result_reference))
            {
                lowered.clone()
            } else {
                substitute_program_expression_in(lowered, substitutions)?
            },
        }),
        SyntaxTerm::ResourceWildcard => Ok(expression.clone()),
        SyntaxTerm::ResourceCount(resource) => {
            let ResourceClause::Declared {
                type_schema,
                resource_type_arguments,
                resource_arguments,
                access,
                kind,
                name,
                arguments,
                parameter_types,
            } = resource.as_ref()
            else {
                return Err("`count(...)` expects a declared resource".to_string());
            };
            Ok(SyntaxTerm::ResourceCount(Box::new(
                ResourceClause::Declared {
                    type_schema: type_schema.clone(),
                    resource_type_arguments: resource_type_arguments
                        .iter()
                        .map(|resource| {
                            crate::surface::verification::substitute_resource_clause_for_summary_in(
                                resource,
                                substitutions,
                            )
                        })
                        .collect::<Result<_, _>>()?,
                    resource_arguments: resource_arguments.clone(),
                    access: *access,
                    kind: *kind,
                    name: name.clone(),
                    arguments: arguments
                        .iter()
                        .map(|argument| match argument {
                            SyntaxTerm::ResourceWildcard => Ok(argument.clone()),
                            argument => substitute_contract_expression_in(argument, substitutions),
                        })
                        .collect::<Result<Vec<_>, _>>()?,
                    parameter_types: parameter_types.clone(),
                },
            )))
        }
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) => Ok(substitutions
            .value(name)
            .cloned()
            .unwrap_or_else(|| expression.clone())),
        SyntaxTerm::ProgramExpression(expression) => {
            substitute_program_expression_as_contract_in(expression, substitutions)
        }
        SyntaxTerm::Field {
            base,
            field,
            field_type,
            lowered,
            offset_bytes,
            pointee_struct,
        } => {
            let substituted_base = substitute_contract_expression_in(base, substitutions)?;
            // SymbolicMemory state field lowering uses the Surface base and only the
            // operation/type shape of `lowered`. An `old(...)` base cannot
            // be embedded in the cached C fragment.
            // A call's parameter object is read at that call's parameter
            // point, from its own layout, when the read is lowered.
            let state_base = matches!(
                &substituted_base,
                SyntaxTerm::Old(_)
                    | SyntaxTerm::At { .. }
                    | SyntaxTerm::Exact(_)
                    | SyntaxTerm::RegionParameter { .. }
            ) || super::annotations::region_parameter_read(&substituted_base)
                .is_some();
            Ok(SyntaxTerm::Field {
                pointee_struct: pointee_struct.clone(),
                base: Box::new(substituted_base),
                field: field.clone(),
                field_type: *field_type,
                lowered: if state_base
                    || (substitutions.is_contract_result_binding()
                        && contract_expression_has_explicit_program_result_base(base))
                {
                    lowered.clone()
                } else {
                    substitute_program_expression_in(lowered, substitutions)?
                },
                offset_bytes: *offset_bytes,
            })
        }
        SyntaxTerm::Old(_) | SyntaxTerm::At { .. } if substitutions.contract_result_only => {
            Ok(expression.clone())
        }
        SyntaxTerm::Old(expression) => Ok(SyntaxTerm::Old(Box::new(
            substitute_contract_expression_in(expression, substitutions)?,
        ))),
        SyntaxTerm::At {
            selector,
            expression,
        } => Ok(SyntaxTerm::At {
            selector: selector.clone(),
            expression: Box::new(substitute_contract_expression_in(
                expression,
                substitutions,
            )?),
        }),
        SyntaxTerm::Add(left, right) => Ok(SyntaxTerm::Add(
            Box::new(substitute_contract_expression_in(left, substitutions)?),
            Box::new(substitute_contract_expression_in(right, substitutions)?),
        )),
        SyntaxTerm::Subtract(left, right) => Ok(SyntaxTerm::Subtract(
            Box::new(substitute_contract_expression_in(left, substitutions)?),
            Box::new(substitute_contract_expression_in(right, substitutions)?),
        )),
        SyntaxTerm::Multiply(left, right) => Ok(SyntaxTerm::Multiply(
            Box::new(substitute_contract_expression_in(left, substitutions)?),
            Box::new(substitute_contract_expression_in(right, substitutions)?),
        )),
        SyntaxTerm::Divide(left, right) => Ok(SyntaxTerm::Divide(
            Box::new(substitute_contract_expression_in(left, substitutions)?),
            Box::new(substitute_contract_expression_in(right, substitutions)?),
        )),
        SyntaxTerm::Remainder(left, right) => Ok(SyntaxTerm::Remainder(
            Box::new(substitute_contract_expression_in(left, substitutions)?),
            Box::new(substitute_contract_expression_in(right, substitutions)?),
        )),
        SyntaxTerm::ShiftLeft(left, right) => Ok(SyntaxTerm::ShiftLeft(
            Box::new(substitute_contract_expression_in(left, substitutions)?),
            Box::new(substitute_contract_expression_in(right, substitutions)?),
        )),
        SyntaxTerm::RustShiftLeft(left, right) => Ok(SyntaxTerm::RustShiftLeft(
            Box::new(substitute_contract_expression_in(left, substitutions)?),
            Box::new(substitute_contract_expression_in(right, substitutions)?),
        )),
        SyntaxTerm::ShiftRight(left, right) => Ok(SyntaxTerm::ShiftRight(
            Box::new(substitute_contract_expression_in(left, substitutions)?),
            Box::new(substitute_contract_expression_in(right, substitutions)?),
        )),
        SyntaxTerm::RustShiftRight(left, right) => Ok(SyntaxTerm::RustShiftRight(
            Box::new(substitute_contract_expression_in(left, substitutions)?),
            Box::new(substitute_contract_expression_in(right, substitutions)?),
        )),
        SyntaxTerm::BitwiseAnd(left, right) => Ok(SyntaxTerm::BitwiseAnd(
            Box::new(substitute_contract_expression_in(left, substitutions)?),
            Box::new(substitute_contract_expression_in(right, substitutions)?),
        )),
        SyntaxTerm::BitwiseOr(left, right) => Ok(SyntaxTerm::BitwiseOr(
            Box::new(substitute_contract_expression_in(left, substitutions)?),
            Box::new(substitute_contract_expression_in(right, substitutions)?),
        )),
        SyntaxTerm::BitwiseXor(left, right) => Ok(SyntaxTerm::BitwiseXor(
            Box::new(substitute_contract_expression_in(left, substitutions)?),
            Box::new(substitute_contract_expression_in(right, substitutions)?),
        )),
        SyntaxTerm::BitwiseNot(expression) => Ok(SyntaxTerm::BitwiseNot(Box::new(
            substitute_contract_expression_in(expression, substitutions)?,
        ))),
        SyntaxTerm::Index(base, index) => Ok(substituted_index(
            substitute_contract_expression_in(base, substitutions)?,
            substitute_contract_expression_in(index, substitutions)?,
            substitutions,
            !array_reference_selects_state(base),
        )),
        SyntaxTerm::If {
            condition,
            then_branch,
            else_branch,
        } => Ok(SyntaxTerm::If {
            condition: Box::new(substitute_click_proposition_in(condition, substitutions)?),
            then_branch: Box::new(substitute_contract_expression_in(
                then_branch,
                substitutions,
            )?),
            else_branch: Box::new(substitute_contract_expression_in(
                else_branch,
                substitutions,
            )?),
        }),
        SyntaxTerm::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } => {
            let scoped = substitutions
                .without_binding(accumulator)
                .without_binding(item);
            let (accumulator, item, body) =
                prepare_contract_range_fold_body(accumulator, item, body, &scoped)?;
            Ok(SyntaxTerm::RangeFold {
                start: Box::new(substitute_contract_expression_in(start, substitutions)?),
                end: Box::new(substitute_contract_expression_in(end, substitutions)?),
                initial: Box::new(substitute_contract_expression_in(initial, substitutions)?),
                accumulator,
                item,
                body: Box::new(body),
            })
        }
        SyntaxTerm::Let {
            name,
            click_type,
            value,
            body,
        } => {
            let scoped = substitutions.without_binding(name);
            let (name, body) = prepare_contract_expression_binding_body(name, body, &scoped)?;
            Ok(SyntaxTerm::Let {
                name,
                click_type: click_type.clone(),
                value: Box::new(substitute_contract_expression_in(value, substitutions)?),
                body: Box::new(body),
            })
        }
        SyntaxTerm::MethodCall {
            receiver,
            method,
            arguments,
        } => Ok(SyntaxTerm::MethodCall {
            receiver: Box::new(substitute_contract_expression_in(receiver, substitutions)?),
            method: method.clone(),
            arguments: arguments
                .iter()
                .map(|argument| substitute_contract_expression_in(argument, substitutions))
                .collect::<Result<Vec<_>, _>>()?,
        }),
        SyntaxTerm::Call { name, arguments } => Ok(SyntaxTerm::Call {
            name: name.clone(),
            arguments: arguments
                .iter()
                .map(|argument| substitute_contract_expression_in(argument, substitutions))
                .collect::<Result<Vec<_>, _>>()?,
        }),
    }
}

fn substitute_program_expression_as_contract_in(
    expression: &ProgramExpression,
    substitutions: &ContractSubstitutions<'_>,
) -> Result<SyntaxTerm, String> {
    substitute_program_expression_as_contract_with_numerals_in(expression, substitutions, false)
}

pub(in crate::surface) fn substitute_program_expression_as_contract_with_numerals<'a>(
    expression: &ProgramExpression,
    substitutions: impl Into<ContractSubstitutions<'a>>,
    contextual_numerals: bool,
) -> Result<SyntaxTerm, String> {
    substitute_program_expression_as_contract_with_numerals_in(
        expression,
        &substitutions.into(),
        contextual_numerals,
    )
}

fn substitute_program_expression_as_contract_with_numerals_in(
    expression: &ProgramExpression,
    substitutions: &ContractSubstitutions<'_>,
    contextual_numerals: bool,
) -> Result<SyntaxTerm, String> {
    if substitutions.source.is_some() {
        let mut names = BTreeSet::<crate::kernel::BindingName>::new();
        collect_program_expression_referenced_bindings(expression, &mut names);
        let selected = substitutions.selected(names);
        return substitute_program_expression_as_contract_with_numerals_in(
            expression,
            &selected,
            contextual_numerals,
        );
    }

    match expression {
        ProgramExpression::Value(value)
            if contextual_numerals
                && let Some(bits) = value
                    .int32_word()
                    .and_then(|word| word.written_input_view().written_word32()) =>
        {
            let signed = bits as i32;
            let literal = SyntaxTerm::IntegerLiteral(i64::from(signed).unsigned_abs().to_string());
            Ok(if signed < 0 {
                SyntaxTerm::Negate(Box::new(literal))
            } else {
                literal
            })
        }
        ProgramExpression::Cast {
            expression: operand,
            ..
        } => {
            let operand = substitute_program_expression_as_contract_with_numerals_in(
                operand,
                substitutions,
                false,
            )?;
            Ok(match contract_expression_as_program_expression(&operand) {
                Some(fragment) => {
                    SyntaxTerm::ProgramExpression(c_unary_with_operand(expression, fragment))
                }
                None => SyntaxTerm::CUnary {
                    operand: Box::new(operand),
                    // The authoritative operand carries the state. The
                    // cached C operation supplies only its cast metadata.
                    lowered: expression.clone(),
                },
            })
        }
        ProgramExpression::Value(_) => Ok(SyntaxTerm::ProgramExpression(expression.clone())),
        // A step's result is spelled by its step.
        ProgramExpression::StepResult { step, origin, .. } => {
            crate::surface::diagnostics::step_result_expression(*step).ok_or_else(|| match origin {
                crate::kernel::StepOrigin::BuiltinConstantP => {
                    "the result of `__builtin_constant_p` has no source spelling".to_string()
                }
                crate::kernel::StepOrigin::Call(function) => {
                    format!("the result of the call to `{function}` has no source spelling")
                }
                crate::kernel::StepOrigin::Prior(local) => {
                    format!("the value `{local}` held before its update has no source spelling")
                }
                crate::kernel::StepOrigin::Value(what) => {
                    format!("the value of {what} has no source spelling")
                }
                crate::kernel::StepOrigin::Operator(kind) => format!(
                    "the value of {} has no source spelling",
                    crate::surface::diagnostics::describe_operator_kind(*kind)
                ),
            })
        }
        ProgramExpression::Variable(name) => Ok(substitutions
            .program_value(name)
            .cloned()
            .or_else(|| substitutions.call_capture(name))
            .or_else(|| {
                substitutions.source_name(name).map(|source| {
                    SyntaxTerm::ProgramExpression(ProgramExpression::Variable(source.into()))
                })
            })
            .unwrap_or_else(|| SyntaxTerm::ProgramExpression(expression.clone()))),
        ProgramExpression::Add(left, right) => Ok(SyntaxTerm::Add(
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                left,
                substitutions,
                contextual_numerals,
            )?),
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                right,
                substitutions,
                contextual_numerals,
            )?),
        )),
        ProgramExpression::Subtract(left, right) => Ok(SyntaxTerm::Subtract(
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                left,
                substitutions,
                contextual_numerals,
            )?),
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                right,
                substitutions,
                contextual_numerals,
            )?),
        )),
        ProgramExpression::Multiply(left, right) => Ok(SyntaxTerm::Multiply(
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                left,
                substitutions,
                contextual_numerals,
            )?),
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                right,
                substitutions,
                contextual_numerals,
            )?),
        )),
        ProgramExpression::Divide(left, right) => Ok(SyntaxTerm::Divide(
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                left,
                substitutions,
                contextual_numerals,
            )?),
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                right,
                substitutions,
                contextual_numerals,
            )?),
        )),
        ProgramExpression::Remainder(left, right) => Ok(SyntaxTerm::Remainder(
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                left,
                substitutions,
                contextual_numerals,
            )?),
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                right,
                substitutions,
                contextual_numerals,
            )?),
        )),
        ProgramExpression::ShiftLeft(left, right) => Ok(SyntaxTerm::ShiftLeft(
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                left,
                substitutions,
                contextual_numerals,
            )?),
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                right,
                substitutions,
                contextual_numerals,
            )?),
        )),
        ProgramExpression::RustShiftLeft(left, right) => Ok(SyntaxTerm::RustShiftLeft(
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                left,
                substitutions,
                contextual_numerals,
            )?),
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                right,
                substitutions,
                contextual_numerals,
            )?),
        )),
        ProgramExpression::ShiftRight(left, right) => Ok(SyntaxTerm::ShiftRight(
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                left,
                substitutions,
                contextual_numerals,
            )?),
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                right,
                substitutions,
                contextual_numerals,
            )?),
        )),
        ProgramExpression::RustShiftRight(left, right) => Ok(SyntaxTerm::RustShiftRight(
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                left,
                substitutions,
                contextual_numerals,
            )?),
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                right,
                substitutions,
                contextual_numerals,
            )?),
        )),
        ProgramExpression::BitwiseAnd(left, right) => Ok(SyntaxTerm::BitwiseAnd(
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                left,
                substitutions,
                contextual_numerals,
            )?),
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                right,
                substitutions,
                contextual_numerals,
            )?),
        )),
        ProgramExpression::BitwiseOr(left, right) => Ok(SyntaxTerm::BitwiseOr(
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                left,
                substitutions,
                contextual_numerals,
            )?),
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                right,
                substitutions,
                contextual_numerals,
            )?),
        )),
        ProgramExpression::BitwiseXor(left, right) => Ok(SyntaxTerm::BitwiseXor(
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                left,
                substitutions,
                contextual_numerals,
            )?),
            Box::new(substitute_program_expression_as_contract_with_numerals_in(
                right,
                substitutions,
                contextual_numerals,
            )?),
        )),
        ProgramExpression::BitwiseNot(expression) => Ok(SyntaxTerm::BitwiseNot(Box::new(
            substitute_program_expression_as_contract_with_numerals_in(
                expression,
                substitutions,
                contextual_numerals,
            )?,
        ))),
        ProgramExpression::Index(base, index) => Ok(substituted_index(
            substitute_program_expression_as_contract_with_numerals_in(
                base,
                substitutions,
                contextual_numerals,
            )?,
            substitute_program_expression_as_contract_with_numerals_in(
                index,
                substitutions,
                contextual_numerals,
            )?,
            substitutions,
            true,
        )),
        _ => Ok(SyntaxTerm::ProgramExpression(
            substitute_program_expression_in(expression, substitutions)?,
        )),
    }
}

fn array_reference_selects_state(expression: &SyntaxTerm) -> bool {
    match expression {
        SyntaxTerm::Old(_) | SyntaxTerm::At { .. } => true,
        SyntaxTerm::Add(left, right) => {
            array_reference_selects_state(left) || array_reference_selects_state(right)
        }
        SyntaxTerm::Subtract(left, _) => array_reference_selects_state(left),
        _ => false,
    }
}

// A fold parameter supplies a pointer value, not an array state. For
// example, substituting old(p) in the body's p[k] must read current memory
// through that value; Index(Old(p), k) would instead read the old array.
// An ordinary let expression keeps that distinction writable and replayable.
fn substituted_index(
    base: SyntaxTerm,
    index: SyntaxTerm,
    substitutions: &ContractSubstitutions<'_>,
    current_read: bool,
) -> SyntaxTerm {
    let base = if current_read && substitutions.body_field_values.is_some() {
        let binder = SurfaceBinder::fresh();
        SyntaxTerm::Let {
            name: binder.clone(),
            click_type: None,
            value: Box::new(base),
            body: Box::new(binder.reference()),
        }
    } else {
        base
    };
    SyntaxTerm::Index(Box::new(base), Box::new(index))
}

pub(in crate::surface) fn substitute_program_expression<'a>(
    expression: &ProgramExpression,
    substitutions: impl Into<ContractSubstitutions<'a>>,
) -> Result<ProgramExpression, String> {
    substitute_program_expression_in(expression, &substitutions.into())
}

pub(in crate::surface) fn substitute_program_expression_in(
    expression: &ProgramExpression,
    substitutions: &ContractSubstitutions<'_>,
) -> Result<ProgramExpression, String> {
    if substitutions.source.is_some() {
        let mut names = BTreeSet::<crate::kernel::BindingName>::new();
        collect_program_expression_referenced_bindings(expression, &mut names);
        let selected = substitutions.selected(names);
        return substitute_program_expression_in(expression, &selected);
    }

    match expression {
        ProgramExpression::StringLiteral(_)
        | ProgramExpression::Value(_)
        | ProgramExpression::FunctionAddress(_)
        | ProgramExpression::StepResult { .. } => Ok(expression.clone()),
        ProgramExpression::Variable(name) => {
            let Some(substitution) = substitutions.program_value(name) else {
                return Ok(substitutions.source_name(name).map_or_else(
                    || expression.clone(),
                    |source| ProgramExpression::Variable(source.into()),
                ));
            };
            contract_expression_as_program_expression(substitution).ok_or_else(|| {
                format!(
                    "cannot substitute non-C-fragment expression for `{name}` inside C fragment `{}`",
                    crate::surface::diagnostics::describe_program_expression(expression)
                )
            })
        }
        ProgramExpression::Cast {
            expression,
            target_type,
            integer_mode,
            pointee_struct,
            pointee_struct_size,
            pointee_volatile,
            pointee_constant,
            explicit_qualification,
        } => Ok(ProgramExpression::Cast {
            expression: Box::new(substitute_program_expression_in(expression, substitutions)?),
            target_type: *target_type,
            integer_mode: *integer_mode,
            pointee_struct: pointee_struct.clone(),
            pointee_struct_size: *pointee_struct_size,
            pointee_volatile: *pointee_volatile,
            pointee_constant: *pointee_constant,
            explicit_qualification: *explicit_qualification,
        }),
        ProgramExpression::Negate(expression) => Ok(ProgramExpression::Negate(Box::new(
            substitute_program_expression_in(expression, substitutions)?,
        ))),
        ProgramExpression::FloatNegate(expression) => Ok(ProgramExpression::FloatNegate(Box::new(
            substitute_program_expression_in(expression, substitutions)?,
        ))),
        ProgramExpression::EnumConstruct {
            enum_type,
            variant,
            fields,
        } => Ok(ProgramExpression::EnumConstruct {
            enum_type: *enum_type,
            variant: variant.clone(),
            fields: fields
                .iter()
                .map(|field| substitute_program_expression_in(field, substitutions))
                .collect::<Result<_, _>>()?,
        }),
        ProgramExpression::EnumField {
            value,
            variant,
            index,
        } => Ok(ProgramExpression::EnumField {
            value: Box::new(substitute_program_expression_in(value, substitutions)?),
            variant: variant.clone(),
            index: *index,
        }),
        ProgramExpression::EnumIs { value, variant } => Ok(ProgramExpression::EnumIs {
            value: Box::new(substitute_program_expression_in(value, substitutions)?),
            variant: variant.clone(),
        }),
        ProgramExpression::SliceLength(slice) => Ok(ProgramExpression::SliceLength(Box::new(
            substitute_program_expression_in(slice, substitutions)?,
        ))),
        ProgramExpression::SliceData(slice) => Ok(ProgramExpression::SliceData(Box::new(
            substitute_program_expression_in(slice, substitutions)?,
        ))),
        ProgramExpression::SliceFromRawParts { data, count } => {
            Ok(ProgramExpression::SliceFromRawParts {
                data: Box::new(substitute_program_expression_in(data, substitutions)?),
                count: Box::new(substitute_program_expression_in(count, substitutions)?),
            })
        }
        ProgramExpression::FloatClassification {
            expression,
            classification,
        } => Ok(ProgramExpression::FloatClassification {
            expression: Box::new(substitute_program_expression_in(expression, substitutions)?),
            classification: *classification,
        }),
        ProgramExpression::Ternary {
            condition,
            then_branch,
            else_branch,
        } => Ok(ProgramExpression::Ternary {
            condition: Box::new(substitute_program_expression_in(condition, substitutions)?),
            then_branch: Box::new(substitute_program_expression_in(
                then_branch,
                substitutions,
            )?),
            else_branch: Box::new(substitute_program_expression_in(
                else_branch,
                substitutions,
            )?),
        }),
        ProgramExpression::AddressOf(body) | ProgramExpression::CheckedObjectAddress(body)
            if substitutions.current_program_values
                && matches!(body.as_ref(), ProgramExpression::Variable(_)) =>
        {
            Ok(expression.clone())
        }
        ProgramExpression::AddressOf(body) => Ok(ProgramExpression::AddressOf(Box::new(
            substitute_program_expression_in(body, substitutions)?,
        ))),
        ProgramExpression::CheckedObjectAddress(body) => {
            Ok(ProgramExpression::CheckedObjectAddress(Box::new(
                substitute_program_expression_in(body, substitutions)?,
            )))
        }
        ProgramExpression::PointerOffsetBytes { pointer, bytes } => {
            Ok(ProgramExpression::PointerOffsetBytes {
                pointer: Box::new(substitute_program_expression_in(pointer, substitutions)?),
                bytes: *bytes,
            })
        }
        ProgramExpression::Subobject { pointer, width } => Ok(ProgramExpression::Subobject {
            pointer: Box::new(substitute_program_expression_in(pointer, substitutions)?),
            width: *width,
        }),
        ProgramExpression::LessThan(left, right) => Ok(ProgramExpression::LessThan(
            Box::new(substitute_program_expression_in(left, substitutions)?),
            Box::new(substitute_program_expression_in(right, substitutions)?),
        )),
        ProgramExpression::LessEqual(left, right) => Ok(ProgramExpression::LessEqual(
            Box::new(substitute_program_expression_in(left, substitutions)?),
            Box::new(substitute_program_expression_in(right, substitutions)?),
        )),
        ProgramExpression::GreaterThan(left, right) => Ok(ProgramExpression::GreaterThan(
            Box::new(substitute_program_expression_in(left, substitutions)?),
            Box::new(substitute_program_expression_in(right, substitutions)?),
        )),
        ProgramExpression::GreaterEqual(left, right) => Ok(ProgramExpression::GreaterEqual(
            Box::new(substitute_program_expression_in(left, substitutions)?),
            Box::new(substitute_program_expression_in(right, substitutions)?),
        )),
        ProgramExpression::Equal(left, right) => Ok(ProgramExpression::Equal(
            Box::new(substitute_program_expression_in(left, substitutions)?),
            Box::new(substitute_program_expression_in(right, substitutions)?),
        )),
        ProgramExpression::NotEqual(left, right) => Ok(ProgramExpression::NotEqual(
            Box::new(substitute_program_expression_in(left, substitutions)?),
            Box::new(substitute_program_expression_in(right, substitutions)?),
        )),
        ProgramExpression::Not(body) => Ok(ProgramExpression::Not(Box::new(
            substitute_program_expression_in(body, substitutions)?,
        ))),
        ProgramExpression::And(left, right) => Ok(ProgramExpression::And(
            Box::new(substitute_program_expression_in(left, substitutions)?),
            Box::new(substitute_program_expression_in(right, substitutions)?),
        )),
        ProgramExpression::Or(left, right) => Ok(ProgramExpression::Or(
            Box::new(substitute_program_expression_in(left, substitutions)?),
            Box::new(substitute_program_expression_in(right, substitutions)?),
        )),
        ProgramExpression::Add(left, right) => Ok(ProgramExpression::Add(
            Box::new(substitute_program_expression_in(left, substitutions)?),
            Box::new(substitute_program_expression_in(right, substitutions)?),
        )),
        ProgramExpression::Subtract(left, right) => Ok(ProgramExpression::Subtract(
            Box::new(substitute_program_expression_in(left, substitutions)?),
            Box::new(substitute_program_expression_in(right, substitutions)?),
        )),
        ProgramExpression::Multiply(left, right) => Ok(ProgramExpression::Multiply(
            Box::new(substitute_program_expression_in(left, substitutions)?),
            Box::new(substitute_program_expression_in(right, substitutions)?),
        )),
        ProgramExpression::Divide(left, right) => Ok(ProgramExpression::Divide(
            Box::new(substitute_program_expression_in(left, substitutions)?),
            Box::new(substitute_program_expression_in(right, substitutions)?),
        )),
        ProgramExpression::Remainder(left, right) => Ok(ProgramExpression::Remainder(
            Box::new(substitute_program_expression_in(left, substitutions)?),
            Box::new(substitute_program_expression_in(right, substitutions)?),
        )),
        ProgramExpression::ShiftLeft(left, right) => Ok(ProgramExpression::ShiftLeft(
            Box::new(substitute_program_expression_in(left, substitutions)?),
            Box::new(substitute_program_expression_in(right, substitutions)?),
        )),
        ProgramExpression::RustShiftLeft(left, right) => Ok(ProgramExpression::RustShiftLeft(
            Box::new(substitute_program_expression_in(left, substitutions)?),
            Box::new(substitute_program_expression_in(right, substitutions)?),
        )),
        ProgramExpression::ShiftRight(left, right) => Ok(ProgramExpression::ShiftRight(
            Box::new(substitute_program_expression_in(left, substitutions)?),
            Box::new(substitute_program_expression_in(right, substitutions)?),
        )),
        ProgramExpression::RustShiftRight(left, right) => Ok(ProgramExpression::RustShiftRight(
            Box::new(substitute_program_expression_in(left, substitutions)?),
            Box::new(substitute_program_expression_in(right, substitutions)?),
        )),
        ProgramExpression::BitwiseAnd(left, right) => Ok(ProgramExpression::BitwiseAnd(
            Box::new(substitute_program_expression_in(left, substitutions)?),
            Box::new(substitute_program_expression_in(right, substitutions)?),
        )),
        ProgramExpression::BitwiseOr(left, right) => Ok(ProgramExpression::BitwiseOr(
            Box::new(substitute_program_expression_in(left, substitutions)?),
            Box::new(substitute_program_expression_in(right, substitutions)?),
        )),
        ProgramExpression::BitwiseXor(left, right) => Ok(ProgramExpression::BitwiseXor(
            Box::new(substitute_program_expression_in(left, substitutions)?),
            Box::new(substitute_program_expression_in(right, substitutions)?),
        )),
        ProgramExpression::BitwiseNot(expression) => Ok(ProgramExpression::BitwiseNot(Box::new(
            substitute_program_expression_in(expression, substitutions)?,
        ))),
        ProgramExpression::Load(body) => Ok(ProgramExpression::Load(Box::new(
            substitute_program_expression_in(body, substitutions)?,
        ))),
        ProgramExpression::TypedLoad {
            pointer,
            value_type,
            volatile,
            pointee_constant,
            access_class,
            source,
        } => Ok(ProgramExpression::TypedLoad {
            pointer: Box::new(substitute_program_expression_in(pointer, substitutions)?),
            value_type: *value_type,
            volatile: *volatile,
            pointee_constant: *pointee_constant,
            access_class: access_class.clone(),
            source: source.clone(),
        }),
        ProgramExpression::Index(base, index) => Ok(ProgramExpression::Index(
            Box::new(substitute_program_expression_in(base, substitutions)?),
            Box::new(substitute_program_expression_in(index, substitutions)?),
        )),
    }
}

fn typed_memory_load_fragment(
    pointer: ProgramExpression,
    value_type: ProgramType,
    volatile: bool,
    pointee_constant: bool,
) -> ProgramExpression {
    ProgramExpression::TypedLoad {
        pointer: Box::new(pointer),
        value_type,
        volatile,
        pointee_constant,
        access_class: None,
        source: Default::default(),
    }
}

pub(in crate::surface) fn contract_expression_as_program_expression(
    expression: &SyntaxTerm,
) -> Option<ProgramExpression> {
    contract_expression_as_program_expression_resolving_fields(expression, &|_| None)
}

/// Converts a contract expression to a C fragment, letting `field` supply
/// the C spelling of a resource field access. Inside a resource body a scalar
/// field of the instance being defined is stable model data, which the kernel
/// binds by name exactly as it binds a matched constructor payload; every
/// other field access has no C spelling.
pub(in crate::surface) fn contract_expression_as_program_expression_resolving_fields(
    expression: &SyntaxTerm,
    field: &dyn Fn(&ResourceFieldAccess) -> Option<ProgramExpression>,
) -> Option<ProgramExpression> {
    let contract_expression_as_program_expression = |expression: &SyntaxTerm| {
        contract_expression_as_program_expression_resolving_fields(expression, field)
    };
    match expression {
        SyntaxTerm::IntegerContext(_) => None,

        SyntaxTerm::Proposition(_) => None,
        SyntaxTerm::Resource(_) => None,
        SyntaxTerm::RegionResult(_)
        | SyntaxTerm::RegionAllocation(_)
        | SyntaxTerm::RegionParameter { .. } => None,
        SyntaxTerm::Lambda { .. } | SyntaxTerm::Apply { .. } => None,

        SyntaxTerm::ResourceField(access) => field(access),
        SyntaxTerm::IntegerLiteral(value) => {
            let value = value.parse::<u64>().ok()?;
            Some(ProgramExpression::value(if value <= i32::MAX as u64 {
                int32(value as u32)
            } else if value <= i64::MAX as u64 {
                ProgramValue::Int64(OldMachineTerm::int64_constant(value as i64))
            } else {
                return Some(crate::kernel::program_expression::uint64_literal(value));
            }))
        }
        SyntaxTerm::Negate(inner) => {
            if let SyntaxTerm::IntegerLiteral(value) = inner.as_ref()
                && let Ok(value) = value.parse::<u64>()
                && value <= (i32::MAX as u64) + 1
            {
                return Some(crate::kernel::program_expression::int32_literal(
                    0u32.wrapping_sub(value as u32),
                ));
            }
            Some(ProgramExpression::Subtract(
                Box::new(crate::kernel::program_expression::int32_literal(0)),
                Box::new(contract_expression_as_program_expression(inner)?),
            ))
        }
        SyntaxTerm::AlgebraicVariable { .. }
        | SyntaxTerm::AlgebraicConstructor { .. }
        | SyntaxTerm::AlgebraicMatch { .. } => None,
        SyntaxTerm::SequenceLiteral(_) | SyntaxTerm::SequenceConcat(_, _) => None,
        SyntaxTerm::QualifiedC {
            lowered: expression,
            ..
        }
        | SyntaxTerm::ProgramExpression(expression) => Some(expression.clone()),
        SyntaxTerm::CUnary { operand, lowered } => Some(c_unary_with_operand(
            lowered,
            contract_expression_as_program_expression(operand)?,
        )),
        SyntaxTerm::MemoryLoad {
            pointer,
            value_type,
            volatile,
            pointee_constant,
        } => Some(typed_memory_load_fragment(
            contract_expression_as_program_expression(pointer)?,
            *value_type,
            *volatile,
            *pointee_constant,
        )),
        // Reads rooted at a copied argument need the recorded parameter
        // point, which the cached C fragment cannot represent.
        SyntaxTerm::Field { lowered, .. } | SyntaxTerm::ArrayIndex { lowered, .. } => {
            super::annotations::region_parameter_read(expression)
                .is_none()
                .then(|| lowered.clone())
        }
        SyntaxTerm::Binding(name) | SyntaxTerm::ProgramBinding(name) => {
            Some(ProgramExpression::Variable((name.clone()).into()))
        }
        SyntaxTerm::ResourceCount(_) => None,
        SyntaxTerm::ResourceWildcard => None,
        SyntaxTerm::Old(_) => None,
        SyntaxTerm::At { .. } => None,
        // An exact read names a state; it has no C spelling.
        SyntaxTerm::Exact(_) => None,
        SyntaxTerm::Add(left, right) => Some(ProgramExpression::Add(
            Box::new(contract_expression_as_program_expression(left)?),
            Box::new(contract_expression_as_program_expression(right)?),
        )),
        SyntaxTerm::Subtract(left, right) => Some(ProgramExpression::Subtract(
            Box::new(contract_expression_as_program_expression(left)?),
            Box::new(contract_expression_as_program_expression(right)?),
        )),
        SyntaxTerm::Multiply(left, right) => Some(ProgramExpression::Multiply(
            Box::new(contract_expression_as_program_expression(left)?),
            Box::new(contract_expression_as_program_expression(right)?),
        )),
        SyntaxTerm::Divide(left, right) => Some(ProgramExpression::Divide(
            Box::new(contract_expression_as_program_expression(left)?),
            Box::new(contract_expression_as_program_expression(right)?),
        )),
        SyntaxTerm::Remainder(left, right) => Some(ProgramExpression::Remainder(
            Box::new(contract_expression_as_program_expression(left)?),
            Box::new(contract_expression_as_program_expression(right)?),
        )),
        SyntaxTerm::ShiftLeft(left, right) => Some(ProgramExpression::ShiftLeft(
            Box::new(contract_expression_as_program_expression(left)?),
            Box::new(contract_expression_as_program_expression(right)?),
        )),
        SyntaxTerm::RustShiftLeft(left, right) => Some(ProgramExpression::RustShiftLeft(
            Box::new(contract_expression_as_program_expression(left)?),
            Box::new(contract_expression_as_program_expression(right)?),
        )),
        SyntaxTerm::ShiftRight(left, right) => Some(ProgramExpression::ShiftRight(
            Box::new(contract_expression_as_program_expression(left)?),
            Box::new(contract_expression_as_program_expression(right)?),
        )),
        SyntaxTerm::RustShiftRight(left, right) => Some(ProgramExpression::RustShiftRight(
            Box::new(contract_expression_as_program_expression(left)?),
            Box::new(contract_expression_as_program_expression(right)?),
        )),
        SyntaxTerm::BitwiseAnd(left, right) => Some(ProgramExpression::BitwiseAnd(
            Box::new(contract_expression_as_program_expression(left)?),
            Box::new(contract_expression_as_program_expression(right)?),
        )),
        SyntaxTerm::BitwiseOr(left, right) => Some(ProgramExpression::BitwiseOr(
            Box::new(contract_expression_as_program_expression(left)?),
            Box::new(contract_expression_as_program_expression(right)?),
        )),
        SyntaxTerm::BitwiseXor(left, right) => Some(ProgramExpression::BitwiseXor(
            Box::new(contract_expression_as_program_expression(left)?),
            Box::new(contract_expression_as_program_expression(right)?),
        )),
        SyntaxTerm::BitwiseNot(expression) => Some(ProgramExpression::BitwiseNot(Box::new(
            contract_expression_as_program_expression(expression)?,
        ))),
        SyntaxTerm::Index(base, index) => Some(ProgramExpression::Index(
            Box::new(contract_expression_as_program_expression(base)?),
            Box::new(contract_expression_as_program_expression(index)?),
        )),
        SyntaxTerm::If { .. } | SyntaxTerm::RangeFold { .. } | SyntaxTerm::Let { .. } => None,
        SyntaxTerm::MethodCall { .. } => None,
        SyntaxTerm::Call { name, arguments } => {
            rust_slice_component_program_expression(name, arguments)
        }
    }
}

/// The C spelling of an expression inside a resource body, where a scalar
/// field of the resource being defined is stable model data. The kernel binds
/// each C-typed field of an instance by name while it folds or unfolds the
/// body, just as it binds a matched constructor payload, so the field may
/// select a memory-range endpoint or supply a child argument. A field outside
/// a resource body, or of a non-C type, has no C spelling.
pub(in crate::surface) fn resource_body_program_expression(
    expression: &SyntaxTerm,
) -> Option<ProgramExpression> {
    contract_expression_as_program_expression_resolving_fields(expression, &|access| {
        (access.identity == crate::kernel::InstanceRef::Body
            && access.children.is_empty()
            && access
                .click_type
                .as_ref()
                .is_some_and(|click_type| click_type.interface_type().is_some()))
        .then(|| ProgramExpression::Variable((access.field.clone()).into()))
    })
}

pub(in crate::surface) fn c_comparison_operator(
    operator: ComparisonOperator,
) -> KernelComparisonOperator {
    match operator {
        ComparisonOperator::Equal => KernelComparisonOperator::Equal,
        ComparisonOperator::NotEqual => KernelComparisonOperator::NotEqual,
        ComparisonOperator::In => unreachable!("membership is lowered before C comparisons"),
        ComparisonOperator::LessThan => KernelComparisonOperator::LessThan,
        ComparisonOperator::LessEqual => KernelComparisonOperator::LessEqual,
        ComparisonOperator::GreaterThan => KernelComparisonOperator::GreaterThan,
        ComparisonOperator::GreaterEqual => KernelComparisonOperator::GreaterEqual,
    }
}

pub(in crate::surface) fn contract_expression_to_program_expression(
    expression: &SyntaxTerm,
) -> Option<ProgramExpression> {
    match expression {
        SyntaxTerm::IntegerContext(_) => None,

        SyntaxTerm::Proposition(_) => None,
        SyntaxTerm::Resource(_) => None,
        SyntaxTerm::RegionResult(_)
        | SyntaxTerm::RegionAllocation(_)
        | SyntaxTerm::RegionParameter { .. } => None,
        SyntaxTerm::Lambda { .. } | SyntaxTerm::Apply { .. } => None,

        SyntaxTerm::ResourceField(_) => None,
        SyntaxTerm::IntegerLiteral(_) | SyntaxTerm::Negate(_) => {
            resource_argument_to_program_expression(expression).ok()
        }
        SyntaxTerm::AlgebraicVariable { .. }
        | SyntaxTerm::AlgebraicConstructor { .. }
        | SyntaxTerm::AlgebraicMatch { .. } => None,
        SyntaxTerm::SequenceLiteral(_) | SyntaxTerm::SequenceConcat(_, _) => None,
        SyntaxTerm::QualifiedC {
            lowered: expression,
            ..
        }
        | SyntaxTerm::ProgramExpression(expression) => Some(expression.clone()),
        SyntaxTerm::CUnary { operand, lowered } => Some(c_unary_with_operand(
            lowered,
            contract_expression_to_program_expression(operand)?,
        )),
        SyntaxTerm::MemoryLoad {
            pointer,
            value_type,
            volatile,
            pointee_constant,
        } => Some(typed_memory_load_fragment(
            contract_expression_to_program_expression(pointer)?,
            *value_type,
            *volatile,
            *pointee_constant,
        )),
        // Reads rooted at a copied argument need the recorded parameter
        // point, which the cached C fragment cannot represent.
        SyntaxTerm::Field { lowered, .. } | SyntaxTerm::ArrayIndex { lowered, .. } => {
            super::annotations::region_parameter_read(expression)
                .is_none()
                .then(|| lowered.clone())
        }
        SyntaxTerm::Binding(name) | SyntaxTerm::ProgramBinding(name) => {
            Some(ProgramExpression::Variable((name.clone()).into()))
        }
        SyntaxTerm::ResourceCount(_) => None,
        SyntaxTerm::ResourceWildcard => None,
        SyntaxTerm::Old(_) => None,
        SyntaxTerm::At { .. } => None,
        // An exact read names a state; it has no C spelling.
        SyntaxTerm::Exact(_) => None,
        SyntaxTerm::Add(left, right) => Some(ProgramExpression::Add(
            Box::new(contract_expression_to_program_expression(left)?),
            Box::new(contract_expression_to_program_expression(right)?),
        )),
        SyntaxTerm::Subtract(left, right) => Some(ProgramExpression::Subtract(
            Box::new(contract_expression_to_program_expression(left)?),
            Box::new(contract_expression_to_program_expression(right)?),
        )),
        SyntaxTerm::Multiply(left, right) => Some(ProgramExpression::Multiply(
            Box::new(contract_expression_to_program_expression(left)?),
            Box::new(contract_expression_to_program_expression(right)?),
        )),
        SyntaxTerm::Divide(left, right) => Some(ProgramExpression::Divide(
            Box::new(contract_expression_to_program_expression(left)?),
            Box::new(contract_expression_to_program_expression(right)?),
        )),
        SyntaxTerm::Remainder(left, right) => Some(ProgramExpression::Remainder(
            Box::new(contract_expression_to_program_expression(left)?),
            Box::new(contract_expression_to_program_expression(right)?),
        )),
        SyntaxTerm::ShiftLeft(left, right) => Some(ProgramExpression::ShiftLeft(
            Box::new(contract_expression_to_program_expression(left)?),
            Box::new(contract_expression_to_program_expression(right)?),
        )),
        SyntaxTerm::RustShiftLeft(left, right) => Some(ProgramExpression::RustShiftLeft(
            Box::new(contract_expression_to_program_expression(left)?),
            Box::new(contract_expression_to_program_expression(right)?),
        )),
        SyntaxTerm::ShiftRight(left, right) => Some(ProgramExpression::ShiftRight(
            Box::new(contract_expression_to_program_expression(left)?),
            Box::new(contract_expression_to_program_expression(right)?),
        )),
        SyntaxTerm::RustShiftRight(left, right) => Some(ProgramExpression::RustShiftRight(
            Box::new(contract_expression_to_program_expression(left)?),
            Box::new(contract_expression_to_program_expression(right)?),
        )),
        SyntaxTerm::BitwiseAnd(left, right) => Some(ProgramExpression::BitwiseAnd(
            Box::new(contract_expression_to_program_expression(left)?),
            Box::new(contract_expression_to_program_expression(right)?),
        )),
        SyntaxTerm::BitwiseOr(left, right) => Some(ProgramExpression::BitwiseOr(
            Box::new(contract_expression_to_program_expression(left)?),
            Box::new(contract_expression_to_program_expression(right)?),
        )),
        SyntaxTerm::BitwiseXor(left, right) => Some(ProgramExpression::BitwiseXor(
            Box::new(contract_expression_to_program_expression(left)?),
            Box::new(contract_expression_to_program_expression(right)?),
        )),
        SyntaxTerm::BitwiseNot(expression) => Some(ProgramExpression::BitwiseNot(Box::new(
            contract_expression_to_program_expression(expression)?,
        ))),
        SyntaxTerm::Index(base, index) => Some(ProgramExpression::Index(
            Box::new(contract_expression_to_program_expression(base)?),
            Box::new(contract_expression_to_program_expression(index)?),
        )),
        SyntaxTerm::If { .. } | SyntaxTerm::RangeFold { .. } | SyntaxTerm::Let { .. } => None,
        SyntaxTerm::MethodCall { .. } => None,
        SyntaxTerm::Call { name, arguments } => {
            rust_slice_component_program_expression(name, arguments)
        }
    }
}

/// A Rust slice's component read where the program resolves the slice,
/// `bytes.len()` or `bytes.as_ptr()` for a slice local hiding a slice
/// parameter: as a C expression it names the binding the program resolves at
/// the point it is evaluated (`design/rust-slice-values.md`, step 3b).
fn rust_slice_component_program_expression(
    name: &str,
    arguments: &[SyntaxTerm],
) -> Option<ProgramExpression> {
    let [SyntaxTerm::ProgramBinding(slice)] = arguments else {
        return None;
    };
    let slice = Box::new(ProgramExpression::Variable(slice.as_str().into()));
    match name {
        crate::surface::RUST_SLICE_LEN | crate::surface::RUST_STR_LEN => {
            Some(ProgramExpression::SliceLength(slice))
        }
        crate::surface::RUST_SLICE_AS_PTR | crate::surface::RUST_STR_AS_PTR => {
            Some(ProgramExpression::SliceData(slice))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn integer_result_context_does_not_create_a_binding() {
        let source = "function constant() -> Integer { 4294967296 } function choose(x: Integer) -> Integer { if x == 0 { 1 } else { 2 } } theorem check() { ensures constant() == 4294967296 by { unfold(constant()); close(); } ensures choose(0) == 1 by { unfold(choose(0)); close(); } }";
        crate::surface::verify_c_sources(source, &[]).unwrap();
        let annotated = "theorem check(__click_integer_result: Integer) { ensures ((__click_integer_result + 1) : Integer) == __click_integer_result + 1 by close(); }";
        crate::surface::verify_c_sources(annotated, &[]).unwrap();
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.5s in the parallel gate"]
    fn integer_context_preserves_unbounded_arithmetic_and_rejects_machine_claims() {
        for source in [
            "theorem check() { ensures (4294967296 + 4294967296 : Integer) == 8589934592 by close(); }",
            "theorem check() { ensures (1 : Integer) == 1 by close(); }",
        ] {
            crate::surface::verify_c_sources(source, &[]).unwrap();
        }
        assert!(
            crate::surface::verify_c_sources(
                "theorem bad() { ensures (1 : Integer) == 2 by close(); }",
                &[]
            )
            .is_err()
        );
    }

    use super::*;

    #[test]
    fn contract_uint64_literal_ingress_preserves_written_identity() {
        use std::hash::{DefaultHasher, Hash, Hasher};

        let _session = crate::kernel::VerificationSession::enter();
        let hash = |expression: &ProgramExpression| {
            let mut hasher = DefaultHasher::new();
            expression.hash(&mut hasher);
            hasher.finish()
        };
        for bits in [1 << 63, u64::MAX] {
            let expression = contract_expression_as_program_expression(
                &SyntaxTerm::IntegerLiteral(bits.to_string()),
            )
            .unwrap();
            let ProgramExpression::Value(retained) = &expression else {
                panic!("typed literal");
            };
            let root = retained.root().expect("retained literal");
            assert_eq!(
                crate::kernel::MachineOperandView::Shared(root).written_literal_bits(),
                Some((crate::kernel::MachineIntegerType::UInt64, u128::from(bits)))
            );
            assert!(!root.has_cached_machine_leaf());
            let native = ProgramValue::uint64_literal(bits);
            let legacy = ProgramExpression::value(native.clone());
            assert_eq!(expression.cmp(&legacy), std::cmp::Ordering::Equal);
            assert_eq!(hash(&expression), hash(&legacy));
            assert_eq!(retained.old_form(), &native);
        }
        assert!(
            contract_expression_as_program_expression(&SyntaxTerm::IntegerLiteral(
                (u128::from(u64::MAX) + 1).to_string()
            ),)
            .is_none()
        );
    }

    #[test]
    fn reference_dependencies_survive_same_named_lexical_binders() {
        let carrier = crate::kernel::BindingName::reference_carrier("x");
        let expression = SyntaxTerm::Let {
            name: "x".into(),
            click_type: None,
            value: Box::new(SyntaxTerm::IntegerLiteral("0".into())),
            body: Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                carrier.clone(),
            ))),
        };
        assert_eq!(
            contract_expression_referenced_bindings(&expression),
            BTreeSet::from([carrier]),
        );
        assert_eq!(
            contract_expression_referenced_names(&expression),
            BTreeSet::from(["x".to_owned()]),
        );
        assert!(contract_expression_referenced_lexical_names(&expression).is_empty());
        let substituted = substitute_contract_expression(
            &expression,
            &BTreeMap::from([("x".to_owned(), SyntaxTerm::IntegerLiteral("7".into()))]),
        )
        .unwrap();
        assert_eq!(substituted, expression);
    }

    #[test]
    fn call_substitution_replaces_exact_reference_carriers_without_lexical_capture() {
        let carrier = crate::kernel::BindingName::reference_carrier("x");
        let variable = |name| SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name));
        let expression = SyntaxTerm::Let {
            name: "y".into(),
            click_type: None,
            value: Box::new(SyntaxTerm::IntegerLiteral("0".into())),
            body: Box::new(SyntaxTerm::Add(
                Box::new(variable(carrier.clone())),
                Box::new(SyntaxTerm::Binding("y".into())),
            )),
        };
        let replacements = BTreeMap::from([
            (carrier, variable("y".into())),
            (
                crate::kernel::BindingName::from("&x"),
                SyntaxTerm::IntegerLiteral("9".into()),
            ),
        ]);
        let actual = substitute_contract_expression(&expression, &replacements).unwrap();
        assert_eq!(
            contract_expression_referenced_bindings(&actual),
            BTreeSet::from(["y".into()])
        );
        let SyntaxTerm::Let { name, body, .. } = actual else {
            panic!("expected let")
        };
        assert!(matches!(name, SurfaceBinder::Generated(_)));
        let SyntaxTerm::Add(left, right) = *body else {
            panic!("expected sum")
        };
        assert_eq!(*left, variable("y".into()));
        assert_eq!(*right, name.reference());
    }

    #[test]
    fn logical_substitution_preserves_operators_points_and_bound_names() {
        let variable =
            |name: &str| SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.into()));
        let atom = |left: SyntaxTerm| SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::Equal,
            right: SyntaxTerm::ProgramExpression(crate::kernel::program_expression::int32_literal(
                0,
            )),
        };
        let build = |free: SyntaxTerm| {
            SyntaxProposition::And(
                Box::new(atom(free.clone())),
                Box::new(SyntaxProposition::Or(
                    Box::new(SyntaxProposition::Not(Box::new(atom(variable("y"))))),
                    Box::new(SyntaxProposition::Implies(
                        Box::new(atom(free.clone())),
                        Box::new(SyntaxProposition::At {
                            selector: ProgramPointSelector::Mark("entry".into()),
                            proposition: Box::new(SyntaxProposition::And(
                                Box::new(atom(free)),
                                Box::new(SyntaxProposition::ForAll {
                                    click_type: ClickType::Program(InterfaceType::Int32),
                                    name: "x".into(),
                                    written_name: None,
                                    body: Box::new(atom(variable("x"))),
                                }),
                            )),
                        }),
                    )),
                )),
            )
        };
        let replacement =
            SyntaxTerm::ProgramExpression(crate::kernel::program_expression::int32_literal(7));
        let actual = substitute_click_proposition(
            &build(variable("x")),
            &BTreeMap::from([("x".to_owned(), replacement.clone())]),
        )
        .unwrap();
        assert_eq!(actual, build(replacement));
    }

    #[test]
    fn expression_rewrite_respects_absolute_state_boundaries() {
        let x = SyntaxTerm::ProgramExpression(ProgramExpression::Variable("x".into()));
        let y = SyntaxTerm::ProgramExpression(ProgramExpression::Variable("y".into()));
        let old = |value| SyntaxTerm::Old(Box::new(value));
        let at = |label: &str, value| SyntaxTerm::At {
            selector: ProgramPointSelector::Mark(label.into()),
            expression: Box::new(value),
        };
        let pair = |left, right| SyntaxTerm::Add(Box::new(left), Box::new(right));
        for historical in [old(x.clone()), at("entry", x.clone())] {
            assert_eq!(
                rewrite_contract_expression_exact(
                    &pair(x.clone(), historical.clone()),
                    &x,
                    &y,
                    true
                ),
                (pair(y.clone(), historical), true),
            );
        }
        assert_eq!(
            rewrite_contract_expression_exact(
                &old(pair(x.clone(), x.clone())),
                &old(x.clone()),
                &old(y.clone()),
                true
            ),
            (old(pair(y.clone(), y.clone())), true),
        );
        assert_eq!(
            rewrite_contract_expression_exact(
                &at("entry", pair(x.clone(), x.clone())),
                &at("entry", x.clone()),
                &at("entry", y.clone()),
                true
            ),
            (at("entry", pair(y.clone(), y.clone())), true),
        );
        let historical = at("other", pair(x.clone(), x.clone()));
        assert_eq!(
            rewrite_contract_expression_exact(&historical, &at("entry", x), &at("entry", y), true),
            (historical, false),
        );
    }

    #[test]
    fn multidimensional_array_rewrite_updates_its_lowered_base() {
        let source_base = SyntaxTerm::ProgramExpression(ProgramExpression::Variable("old".into()));
        let target_base = SyntaxTerm::ProgramExpression(ProgramExpression::Variable("new".into()));
        let expression = SyntaxTerm::ArrayIndex {
            base: Box::new(source_base.clone()),
            indexes: vec![
                SyntaxTerm::ProgramExpression(crate::kernel::program_expression::int32_literal(0)),
                SyntaxTerm::ProgramExpression(crate::kernel::program_expression::int32_literal(1)),
            ],
            dimensions: vec![2, 2],
            lowered: ProgramExpression::Index(
                Box::new(ProgramExpression::Variable("old".into())),
                Box::new(crate::kernel::program_expression::int32_literal(1)),
            ),
        };
        let (rewritten, changed) =
            rewrite_contract_expression_exact(&expression, &source_base, &target_base, false);
        assert!(changed);
        let SyntaxTerm::ArrayIndex { lowered, .. } = rewritten else {
            panic!("array rewrite must retain its presentation node");
        };
        assert_eq!(
            lowered,
            ProgramExpression::Index(
                Box::new(ProgramExpression::Variable("new".into())),
                Box::new(crate::kernel::program_expression::int32_literal(1)),
            )
        );
    }

    #[test]
    fn multidimensional_array_rewrite_fails_closed_for_non_c_bases() {
        let source_base = SyntaxTerm::ProgramExpression(ProgramExpression::Variable("old".into()));
        let expression = SyntaxTerm::ArrayIndex {
            base: Box::new(source_base.clone()),
            indexes: vec![
                SyntaxTerm::ProgramExpression(crate::kernel::program_expression::int32_literal(0)),
                SyntaxTerm::ProgramExpression(crate::kernel::program_expression::int32_literal(1)),
            ],
            dimensions: vec![2, 2],
            lowered: ProgramExpression::Index(
                Box::new(ProgramExpression::Variable("old".into())),
                Box::new(crate::kernel::program_expression::int32_literal(1)),
            ),
        };
        let target = SyntaxTerm::Call {
            name: "not_a_c_fragment".into(),
            arguments: vec![],
        };
        let (rewritten, changed) =
            rewrite_contract_expression_exact(&expression, &source_base, &target, false);
        assert!(!changed);
        assert_eq!(rewritten, expression);
    }
}
