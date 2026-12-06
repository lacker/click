//! Elaborating and lowering a written comparison.
//!
//! Elaboration chooses the comparison's kind from both operands
//! (`design/typed-surface.md`); lowering then reads the kind and lowers each
//! operand the way the kind says, without inspecting the operands again.
use super::*;

impl AnnotationLowerer<'_> {
    /// Elaborate `left operator right` in the lowering context it is lowered
    /// in.
    pub(super) fn elaborate_comparison(
        &mut self,
        left: &SyntaxTerm,
        operator: ComparisonOperator,
        right: &SyntaxTerm,
        environment: &SpecElaborationContext,
    ) -> Result<SurfaceProposition<'static>, String> {
        self.with_elaborator(|elaborator| {
            elaborator.elaborate_comparison(
                left,
                operator,
                right,
                &TypingEnvironment::of(environment),
            )
        })
    }
}

impl Elaborator<'_> {
    /// Elaborate a proposition to Surface in the lowering context it is
    /// lowered in: its connectives, and each comparison directly under them
    /// with its kind. A comparison elaboration refuses becomes `Refused`
    /// with the reason, which lowering reports where it reaches the
    /// comparison. Connectives do not change the context, so each
    /// comparison is elaborated in the context lowering would use for it.
    pub(super) fn elaborate_proposition<'s>(
        &self,
        proposition: &'s SyntaxProposition,
        typing: &TypingEnvironment<'_>,
    ) -> SurfaceProposition<'s> {
        let mut surface = crate::surface::elaborate_connectives(proposition);
        let mut pending = vec![&mut surface];
        while let Some(node) = pending.pop() {
            match node {
                SurfaceProposition::And(left, right)
                | SurfaceProposition::Or(left, right)
                | SurfaceProposition::Implies(left, right) => {
                    pending.push(right);
                    pending.push(left);
                }
                SurfaceProposition::Not(body) => pending.push(body),
                SurfaceProposition::Untyped(std::borrow::Cow::Borrowed(
                    SyntaxProposition::Comparison {
                        left,
                        operator,
                        right,
                    },
                )) => {
                    *node = match self.elaborate_comparison(left, *operator, right, typing) {
                        Ok(comparison) => comparison,
                        Err(message) => SurfaceProposition::Refused { message },
                    };
                }
                SurfaceProposition::Untyped(std::borrow::Cow::Borrowed(
                    SyntaxProposition::Value(expression),
                )) => {
                    if let Some(value) = self.elaborate_proposition_value(expression, typing) {
                        *node = value;
                    }
                }
                SurfaceProposition::Untyped(std::borrow::Cow::Borrowed(
                    SyntaxProposition::Defined { expression },
                )) => {
                    // `defined(e)` claims `e`'s root operation reaches a
                    // value. An Integer operation always does, so the claim
                    // says nothing.
                    if self.contract_expression_is_integer(expression, typing) {
                        *node = SurfaceProposition::Refused {
                            message: format!(
                                "`defined` of the Integer expression `{}` states nothing: an Integer operation is always defined; `defined` applies to a C operation",
                                crate::surface::diagnostics::describe_contract_expression(
                                    expression
                                )
                            ),
                        };
                    } else if let Some(operand) = self.native_operand(expression, typing) {
                        *node = SurfaceProposition::Defined { operand };
                    }
                }
                SurfaceProposition::Untyped(std::borrow::Cow::Borrowed(
                    SyntaxProposition::FloatClassification {
                        expression,
                        classification,
                    },
                )) => {
                    if let Some(operand) = self.native_operand(expression, typing) {
                        *node = SurfaceProposition::FloatClassification {
                            operand,
                            classification: match classification {
                                syntax::CFloatClassification::Finite => {
                                    crate::kernel::FloatClassification::Finite
                                }
                                syntax::CFloatClassification::Infinite => {
                                    crate::kernel::FloatClassification::Infinite
                                }
                                syntax::CFloatClassification::Zero => {
                                    crate::kernel::FloatClassification::Zero
                                }
                                syntax::CFloatClassification::Subnormal => {
                                    crate::kernel::FloatClassification::Subnormal
                                }
                                syntax::CFloatClassification::Nan => {
                                    crate::kernel::FloatClassification::Nan
                                }
                            },
                        };
                    }
                }
                SurfaceProposition::Untyped(std::borrow::Cow::Borrowed(
                    SyntaxProposition::PredicateCall { name, arguments },
                )) => {
                    if let Some(predicate) = self.predicate_call(name, arguments, typing) {
                        *node = predicate;
                    }
                }
                SurfaceProposition::Untyped(std::borrow::Cow::Borrowed(
                    SyntaxProposition::Loadable { segment },
                )) => {
                    if let Some(element_width) = self.segment_element_width(segment, typing) {
                        *node = SurfaceProposition::Loadable {
                            segment: Box::new(segment.clone()),
                            element_width,
                        };
                    }
                }
                SurfaceProposition::Untyped(std::borrow::Cow::Borrowed(
                    SyntaxProposition::Separate { left, right },
                )) => {
                    if let Some(left) = self.surface_resource(left, typing)
                        && let Some(right) = self.surface_resource(right, typing)
                    {
                        *node = SurfaceProposition::Separate { left, right };
                    }
                }
                SurfaceProposition::Untyped(std::borrow::Cow::Borrowed(
                    SyntaxProposition::Contains { parent, child },
                )) => {
                    if let Some(parent) = self.surface_resource(parent, typing)
                        && let Some(child) = self.surface_resource(child, typing)
                    {
                        *node = SurfaceProposition::Contains { parent, child };
                    }
                }
                SurfaceProposition::Untyped(std::borrow::Cow::Borrowed(
                    SyntaxProposition::ResourceViewable { resource },
                )) => {
                    if let Some(resource) = self.surface_resource(resource, typing) {
                        *node = SurfaceProposition::ResourceViewable { resource };
                    }
                }
                SurfaceProposition::Untyped(std::borrow::Cow::Borrowed(
                    SyntaxProposition::IsA { class, pointer },
                )) => {
                    if let Some(pointer) = self.native_operand(pointer, typing) {
                        *node = SurfaceProposition::IsA {
                            class: class.clone(),
                            pointer,
                        };
                    }
                }
                _ => {}
            }
        }
        surface
    }

    /// The Surface form of a value claimed as a proposition, read as
    /// lowering reads it (`lower_proposition_value`):
    /// - a lambda application is its reduction;
    /// - a written `true` or `false` is that truth value;
    /// - a call of a `Prop` function is its body specialized for the
    ///   arguments, at the definition instantiated for them;
    /// - a written proposition is that proposition, elaborated as a clause;
    /// - a `let` of a `Prop` value is its body with the value substituted,
    ///   and a `let` of an Integer, native or algebraic value binds it for
    ///   its body;
    /// - `at(p, v)` is `v` elaborated where it is read, in that point's
    ///   scope;
    /// - a `bool` value `v` is the comparison `v == true`.
    ///
    /// Every other value stays `Untyped`, so lowering reads it as before:
    /// one whose elaboration fails, as a generic call whose type arguments
    /// do not follow from its arguments here. A value
    /// elaboration builds, such as a specialized body, is owned
    /// (`into_owned`), as no written clause holds it.
    fn elaborate_proposition_value(
        &self,
        expression: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<SurfaceProposition<'static>> {
        match lambdas::reduce_head(expression) {
            Ok(None) => {}
            Ok(Some(reduced)) => return self.elaborate_proposition_value(&reduced, typing),
            Err(_) => return None,
        }
        if let Some(value) = crate::surface::bool_literal_value(expression) {
            return Some(SurfaceProposition::Truth(value));
        }
        match expression {
            SyntaxTerm::Call { name, arguments }
                if self
                    .definitions
                    .functions
                    .get(name)
                    .is_some_and(|definition| {
                        definition.return_type() == &ClickType::Proposition
                    }) =>
            {
                let definition = self.definitions.functions.get(name)?;
                let definition = self
                    .instantiate_click_function_for_call(definition, arguments, typing)
                    .ok()?;
                let body = lambdas::specialize_call(&definition, arguments).ok()??;
                return self.elaborate_proposition_value(&body, typing);
            }
            SyntaxTerm::Proposition(proposition) => {
                return Some(self.elaborate_clause(proposition, typing).into_owned());
            }
            // The value read at that state, elaborated in that point's
            // scope, or in this one where the point has none here.
            SyntaxTerm::At {
                selector,
                expression: value,
            } => {
                let scope = typing
                    .at_point(selector, &self.point_inputs())
                    .ok()
                    .flatten();
                let body = match &scope {
                    Some(scope) => self.elaborate_proposition_value(value, &typing.over(&**scope)),
                    None => self.elaborate_proposition_value(value, typing),
                }?;
                return Some(SurfaceProposition::At {
                    selector: selector.clone(),
                    body: Box::new(body),
                    syntax: std::borrow::Cow::Owned(SyntaxProposition::Value(expression.clone())),
                });
            }
            SyntaxTerm::Let {
                name,
                click_type,
                value,
                body,
            } => return self.elaborate_let_value(name, click_type.as_ref(), value, body, typing),
            _ => {}
        }
        if self.contract_expression_click_type_in_scope(expression, typing, &mut Vec::new())
            != Some(ClickType::Program(InterfaceType::Bool))
        {
            return None;
        }
        let SyntaxProposition::Comparison {
            left,
            operator,
            right,
        } = crate::surface::bool_truth(expression.clone())
        else {
            unreachable!("a bool truth is a comparison");
        };
        self.elaborate_comparison(&left, operator, &right, typing)
            .ok()
    }

    /// The Surface form of `let name = value in body` claimed as a
    /// proposition, as lowering reads it: a `Prop` value substituted into
    /// the body; an Integer value, or a native one at a known type, bound
    /// for the body, which is elaborated with `name` at that type. An
    /// algebraic value is bound as written, for a body elaborated with
    /// `name` at its algebraic type; one whose type is not known here stays
    /// `Untyped`.
    fn elaborate_let_value(
        &self,
        name: &crate::surface::binders::SurfaceBinder,
        click_type: Option<&ClickType>,
        value: &SyntaxTerm,
        body: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<SurfaceProposition<'static>> {
        if self.contract_expression_click_type_in_scope(value, typing, &mut Vec::new())
            == Some(ClickType::Proposition)
        {
            let substituted = substitute_contract_expression(
                body,
                &BTreeMap::from([(name.clone(), value.clone())]),
            )
            .ok()?;
            return self.elaborate_proposition_value(&substituted, typing);
        }
        let (bound, declared) = if click_type == Some(&ClickType::Integer)
            || (click_type.is_none() && self.contract_expression_is_integer(value, typing))
        {
            (
                crate::surface::SurfaceLetValue::Integer(
                    self.integer_surface_term(value.clone(), typing),
                ),
                ClickType::Integer,
            )
        } else if matches!(click_type, Some(ClickType::Algebraic(_)))
            || contract_expression_is_algebraic(
                value,
                self.definitions.functions,
                typing,
                &mut Vec::new(),
            )
        {
            let declared = match click_type {
                Some(declared @ ClickType::Algebraic(_)) => declared.clone(),
                _ => self
                    .contract_expression_click_type_in_scope(value, typing, &mut Vec::new())
                    .filter(|declared| matches!(declared, ClickType::Algebraic(_)))?,
            };
            (
                crate::surface::SurfaceLetValue::Algebraic(
                    self.algebraic_surface_term(value.clone(), typing),
                ),
                declared,
            )
        } else {
            let declared = click_type.cloned().or_else(|| {
                self.contract_expression_click_type_in_scope(value, typing, &mut Vec::new())
            })?;
            (
                crate::surface::SurfaceLetValue::Native {
                    term: self.native_operand(value, typing)?,
                    click_type: click_type.cloned(),
                },
                declared,
            )
        };
        let body =
            self.elaborate_proposition_value(body, &typing.with_declared(name.clone(), declared))?;
        Some(SurfaceProposition::Let {
            name: name.clone(),
            value: bound,
            body: Box::new(body),
        })
    }

    /// The slice type of a comparison operand that reads a program slice,
    /// `s`, `old(s)` or `at(p, s)`; `None` for any other operand.
    fn comparison_slice_type(
        &self,
        term: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ProgramType> {
        match term {
            SyntaxTerm::ProgramExpression(expression) => {
                self.declarations.slice_expression_type(expression, typing)
            }
            SyntaxTerm::Old(inner) => self.comparison_slice_type(inner, typing),
            SyntaxTerm::At { expression, .. } => self.comparison_slice_type(expression, typing),
            _ => None,
        }
    }

    /// The typed Surface form of `left operator right`.
    pub(super) fn elaborate_comparison(
        &self,
        left: &SyntaxTerm,
        operator: ComparisonOperator,
        right: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Result<SurfaceProposition<'static>, String> {
        // A slice is one value, not its data pointer: a slice compared with
        // a thin pointer is written on `s.as_ptr()`
        // (`design/rust-slice-values.md`, "Source compatibility").
        for (slice, other) in [(left, right), (right, left)] {
            if self.comparison_slice_type(slice, typing).is_some()
                && self.comparison_slice_type(other, typing).is_none()
                && self.contract_pointer_element_type(other, typing).is_some()
            {
                let written = crate::surface::diagnostics::describe_contract_expression(slice);
                return Err(format!(
                    "`{written}` is a slice, not a pointer: a pointer comparison is written on its data pointer, `.as_ptr()`, as in `{written}.as_ptr() == p`"
                ));
            }
        }
        if let (Some(left_element), Some(right_element)) = (
            self.contract_pointer_element_type(left, typing),
            self.contract_pointer_element_type(right, typing),
        ) && left_element != right_element
        {
            return Err(format!(
                "incompatible pointer comparison: {:?} pointer and {:?} pointer; use a checked byte-view cast to compare byte views",
                left_element, right_element
            ));
        }
        // `x in s`: a native element and a sequence.
        if operator == ComparisonOperator::In {
            return Ok(SurfaceProposition::Comparison {
                kind: ComparisonKind::Sequence,
                left: self.native_surface_term(left.clone(), typing),
                operator,
                right: self.sequence_surface_term(right.clone(), typing),
            });
        }
        let left_is_integer = self.contract_expression_is_integer(left, typing);
        let right_is_integer = self.contract_expression_is_integer(right, typing);
        let left_is_integer = left_is_integer
            || (right_is_integer && matches!(left, SyntaxTerm::AlgebraicMatch { .. }));
        let right_is_integer = right_is_integer
            || (left_is_integer && matches!(right, SyntaxTerm::AlgebraicMatch { .. }));
        if left_is_integer || right_is_integer {
            if left_is_integer != right_is_integer
                && !(if left_is_integer {
                    is_unsuffixed_integer_literal_expression(right)
                } else {
                    is_unsuffixed_integer_literal_expression(left)
                })
            {
                return Err(
                    "mathematical Integer expressions cannot be compared with C values".to_string(),
                );
            }
            return Ok(SurfaceProposition::Comparison {
                kind: ComparisonKind::Integer,
                left: self.integer_surface_term(left.clone(), typing),
                operator,
                right: self.integer_surface_term(right.clone(), typing),
            });
        }
        // Two values of one struct are equal when each field is: the
        // constructor is injective, so the comparison is its fields'.
        if matches!(
            operator,
            ComparisonOperator::Equal | ComparisonOperator::NotEqual
        ) && let (Some((left_type, left_fields)), Some((right_type, right_fields))) = (
            struct_constructor_fields(left),
            struct_constructor_fields(right),
        ) && left_type == right_type
            && left_fields.len() == right_fields.len()
            && !left_fields.is_empty()
            && self
                .definitions
                .functions
                .algebraic_type_definitions
                .get(&left_type)
                .is_some_and(|definition| definition.struct_value().is_some())
        {
            let mut fields = None;
            for (left, right) in left_fields.iter().zip(&right_fields) {
                let field =
                    self.elaborate_comparison(left, ComparisonOperator::Equal, right, typing)?;
                fields = Some(match fields {
                    None => field,
                    Some(before) => SurfaceProposition::And(Box::new(before), Box::new(field)),
                });
            }
            let equal = fields.expect("a struct value has a field");
            return Ok(if operator == ComparisonOperator::Equal {
                equal
            } else {
                SurfaceProposition::Not(Box::new(equal))
            });
        }
        let has_algebraic = self.enum_program_value_type(left, typing).is_some()
            || self.enum_program_value_type(right, typing).is_some()
            || contract_expression_is_algebraic(
                left,
                self.definitions.functions,
                typing,
                &mut Vec::new(),
            )
            || contract_expression_is_algebraic(
                right,
                self.definitions.functions,
                typing,
                &mut Vec::new(),
            )
            || self.generic_call_returns_algebraic(left, typing)
            || self.generic_call_returns_algebraic(right, typing);
        if has_algebraic {
            if !matches!(
                operator,
                ComparisonOperator::Equal | ComparisonOperator::NotEqual
            ) {
                return Err("algebraic values support only `==` and `!=` comparisons".to_string());
            }
            return Ok(SurfaceProposition::Comparison {
                kind: ComparisonKind::Algebraic,
                left: self.algebraic_surface_term(left.clone(), typing),
                operator,
                right: self.algebraic_surface_term(right.clone(), typing),
            });
        }
        if contract_expression_is_sequence(left) || contract_expression_is_sequence(right) {
            if !matches!(
                operator,
                ComparisonOperator::Equal | ComparisonOperator::NotEqual
            ) {
                return Err("sequences support only `==` and `!=` comparisons".to_string());
            }
            return Ok(SurfaceProposition::Comparison {
                kind: ComparisonKind::Sequence,
                left: self.sequence_surface_term(left.clone(), typing),
                operator,
                right: self.sequence_surface_term(right.clone(), typing),
            });
        }
        Ok(SurfaceProposition::Comparison {
            kind: ComparisonKind::Native,
            left: self.native_surface_term(left.clone(), typing),
            operator,
            right: self.native_surface_term(right.clone(), typing),
        })
    }
}

impl AnnotationLowerer<'_> {
    /// Lower a Surface proposition. Connectives are lowered here, each over
    /// its operands' lowerings; a comparison by its elaborated kind; an
    /// `Untyped` construct by the Syntax lowering it had before it moved to
    /// Surface. Iterative, so a long chain needs no deep stack.
    pub(super) fn lower_surface_proposition(
        &mut self,
        proposition: &SurfaceProposition<'_>,
        environment: &SpecElaborationContext,
    ) -> Result<SpecProposition, String> {
        enum Frame<'p, 's> {
            Visit(&'p SurfaceProposition<'s>),
            BuildAnd,
            BuildOr,
            BuildImplies,
            BuildNot,
        }
        let mut frames = vec![Frame::Visit(proposition)];
        let mut lowered = Vec::new();
        while let Some(frame) = frames.pop() {
            let visit = match frame {
                Frame::Visit(visit) => visit,
                Frame::BuildNot => {
                    let body = lowered.pop().expect("lowered negation body");
                    lowered.push(SpecProposition::Not(Box::new(body)));
                    continue;
                }
                frame => {
                    let right = Box::new(lowered.pop().expect("lowered right operand"));
                    let left = Box::new(lowered.pop().expect("lowered left operand"));
                    lowered.push(match frame {
                        Frame::BuildAnd => SpecProposition::And(left, right),
                        Frame::BuildOr => SpecProposition::Or(left, right),
                        _ => SpecProposition::Implies(left, right),
                    });
                    continue;
                }
            };
            // One visit per node: a connective, an elaborated comparison, or
            // an untyped construct.
            #[cfg(test)]
            super::tests::PROPOSITION_VISITS.with(|visits| visits.set(visits.get() + 1));
            match visit {
                SurfaceProposition::And(left, right) => {
                    frames.extend([Frame::BuildAnd, Frame::Visit(right), Frame::Visit(left)]);
                }
                SurfaceProposition::Or(left, right) => {
                    frames.extend([Frame::BuildOr, Frame::Visit(right), Frame::Visit(left)]);
                }
                SurfaceProposition::Implies(left, right) => {
                    frames.extend([Frame::BuildImplies, Frame::Visit(right), Frame::Visit(left)]);
                }
                SurfaceProposition::Not(body) => {
                    frames.extend([Frame::BuildNot, Frame::Visit(body)]);
                }
                SurfaceProposition::Untyped(syntax) => {
                    lowered
                        .push(self.click_proposition_to_spec_proposition_one(syntax, environment)?);
                }
                // Elaboration refused the clause: report its reason.
                SurfaceProposition::Refused { message } => return Err(message.clone()),
                SurfaceProposition::Truth(value) => lowered.push(SpecProposition::Truth(*value)),
                // As the Syntax lowering binds a `let` claimed as a
                // proposition: the name holds the lowered value in the body.
                SurfaceProposition::Let { name, value, body } => {
                    let body_environment = self.let_body_environment(name, value, environment)?;
                    lowered.push(self.lower_surface_proposition(body, &body_environment)?);
                }
                // As the Syntax lowering checks definedness: the operand is
                // lowered in a context that checks its operations.
                SurfaceProposition::Defined { operand } => {
                    let mut checked_environment = environment.clone();
                    checked_environment.checking_definedness = true;
                    lowered.push(SpecProposition::OperationDefined(
                        self.lower_surface_native(operand, &checked_environment)?,
                    ));
                }
                // As the Syntax lowering applies a contract predicate.
                SurfaceProposition::ContractPredicate {
                    predicate,
                    function,
                    values,
                } => {
                    let function = match function {
                        crate::surface::SurfaceContractFunction::Address(value) => {
                            SpecExpression::ProgramExpression(ProgramExpression::value(
                                value.clone(),
                            ))
                        }
                        crate::surface::SurfaceContractFunction::Native(term) => {
                            self.lower_surface_native(term, environment)?
                        }
                    };
                    let mut arguments = vec![crate::kernel::SpecPredicateArgument::Value(function)];
                    for value in values {
                        arguments.push(crate::kernel::SpecPredicateArgument::Value(
                            self.lower_surface_native(value, environment)?,
                        ));
                    }
                    lowered.push(SpecProposition::Predicate {
                        resource_state_dependent: false,
                        name: predicate.clone(),
                        arguments,
                    })
                }
                // As the Syntax lowering applies a user predicate whose
                // parameters are C values.
                SurfaceProposition::UserPredicate {
                    definition,
                    arguments,
                } => lowered.push(self.lower_user_predicate(definition, arguments, environment)?),
                // As the Syntax lowering inlines a predicate with an
                // algebraic parameter.
                SurfaceProposition::InlinedPredicate {
                    definition,
                    arguments,
                    body,
                } => lowered.push(self.lower_inlined_predicate(
                    definition,
                    arguments,
                    body,
                    environment,
                )?),
                // As the Syntax lowering reads a segment's loadability, in
                // the state it names, at the width elaboration gave it.
                SurfaceProposition::Loadable {
                    segment,
                    element_width,
                } => {
                    let segment_environment =
                        self.spec_segment_environment(segment, environment)?;
                    // A base that does not lower where the segment is read
                    // refuses it before its width is compared.
                    let base = self
                        .lower_contract_segment_base_to_spec(&segment.base, &segment_environment)?;
                    #[cfg(debug_assertions)]
                    if let Ok(width) =
                        self.contract_segment_element_width(segment, &segment_environment)
                    {
                        debug_assert_eq!(
                            width, *element_width,
                            "segment `{segment:?}` elaborates to a width lowering does not read"
                        );
                    }
                    lowered.push(SpecProposition::MemoryLoadable {
                        point: segment_environment.current_point.clone(),
                        base,
                        start: self.lower_program_expression_to_spec(
                            &segment.start,
                            &segment_environment,
                        )?,
                        end: self
                            .lower_program_expression_to_spec(&segment.end, &segment_environment)?,
                        element_width: *element_width,
                    })
                }
                // As the Syntax lowering reads a termination atom.
                SurfaceProposition::TerminationAtom { predicate } => {
                    lowered.push(SpecProposition::Predicate {
                        name: predicate.clone(),
                        arguments: vec![],
                        resource_state_dependent: false,
                    })
                }
                // As the Syntax lowering reads the built-in predicates.
                SurfaceProposition::MutexHeld { mutex } => {
                    lowered.push(SpecProposition::MutexHeld(Box::new(
                        self.lower_surface_native(mutex, environment)?,
                    )))
                }
                SurfaceProposition::LittleEndian => lowered.push(SpecProposition::Predicate {
                    resource_state_dependent: false,
                    name: crate::kernel::LITTLE_ENDIAN_PREDICATE_NAME.into(),
                    arguments: vec![],
                }),
                SurfaceProposition::SameAllocation { left, right } => {
                    lowered.push(SpecProposition::Predicate {
                        resource_state_dependent: false,
                        name: crate::kernel::SAME_ALLOCATION_PREDICATE_NAME.to_string(),
                        arguments: vec![
                            crate::kernel::SpecPredicateArgument::Value(
                                self.lower_surface_native(left, environment)?,
                            ),
                            crate::kernel::SpecPredicateArgument::Value(
                                self.lower_surface_native(right, environment)?,
                            ),
                        ],
                    })
                }
                // As the Syntax lowering reads resource propositions.
                SurfaceProposition::Separate { left, right } => {
                    lowered.push(SpecProposition::ResourceSeparate {
                        left: self.lower_surface_resource(left, environment)?,
                        right: self.lower_surface_resource(right, environment)?,
                    })
                }
                SurfaceProposition::Contains { parent, child } => {
                    lowered.push(SpecProposition::ResourceContains {
                        parent: self.lower_surface_resource(parent, environment)?,
                        child: self.lower_surface_resource(child, environment)?,
                    })
                }
                SurfaceProposition::ResourceViewable { resource } => {
                    lowered.push(SpecProposition::ResourceViewable {
                        point: environment.current_point.clone(),
                        resource: self.lower_surface_resource(resource, environment)?,
                    })
                }
                // As the Syntax lowering classifies a float.
                SurfaceProposition::FloatClassification {
                    operand,
                    classification,
                } => lowered.push(SpecProposition::FloatClassification {
                    expression: self.lower_surface_native(operand, environment)?,
                    classification: *classification,
                }),
                // As the Syntax lowering states the type evidence about the
                // pointer, as a typed call's domain records it.
                SurfaceProposition::IsA { class, pointer } => {
                    lowered.push(SpecProposition::Predicate {
                        name: crate::kernel::object_type_predicate_name(class),
                        arguments: vec![crate::kernel::SpecPredicateArgument::Value(
                            self.lower_surface_native(pointer, environment)?,
                        )],
                        resource_state_dependent: false,
                    })
                }
                // The body is lowered in the context of the state it is read
                // at, as elaborated there.
                SurfaceProposition::At { selector, body, .. } => {
                    let scope = self.proposition_point_scope(selector, environment)?;
                    lowered.push(self.lower_surface_proposition(body, &scope)?);
                }
                // A quantifier binds as written and lowers the body
                // elaboration gave it.
                SurfaceProposition::Quantified { syntax, body, .. } => {
                    lowered.push(self.lower_elaborated_binder(syntax, body, environment)?);
                }
                // A range ranges over the item type elaboration chose,
                // between its elaborated endpoints.
                SurfaceProposition::Range {
                    quantifier,
                    item,
                    item_type,
                    start,
                    end,
                    body,
                    syntax,
                } => {
                    let (SyntaxProposition::RangeAll {
                        body: written_body, ..
                    }
                    | SyntaxProposition::RangeAny {
                        body: written_body, ..
                    }) = &**syntax
                    else {
                        unreachable!("a range elaborates from a written range");
                    };
                    let start = self.lower_surface_native(start, environment)?;
                    let end = self.lower_surface_native(end, environment)?;
                    lowered.push(self.lower_range_binder(
                        *quantifier == crate::surface::typed_surface::Quantifier::All,
                        item,
                        *item_type == ProgramType::UInt64,
                        start,
                        end,
                        written_body,
                        Some(body),
                        environment,
                    )?);
                }
                SurfaceProposition::Comparison {
                    kind,
                    left,
                    operator,
                    right,
                } => {
                    lowered.push(self.lower_surface_comparison(
                        *kind,
                        left,
                        *operator,
                        right,
                        environment,
                    )?);
                }
            }
        }
        Ok(lowered.pop().expect("lowered proposition has one root"))
    }

    /// Lower a native Surface term. A native operation is lowered as
    /// `lower_contract_expression_to_spec` lowers its Syntax form: the
    /// operator's Spec node over its operands' lowerings. Nothing before
    /// those arms applies to these operators: they are never pointer
    /// arithmetic, never refused as untyped pointer access, and never a
    /// region read. An `Untyped` term is lowered by that Syntax lowering.
    pub(super) fn lower_surface_native(
        &mut self,
        term: &SurfaceTerm,
        environment: &SpecElaborationContext,
    ) -> Result<SpecExpression, String> {
        use ArithmeticOperator as Op;
        match term {
            SurfaceTerm::Untyped(syntax) => {
                self.lower_contract_expression_to_spec(syntax, environment)
            }
            // Elaboration refused the term: report its reason.
            SurfaceTerm::Refused { message } => Err(message.clone()),
            SurfaceTerm::Old { operand } => {
                let entry = self.entry_scope(environment)?;
                self.lower_surface_native(operand, &entry)
            }
            SurfaceTerm::StateField {
                base,
                read,
                offset_bytes,
            } => {
                let pointer = self.lower_surface_native(base, environment)?;
                self.program_point_field_read(pointer, read, *offset_bytes, environment)
            }
            // As the Syntax lowering reads a resolved member offset or
            // subobject of its lowered operand.
            SurfaceTerm::PointerOffsetBytes { pointer, bytes } => {
                Ok(SpecExpression::PointerOffset {
                    pointer: Box::new(self.lower_surface_native(pointer, environment)?),
                    elements: Box::new(super::layout_offset_elements(*bytes)),
                    byte_width: 1,
                })
            }
            SurfaceTerm::Subobject { pointer, width } => Ok(SpecExpression::Subobject {
                pointer: Box::new(self.lower_surface_native(pointer, environment)?),
                width: *width,
            }),
            // As the Syntax lowering reads `base[index]` of an array field:
            // the aggregate's entry value where `root` projects one, the
            // current memory otherwise.
            SurfaceTerm::FieldElement {
                base,
                root,
                index,
                element,
            } => {
                let projection =
                    Some(root).filter(|root| self.projects_aggregate(root, environment));
                let pointer = self.lower_surface_native(
                    base,
                    &super::aggregate_projection_environment(projection, environment),
                )?;
                let index = self.lower_surface_native(index, environment)?;
                Ok(super::indexed_array_read(
                    projection,
                    environment.current_point.clone(),
                    pointer,
                    index,
                    *element,
                ))
            }
            // As the Syntax lowering reads a multidimensional access whose
            // indexes it lowers apart: the element at the row-major offset
            // from the base pointer.
            SurfaceTerm::MultiIndex {
                base,
                indexes,
                dimensions,
                element,
            } => {
                let pointer = self.lower_surface_native(base, environment)?;
                let mut offset = None;
                for (position, index) in indexes.iter().enumerate() {
                    let stride = dimensions[position + 1..]
                        .iter()
                        .try_fold(1u32, |stride, dimension| stride.checked_mul(*dimension))
                        .ok_or_else(|| "array stride overflow".to_string())?;
                    let mut term = self.lower_surface_native(index, environment)?;
                    if stride != 1 {
                        term = SpecExpression::Multiply(
                            Box::new(term),
                            Box::new(SpecExpression::int32_literal(stride)),
                        );
                    }
                    offset = Some(match offset {
                        None => term,
                        Some(previous) => SpecExpression::Add(Box::new(previous), Box::new(term)),
                    });
                }
                let offset = offset.ok_or_else(|| "array access requires an index".to_string())?;
                Ok(SpecExpression::MemoryLoad {
                    point: environment.current_point.clone(),
                    pointer: Box::new(SpecExpression::PointerOffset {
                        pointer: Box::new(pointer),
                        elements: Box::new(offset),
                        byte_width: element.byte_width(),
                    }),
                    value_type: *element,
                    exact: false,
                })
            }
            SurfaceTerm::Exact { operand, place } => {
                let read = self.lower_surface_native(operand, environment)?;
                super::exact_memory_read(read, place)
            }
            // As the Syntax lowering reaches a native conditional: its
            // condition, then its branches.
            SurfaceTerm::NativeIf {
                condition,
                then_branch,
                else_branch,
            } => Ok(SpecExpression::If {
                condition: Box::new(self.lower_surface_proposition(condition, environment)?),
                then_branch: Box::new(self.lower_surface_native(then_branch, environment)?),
                else_branch: Box::new(self.lower_surface_native(else_branch, environment)?),
            }),
            // As the Syntax lowering reaches an inlined application: its
            // specialized body.
            SurfaceTerm::Specialized { body } => self.lower_surface_native(body, environment),
            // As the Syntax lowering reads a slice operation.
            SurfaceTerm::SliceLength { slice } => Ok(SpecExpression::SliceLength(Box::new(
                self.lower_surface_native(slice, environment)?,
            ))),
            SurfaceTerm::SliceData { slice } => Ok(SpecExpression::SliceData(Box::new(
                self.lower_surface_native(slice, environment)?,
            ))),
            SurfaceTerm::SliceCast { slice, element } => Ok(SpecExpression::Cast(
                Box::new(self.lower_surface_native(slice, environment)?),
                ProgramType::SlicePointer(*element),
            )),
            SurfaceTerm::SliceFromRawParts { data, count } => {
                Ok(SpecExpression::SliceFromRawParts {
                    data: Box::new(self.lower_surface_native(data, environment)?),
                    count: Box::new(self.lower_surface_native(count, environment)?),
                })
            }
            SurfaceTerm::Requires { requirement, value } => Ok(SpecExpression::Requires {
                requirement: Box::new(self.lower_surface_proposition(requirement, environment)?),
                value: Box::new(self.lower_surface_native(value, environment)?),
            }),
            // As the Syntax lowering builds a literal chain: the base, then
            // each addend in source order, iteratively.
            SurfaceTerm::AddChain { base, addends } => {
                let mut lowered = self.lower_surface_native(base, environment)?;
                for addend in addends {
                    let addend = self.lower_surface_native(addend, environment)?;
                    lowered = SpecExpression::Add(Box::new(lowered), Box::new(addend));
                }
                Ok(lowered)
            }
            // As the Syntax lowering reaches a native `match`: a constructor
            // scrutinee selects its arm when some arm is not written as a
            // leaf; otherwise each arm is lowered with its bindings bound to
            // the variant's fields, and a constructor still selects its arm
            // unless every arm is a pure `int32`.
            SurfaceTerm::NativeMatch {
                scrutinee,
                arms,
                leaf_arms,
            } => {
                let scrutinee = self.lower_surface_algebraic(scrutinee, environment)?;
                let arm_shapes = || {
                    arms.iter()
                        .map(|arm| (arm.variant.as_str(), arm.bindings.as_slice()))
                };
                if leaf_arms.iter().any(|leaf| !leaf)
                    && let Some((selected, environment)) =
                        super::constructor_arm_scope(&scrutinee, arm_shapes(), environment)
                {
                    return self.lower_surface_native(&arms[selected].body, &environment);
                }
                let lowered_arms = arms
                    .iter()
                    .map(|arm| {
                        let fields = scrutinee
                            .algebraic_type
                            .variants
                            .iter()
                            .find(|variant| variant.name == arm.variant)
                            .map(|variant| variant.fields.clone())
                            .ok_or_else(|| format!("unknown match variant `{}`", arm.variant))?;
                        let body_environment =
                            self.symbolic_match_scope(environment, &arm.bindings, &fields)?;
                        Ok(crate::kernel::SpecAlgebraicMatchArm {
                            variant: arm.variant.clone(),
                            bindings: arm
                                .bindings
                                .iter()
                                .map(SurfaceBinder::kernel_name)
                                .collect(),
                            binding_types: fields,
                            body: self.lower_surface_native(&arm.body, &body_environment)?,
                        })
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                if !crate::kernel::scalar_match_has_pure_int32_arms(&lowered_arms)
                    && let Some((selected, environment)) =
                        super::constructor_arm_scope(&scrutinee, arm_shapes(), environment)
                {
                    return self.lower_surface_native(&arms[selected].body, &environment);
                }
                Ok(SpecExpression::AlgebraicMatch {
                    scrutinee: Box::new(scrutinee),
                    arms: lowered_arms,
                })
            }
            // As the Syntax lowering reads a typed read the front end built.
            SurfaceTerm::Read {
                pointer,
                value_type,
                ..
            } => Ok(SpecExpression::MemoryLoad {
                point: environment.current_point.clone(),
                pointer: Box::new(self.lower_surface_native(pointer, environment)?),
                value_type: *value_type,
                exact: false,
            }),
            // As the Syntax lowering reads through a typed load.
            SurfaceTerm::Dereference {
                pointer,
                value_type,
            } => Ok(SpecExpression::MemoryLoad {
                point: environment.current_point.clone(),
                pointer: Box::new(self.lower_surface_native(pointer, environment)?),
                value_type: *value_type,
                exact: false,
            }),
            SurfaceTerm::At { selector, operand } => {
                self.lower_surface_native_at(selector, operand, environment)
            }
            SurfaceTerm::IntegerLiteral {
                text,
                ty: LeafType::Program(ty),
            } => {
                let value: u64 = text
                    .parse()
                    .expect("a native literal elaborates only from a u64 value");
                Ok(SpecExpression::value(match ty {
                    ProgramType::Int32 => {
                        ProgramValue::Int32(OldMachineTerm::constant(value as u32))
                    }
                    ProgramType::Int64 => {
                        ProgramValue::Int64(OldMachineTerm::int64_constant(value as i64))
                    }
                    _ => return Ok(SpecExpression::uint64_literal(value)),
                }))
            }
            // A C variable is resolved at the program point exactly as the
            // Syntax lowering resolved it.
            SurfaceTerm::Name {
                name,
                ty: LeafType::Program(_),
            } => self.lower_program_expression_to_spec(
                &ProgramExpression::Variable(crate::kernel::BindingName::Named(name.clone())),
                environment,
            ),
            SurfaceTerm::IntegerLiteral {
                ty: LeafType::Integer,
                ..
            }
            | SurfaceTerm::Name {
                ty: LeafType::Integer,
                ..
            }
            | SurfaceTerm::ToInteger { .. }
            | SurfaceTerm::Truncating { .. }
            | SurfaceTerm::Apply { .. }
            | SurfaceTerm::IntegerIf { .. }
            | SurfaceTerm::IntegerLet { .. }
            | SurfaceTerm::IntegerMatch { .. }
            | SurfaceTerm::SequenceLiteral { .. }
            | SurfaceTerm::SequenceConcat { .. }
            | SurfaceTerm::IntegerContext { .. }
            | SurfaceTerm::AlgebraicConstructor { .. }
            | SurfaceTerm::AlgebraicApply { .. }
            | SurfaceTerm::AlgebraicMatch { .. }
            | SurfaceTerm::AlgebraicName { .. }
            | SurfaceTerm::AlgebraicVariable { .. }
            | SurfaceTerm::GeneratedInteger { .. }
            | SurfaceTerm::GeneratedAlgebraic { .. }
            | SurfaceTerm::RangeFold { .. }
            | SurfaceTerm::AlgebraicIf { .. }
            | SurfaceTerm::AlgebraicLet { .. }
            | SurfaceTerm::ToNat { .. }
            | SurfaceTerm::NatToInteger { .. }
            | SurfaceTerm::AlgebraicResourceField { .. }
            | SurfaceTerm::EnumValue { .. } => {
                unreachable!(
                    "a native operand is never an Integer literal, binder or conversion: {term:?}"
                )
            }
            SurfaceTerm::BitwiseNot { operand } => Ok(SpecExpression::BitwiseNot(Box::new(
                self.lower_surface_native(operand, environment)?,
            ))),
            // As the Syntax lowering reaches a C-valued fold: its endpoints,
            // then its seed, then its body with both binders bound.
            SurfaceTerm::NativeRangeFold {
                start,
                end,
                initial,
                accumulator,
                item,
                body,
            } => {
                let start = self.lower_surface_native(start, environment)?;
                let end = self.lower_surface_native(end, environment)?;
                let initial = self.lower_surface_native(initial, environment)?;
                self.native_range_fold(
                    start,
                    end,
                    initial,
                    accumulator,
                    item,
                    environment,
                    |lowerer, body_environment| {
                        lowerer.lower_surface_native(body, body_environment)
                    },
                )
            }
            // As the Syntax lowering applies a C-valued function: its
            // arguments at their parameters' types.
            SurfaceTerm::NativeApply {
                definition,
                arguments,
            } => {
                let result_type = definition
                    .return_type()
                    .interface_type()
                    .expect("elaborated as returning a C value");
                let arguments = self.lower_click_function_surface_arguments(
                    definition,
                    arguments,
                    environment,
                )?;
                Ok(self.native_function_application(definition, result_type, arguments))
            }
            // As the Syntax lowering converts an Integer to a machine
            // integer.
            SurfaceTerm::ToMachine {
                operand,
                destination,
            } => Ok(SpecExpression::IntegerToMachine {
                value: Box::new(self.lower_surface_integer(operand, environment)?),
                destination: *destination,
            }),
            // As the Syntax lowering reads a field: the read the front end
            // resolved.
            SurfaceTerm::Field { read } => self.lower_program_expression_to_spec(read, environment),
            // As the Syntax lowering binds a native `let`.
            SurfaceTerm::NativeLet {
                name,
                click_type,
                value,
                body,
            } => match &**value {
                crate::surface::SurfaceLetValue::Algebraic(value) => {
                    let value = self.lower_surface_algebraic(value, environment)?;
                    self.algebraic_let_to_spec(
                        name,
                        click_type.as_ref(),
                        value,
                        environment,
                        |lowerer, body_environment| {
                            lowerer.lower_surface_native(body, body_environment)
                        },
                    )
                }
                crate::surface::SurfaceLetValue::Native { term, .. } => {
                    let value = self.lower_surface_native(term, environment)?;
                    self.native_let_to_spec(
                        name,
                        click_type.as_ref(),
                        value,
                        environment,
                        |lowerer, body_environment| {
                            lowerer.lower_surface_native(body, body_environment)
                        },
                    )
                }
                crate::surface::SurfaceLetValue::Integer(_) => {
                    unreachable!("a native let elaborates no Integer value")
                }
            },
            // As the Syntax lowering casts a native operand.
            SurfaceTerm::Cast {
                operand,
                target_type,
                integer_mode,
            } => Ok(super::cast_to_spec(
                self.lower_surface_native(operand, environment)?,
                *target_type,
                *integer_mode,
            )),
            // As the Syntax lowering counts a population.
            SurfaceTerm::ResourceCount { name, arguments } => {
                let arguments = arguments
                    .iter()
                    .map(|argument| {
                        argument
                            .as_ref()
                            .map(|argument| self.lower_surface_native(argument, environment))
                            .transpose()
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                self.lower_resource_count(name, arguments, environment)
            }
            // As the Syntax lowering reads a region's recorded result.
            SurfaceTerm::RegionResult { region, .. } => {
                let retained_states = self
                    .retained_states
                    .ok_or("`.result` names a region of a function body being executed")?;
                Ok(SpecExpression::value(
                    retained_states
                        .region_result_value_at(region, environment.call_result_point.as_ref())?,
                ))
            }
            // As the Syntax lowering reads a region's recorded allocation.
            SurfaceTerm::RegionAllocation { region, .. } => {
                let retained_states = self
                    .retained_states
                    .ok_or("`.allocation` requires a function execution")?;
                Ok(SpecExpression::value(
                    retained_states.region_allocation(region)?,
                ))
            }
            // As the Syntax lowering reads a C name the program binds.
            SurfaceTerm::ProgramBinding { name, .. } => {
                self.lower_program_binding_to_spec(name, environment)
            }
            // As the Syntax lowering reads a resource's scalar field.
            SurfaceTerm::ResourceField { access } => {
                self.lower_native_resource_field(access, environment)
            }
            // As the Syntax lowering reads an address: the operand
            // lowered, then the address with `result` already resolved.
            SurfaceTerm::AddressOf {
                operand,
                expression,
            } => {
                self.lower_surface_native(operand, environment)?;
                let mut address_environment = environment.clone();
                address_environment.contract_result_in_scope = false;
                self.lower_program_expression_to_spec(expression, &address_environment)
            }
            // As the Syntax lowering reads a resolved C expression.
            SurfaceTerm::Program { expression } => {
                self.lower_program_expression_to_spec(expression, environment)
            }
            // As the Syntax lowering reads `array[index]`: the element at
            // `index` elements past the array's pointer, in the memory of
            // the state the name is read in.
            SurfaceTerm::Element {
                array,
                index,
                element,
            } => {
                let (point, pointer) = self.lower_surface_array(array, *element, environment)?;
                let index = self.lower_surface_native(index, environment)?;
                Ok(SpecExpression::MemoryLoad {
                    point,
                    pointer: Box::new(SpecExpression::PointerOffset {
                        pointer: Box::new(pointer),
                        elements: Box::new(index),
                        byte_width: element.byte_width(),
                    }),
                    value_type: *element,
                    exact: false,
                })
            }
            // As the Syntax lowering builds a pointer step: `p - k` moves
            // by `0 - k` elements.
            SurfaceTerm::PointerStep {
                pointer,
                elements,
                element_width,
                backward,
            } => {
                let pointer = Box::new(self.lower_surface_native(pointer, environment)?);
                let elements = self.lower_surface_native(elements, environment)?;
                let elements = if *backward {
                    SpecExpression::Subtract(
                        Box::new(SpecExpression::int32_literal(0)),
                        Box::new(elements),
                    )
                } else {
                    elements
                };
                Ok(SpecExpression::PointerOffset {
                    pointer,
                    elements: Box::new(elements),
                    byte_width: *element_width,
                })
            }
            SurfaceTerm::Binary {
                op,
                kind: ArithmeticKind::Native,
                left,
                right,
            } => {
                let left = Box::new(self.lower_surface_native(left, environment)?);
                let right = Box::new(self.lower_surface_native(right, environment)?);
                Ok(match op {
                    Op::Multiply => SpecExpression::Multiply(left, right),
                    Op::Divide => SpecExpression::Divide(left, right),
                    Op::Remainder => SpecExpression::Remainder(left, right),
                    Op::ShiftLeft => SpecExpression::ShiftLeft(left, right),
                    Op::RustShiftLeft => SpecExpression::RustShiftLeft(left, right),
                    Op::ShiftRight => SpecExpression::ShiftRight(left, right),
                    Op::RustShiftRight => SpecExpression::RustShiftRight(left, right),
                    Op::BitwiseAnd => SpecExpression::BitwiseAnd(left, right),
                    Op::BitwiseOr => SpecExpression::BitwiseOr(left, right),
                    Op::BitwiseXor => SpecExpression::BitwiseXor(left, right),
                    Op::Subtract => SpecExpression::Subtract(left, right),
                    Op::Add => SpecExpression::Add(left, right),
                })
            }
            // As the Syntax lowering reads `-n` of a literal `n` that an
            // `int32` holds once negated: that constant.
            SurfaceTerm::Negate {
                kind: ArithmeticKind::Native,
                operand,
            } => {
                if let SurfaceTerm::IntegerLiteral { text, .. } = operand.as_ref()
                    && let Ok(value) = text.parse::<u64>()
                    && value <= (i32::MAX as u64) + 1
                {
                    return Ok(SpecExpression::int32_literal(
                        0u32.wrapping_sub(value as u32),
                    ));
                }
                Ok(SpecExpression::Negate(Box::new(
                    self.lower_surface_native(operand, environment)?,
                )))
            }
            SurfaceTerm::Binary {
                kind: ArithmeticKind::Integer,
                ..
            }
            | SurfaceTerm::Negate {
                kind: ArithmeticKind::Integer,
                ..
            } => unreachable!("a native operand is never Integer arithmetic: {term:?}"),
        }
    }

    /// Lower an elaborated range fold as the Syntax lowering does: the
    /// initial value, then the accumulator and item variables, then the
    /// endpoints and the body, at the index elaboration chose.
    #[allow(clippy::too_many_arguments)]
    fn lower_surface_range_fold(
        &mut self,
        index: crate::surface::typed_surface::RangeFoldIndex,
        start: &SurfaceTerm,
        end: &SurfaceTerm,
        initial: &SurfaceTerm,
        accumulator: &crate::surface::binders::SurfaceBinder,
        item: &crate::surface::binders::SurfaceBinder,
        body: &SurfaceTerm,
        environment: &SpecElaborationContext,
    ) -> Result<crate::kernel::SpecIntegerExpression, String> {
        use crate::kernel::SpecIntegerExpression;
        use crate::surface::typed_surface::RangeFoldIndex;
        let initial = self.lower_surface_integer(initial, environment)?;
        let accumulator_variable = super::allocate_quantifier_variable(
            &mut self.next_quantifier_variable,
            self.quantifier_producer,
        )?;
        let item_variable = super::allocate_quantifier_variable(
            &mut self.next_quantifier_variable,
            self.quantifier_producer,
        )?;
        let mut body_environment = environment.clone();
        body_environment.integer_values.insert(
            accumulator.clone(),
            SpecIntegerExpression::Term(crate::kernel::IntegerTerm::var(accumulator_variable)),
        );
        let index = match index {
            RangeFoldIndex::Integer => {
                body_environment.integer_values.insert(
                    item.clone(),
                    SpecIntegerExpression::Term(crate::kernel::IntegerTerm::var(item_variable)),
                );
                crate::kernel::SpecIntegerRangeFoldIndex::Integer {
                    start: Box::new(self.lower_surface_integer(start, environment)?),
                    end: Box::new(self.lower_surface_integer(end, environment)?),
                }
            }
            RangeFoldIndex::Int32 | RangeFoldIndex::UInt64 => {
                let start = self.lower_surface_native(start, environment)?;
                let end = self.lower_surface_native(end, environment)?;
                // The index is the one declarations give the endpoints. A
                // `uint64` range reads its literal endpoints as `uint64`
                // values. Lowering's own rule recognizes `uint64` only from
                // the lowered form, so it can miss a declared one; it never
                // finds `uint64` where declarations do not.
                let (start, end, unsigned64) = if index == RangeFoldIndex::UInt64 {
                    super::range_fold_uint64_endpoints(start, end)
                } else {
                    super::range_fold_native_endpoints(start, end)
                };
                debug_assert!(
                    !unsigned64 || index == RangeFoldIndex::UInt64,
                    "a range fold's endpoints lower to `uint64` where elaboration found `int32`"
                );
                let item_term = OldMachineTerm::var(item_variable);
                body_environment.values.insert(
                    item.clone(),
                    SpecExpression::value(if index == RangeFoldIndex::UInt64 {
                        crate::kernel::MachineIntegerType::UInt64.symbolic_value(item_variable)
                    } else {
                        ProgramValue::Int32(item_term)
                    }),
                );
                let (start, end) = (Box::new(start), Box::new(end));
                if index == RangeFoldIndex::UInt64 {
                    crate::kernel::SpecIntegerRangeFoldIndex::UInt64 { start, end }
                } else {
                    crate::kernel::SpecIntegerRangeFoldIndex::Int32 { start, end }
                }
            }
        };
        let body = self.lower_surface_integer(body, &body_environment)?;
        Ok(SpecIntegerExpression::RangeFold {
            index,
            initial: Box::new(initial),
            accumulator: accumulator_variable,
            item: item_variable,
            body: Box::new(body),
        })
    }

    /// Lower an Integer Surface term. Integer arithmetic is lowered as
    /// `lower_contract_integer_to_spec` lowers it: one unit of integer work,
    /// then the operands, combined over Integer terms when both are terms.
    /// An `Untyped` term is lowered by that Syntax lowering.
    pub(super) fn lower_surface_integer(
        &mut self,
        term: &SurfaceTerm,
        environment: &SpecElaborationContext,
    ) -> Result<crate::kernel::SpecIntegerExpression, String> {
        use crate::kernel::SpecIntegerExpression;
        match term {
            SurfaceTerm::Untyped(syntax) => {
                self.lower_contract_integer_to_spec(syntax, environment)
            }
            // Elaboration refused the term: report its reason.
            SurfaceTerm::Refused { message } => Err(message.clone()),
            // As the Syntax lowering reaches a state reference: one unit of
            // integer work, then the operand in that point's context.
            // As the Syntax lowering reaches `to_integer`: one unit of
            // integer work, then the operand as an Integer or as the machine
            // integer it reads.
            // As the Syntax lowering reaches a truncating division: one unit
            // of integer work, then its Integer operands.
            // As the Syntax lowering reaches an application: one unit of
            // integer work, then its arguments at their parameters' types.
            SurfaceTerm::Apply {
                definition,
                arguments,
            } => {
                check_integer_lowering_work(1)?;
                let arguments = self.lower_click_function_surface_arguments(
                    definition,
                    arguments,
                    environment,
                )?;
                Ok(super::integer_function_application(
                    definition.name(),
                    arguments,
                ))
            }
            // As the Syntax lowering reaches an Integer `let`: one unit of
            // integer work, then the body with the name bound to the value.
            SurfaceTerm::IntegerLet { name, value, body } => {
                check_integer_lowering_work(1)?;
                let mut body_environment = environment.clone();
                match &**value {
                    crate::surface::SurfaceLetValue::Integer(value) => {
                        let value = self.lower_surface_integer(value, environment)?;
                        body_environment.values.remove(name);
                        body_environment.algebraic_values.remove(name);
                        body_environment.array_refs.remove(name);
                        body_environment.integer_values.insert(name.clone(), value);
                    }
                    crate::surface::SurfaceLetValue::Native { term, click_type } => {
                        let value = super::typed_let_program_value(
                            self.lower_surface_native(term, environment)?,
                            click_type.as_ref(),
                        );
                        body_environment.integer_values.remove(name);
                        body_environment.algebraic_values.remove(name);
                        body_environment.array_refs.remove(name);
                        body_environment.values.insert(name.clone(), value);
                    }
                    crate::surface::SurfaceLetValue::Algebraic(_) => {
                        unreachable!("an Integer let elaborates no algebraic value")
                    }
                }
                self.lower_surface_integer(body, &body_environment)
            }
            // As the Syntax lowering reaches an Integer `match`: one unit of
            // integer work, then the scrutinee, and each arm's body with its
            // bindings bound to the variant's fields.
            SurfaceTerm::IntegerMatch { scrutinee, arms } => {
                check_integer_lowering_work(1)?;
                let scrutinee = self.lower_surface_algebraic(scrutinee, environment)?;
                let mut lowered_arms = Vec::new();
                for arm in arms {
                    let fields = scrutinee
                        .algebraic_type
                        .variants
                        .iter()
                        .find(|variant| variant.name == arm.variant)
                        .map(|variant| variant.fields.clone())
                        .ok_or_else(|| format!("unknown match variant `{}`", arm.variant))?;
                    let body_environment =
                        self.symbolic_match_scope(environment, &arm.bindings, &fields)?;
                    let body = self.lower_surface_integer(&arm.body, &body_environment)?;
                    lowered_arms.push(crate::kernel::SpecIntegerMatchArm {
                        variant: arm.variant.clone(),
                        bindings: arm
                            .bindings
                            .iter()
                            .map(SurfaceBinder::kernel_name)
                            .collect(),
                        binding_types: fields.clone(),
                        binding_variables: super::match_binding_variables(
                            &body_environment,
                            &arm.bindings,
                            &fields,
                        ),
                        body: Box::new(body),
                    });
                }
                Ok(SpecIntegerExpression::AlgebraicMatch {
                    scrutinee: Box::new(scrutinee),
                    arms: lowered_arms,
                })
            }
            // As the Syntax lowering reaches an Integer conditional: one unit
            // of integer work, then its condition and its branches.
            SurfaceTerm::IntegerIf {
                condition,
                then_branch,
                else_branch,
            } => {
                check_integer_lowering_work(1)?;
                Ok(SpecIntegerExpression::If {
                    condition: Box::new(self.lower_surface_proposition(condition, environment)?),
                    then_branch: Box::new(self.lower_surface_integer(then_branch, environment)?),
                    else_branch: Box::new(self.lower_surface_integer(else_branch, environment)?),
                })
            }
            // As the Syntax lowering reaches an Integer context: one unit
            // of integer work, then its operand.
            SurfaceTerm::IntegerContext { operand } => {
                check_integer_lowering_work(1)?;
                self.lower_surface_integer(operand, environment)
            }
            // As the Syntax lowering reaches an inlined application: one
            // unit of integer work, then the specialized body.
            SurfaceTerm::Specialized { body } => {
                check_integer_lowering_work(1)?;
                self.lower_surface_integer(body, environment)
            }
            SurfaceTerm::Truncating {
                remainder,
                left,
                right,
            } => {
                check_integer_lowering_work(1)?;
                let left = self.lower_surface_integer(left, environment)?;
                let right = self.lower_surface_integer(right, environment)?;
                super::integer_truncation(*remainder, left, right)
            }
            SurfaceTerm::ToInteger { operand, native } => {
                check_integer_lowering_work(1)?;
                if *native {
                    let argument = self.lower_surface_native(operand, environment)?;
                    super::machine_value_to_integer(argument)
                } else {
                    self.lower_surface_integer(operand, environment)
                }
            }
            // As the Syntax lowering converts a natural number: its
            // algebraic value, when that is the conversion `Nat`.
            SurfaceTerm::NatToInteger { operand } => {
                check_integer_lowering_work(1)?;
                let nat = self.lower_surface_algebraic(operand, environment)?;
                if !crate::kernel::is_conversion_nat_type(&nat.algebraic_type) {
                    return Err(
                        "`to_integer` of an algebraic value needs a natural number".to_string()
                    );
                }
                Ok(SpecIntegerExpression::PureFunctionApplication {
                    name: "to_integer".to_string(),
                    arguments: vec![crate::kernel::SpecPureFunctionArgument::Algebraic(nat)],
                })
            }
            SurfaceTerm::Old { operand } => {
                check_integer_lowering_work(1)?;
                let entry = self.entry_scope(environment)?;
                self.lower_surface_integer(operand, &entry)
            }
            SurfaceTerm::At { selector, operand } => {
                check_integer_lowering_work(1)?;
                let scope = self.integer_point_scope(selector, environment)?;
                self.lower_surface_integer(operand, &scope)
            }
            // As the Syntax lowering reaches a literal: one unit of integer
            // work, then the shared literal lowering.
            SurfaceTerm::IntegerLiteral {
                text,
                ty: LeafType::Integer,
            } => {
                check_integer_lowering_work(1)?;
                lower_contract_integer_to_spec(
                    &SyntaxTerm::IntegerLiteral(text.clone()),
                    &environment.integer_values,
                )
            }
            // As the Syntax lowering reads a written binder: one unit of
            // integer work, then the Integer binding or the same refusal.
            // As the Syntax lowering folds over a range, at the index
            // elaboration chose.
            SurfaceTerm::RangeFold {
                index,
                start,
                end,
                initial,
                accumulator,
                item,
                body,
            } => self.lower_surface_range_fold(
                *index,
                start,
                end,
                initial,
                accumulator,
                item,
                body,
                environment,
            ),
            // As the Syntax lowering reads an Integer resource field: one
            // unit of integer work, then the field.
            SurfaceTerm::ResourceField { access }
                if access.click_type == Some(ClickType::Integer) =>
            {
                check_integer_lowering_work(1)?;
                self.integer_resource_field_to_spec(access, environment)
            }
            // As the Syntax lowering reads a generated Integer binder.
            SurfaceTerm::GeneratedInteger { binder } => environment
                .integer_values
                .get(binder)
                .cloned()
                .ok_or_else(|| format!("unbound specification binder `{binder}`")),
            SurfaceTerm::Name {
                name,
                ty: LeafType::Integer,
            } => {
                check_integer_lowering_work(1)?;
                let value = environment
                    .integer_values
                    .get(name)
                    .ok_or_else(|| format!("`{name}` is not an Integer binding"))?;
                if let SpecIntegerExpression::Term(term) = value {
                    check_integer_lowering_work(integer_root_work(term))?;
                }
                Ok(value.clone())
            }
            SurfaceTerm::Name {
                ty: LeafType::Program(_),
                ..
            }
            | SurfaceTerm::IntegerLiteral {
                ty: LeafType::Program(_),
                ..
            }
            | SurfaceTerm::BitwiseNot { .. }
            | SurfaceTerm::PointerStep { .. }
            | SurfaceTerm::Element { .. }
            | SurfaceTerm::Field { .. }
            | SurfaceTerm::ResourceField { .. }
            | SurfaceTerm::AddressOf { .. }
            | SurfaceTerm::ResourceCount { .. }
            | SurfaceTerm::ProgramBinding { .. }
            | SurfaceTerm::RegionResult { .. }
            | SurfaceTerm::RegionAllocation { .. }
            | SurfaceTerm::Program { .. }
            | SurfaceTerm::AlgebraicConstructor { .. }
            | SurfaceTerm::AlgebraicApply { .. }
            | SurfaceTerm::AlgebraicMatch { .. }
            | SurfaceTerm::AlgebraicName { .. }
            | SurfaceTerm::AlgebraicVariable { .. }
            | SurfaceTerm::GeneratedAlgebraic { .. }
            | SurfaceTerm::AlgebraicIf { .. }
            | SurfaceTerm::AlgebraicLet { .. }
            | SurfaceTerm::ToNat { .. }
            | SurfaceTerm::AlgebraicResourceField { .. }
            | SurfaceTerm::EnumValue { .. }
            | SurfaceTerm::Cast { .. }
            | SurfaceTerm::Dereference { .. }
            | SurfaceTerm::Read { .. }
            | SurfaceTerm::SequenceLiteral { .. }
            | SurfaceTerm::SliceLength { .. }
            | SurfaceTerm::SliceData { .. }
            | SurfaceTerm::SliceCast { .. }
            | SurfaceTerm::SliceFromRawParts { .. }
            | SurfaceTerm::Requires { .. }
            | SurfaceTerm::NativeMatch { .. }
            | SurfaceTerm::NativeRangeFold { .. }
            | SurfaceTerm::Exact { .. }
            | SurfaceTerm::PointerOffsetBytes { .. }
            | SurfaceTerm::Subobject { .. }
            | SurfaceTerm::FieldElement { .. }
            | SurfaceTerm::MultiIndex { .. }
            | SurfaceTerm::StateField { .. }
            | SurfaceTerm::AddChain { .. }
            | SurfaceTerm::SequenceConcat { .. }
            | SurfaceTerm::NativeIf { .. }
            | SurfaceTerm::NativeLet { .. }
            | SurfaceTerm::ToMachine { .. }
            | SurfaceTerm::NativeApply { .. }
            | SurfaceTerm::Negate {
                kind: ArithmeticKind::Native,
                ..
            }
            | SurfaceTerm::Binary {
                kind: ArithmeticKind::Native,
                ..
            } => unreachable!("an Integer operand is never native arithmetic: {term:?}"),
            SurfaceTerm::Negate {
                kind: ArithmeticKind::Integer,
                operand,
            } => {
                check_integer_lowering_work(1)?;
                // As the Syntax lowering reads `-n` of a literal `n`: the
                // literal `-n`, with its own unit of integer work.
                if let SurfaceTerm::IntegerLiteral {
                    text,
                    ty: LeafType::Integer,
                } = operand.as_ref()
                {
                    check_integer_lowering_work(1)?;
                    return lower_contract_integer_to_spec(
                        &SyntaxTerm::IntegerLiteral(format!("-{text}")),
                        &environment.integer_values,
                    );
                }
                match self.lower_surface_integer(operand, environment)? {
                    SpecIntegerExpression::Term(term) => {
                        check_integer_lowering_work(integer_root_work(&term))?;
                        construct_integer_operation(
                            crate::kernel::KernelIntegerOperator::Negate,
                            vec![term],
                        )
                    }
                    inner => Ok(SpecIntegerExpression::Negate(Box::new(inner))),
                }
            }
            SurfaceTerm::Binary {
                op,
                kind: ArithmeticKind::Integer,
                left,
                right,
            } => {
                check_integer_lowering_work(1)?;
                let left = self.lower_surface_integer(left, environment)?;
                let right = self.lower_surface_integer(right, environment)?;
                let operation = match op {
                    ArithmeticOperator::Add => IntegerOperation::Add,
                    ArithmeticOperator::Subtract => IntegerOperation::Subtract,
                    ArithmeticOperator::Multiply => IntegerOperation::Multiply,
                    other => unreachable!("elaboration types only + - * as Integer: {other:?}"),
                };
                match (&left, &right) {
                    (SpecIntegerExpression::Term(_), SpecIntegerExpression::Term(_)) => {
                        lower_integer_operation(left, right, operation)
                    }
                    _ => Ok(match operation {
                        IntegerOperation::Add => {
                            SpecIntegerExpression::Add(Box::new(left), Box::new(right))
                        }
                        IntegerOperation::Subtract => {
                            SpecIntegerExpression::Subtract(Box::new(left), Box::new(right))
                        }
                        IntegerOperation::Multiply => {
                            SpecIntegerExpression::Multiply(Box::new(left), Box::new(right))
                        }
                    }),
                }
            }
        }
    }

    /// Lower an algebraic Surface term: a typed constructor as the Syntax
    /// lowering builds one, its fields at their kinds, and an `Untyped` term
    /// by the Syntax lowering.
    pub(super) fn lower_surface_algebraic(
        &mut self,
        term: &SurfaceTerm,
        environment: &SpecElaborationContext,
    ) -> Result<SpecAlgebraicExpression, String> {
        // Elaboration refused the term: report its reason.
        if let SurfaceTerm::Refused { message } = term {
            return Err(message.clone());
        }
        // As the Syntax lowering reads an enum program value.
        if let SurfaceTerm::EnumValue { enum_type, value } = term {
            return Ok(SpecAlgebraicExpression {
                algebraic_type: enum_type.algebraic_type(),
                node: SpecAlgebraicExpressionNode::ProgramValue(Box::new(
                    self.lower_surface_native(value, environment)?,
                )),
            });
        }
        // As the Syntax lowering reaches an algebraic conditional: its
        // condition, then its branches, which must have one type.
        if let SurfaceTerm::AlgebraicIf {
            condition,
            then_branch,
            else_branch,
        } = term
        {
            let condition = self.lower_surface_proposition(condition, environment)?;
            let then_branch = self.lower_surface_algebraic(then_branch, environment)?;
            let else_branch = self.lower_surface_algebraic(else_branch, environment)?;
            if then_branch.algebraic_type != else_branch.algebraic_type {
                return Err("an algebraic `if` has branches of two types".to_string());
            }
            return Ok(SpecAlgebraicExpression {
                algebraic_type: then_branch.algebraic_type.clone(),
                node: SpecAlgebraicExpressionNode::If {
                    condition: Box::new(condition),
                    then_branch: Box::new(then_branch),
                    else_branch: Box::new(else_branch),
                },
            });
        }
        // As the Syntax lowering reads an algebraic value at the function's
        // entry, or at a recorded state.
        if let SurfaceTerm::Old { operand } = term {
            let entry = self.entry_scope(environment)?;
            return self.lower_surface_algebraic(operand, &entry);
        }
        if let SurfaceTerm::At { selector, operand } = term {
            let retained_state = self.point_environment(selector, environment)?.ok_or_else(
                || {
                    "algebraic values at unresolved program points are not supported in this slice"
                        .to_string()
                },
            )?;
            return self.lower_surface_algebraic(operand, &retained_state);
        }
        // As the Syntax lowering reads an algebraic resource field.
        if let SurfaceTerm::AlgebraicResourceField { access } = term {
            return self.lower_algebraic_resource_field(access, environment);
        }
        // As the Syntax lowering reaches an inlined application: its
        // specialized body.
        if let SurfaceTerm::Specialized { body } = term {
            return self.lower_surface_algebraic(body, environment);
        }
        // As the Syntax lowering converts an Integer to a natural number.
        if let SurfaceTerm::ToNat { operand } = term {
            let value = self.lower_surface_integer(operand, environment)?;
            let algebraic_type =
                self.cached_algebraic_kernel_type(&AlgebraicTypeApplication::concrete("Nat"))?;
            return Ok(SpecAlgebraicExpression {
                algebraic_type,
                node: SpecAlgebraicExpressionNode::PureFunctionApplication {
                    name: "to_nat".to_string(),
                    arguments: vec![crate::kernel::SpecPureFunctionArgument::Integer(value)],
                },
            });
        }
        // As the Syntax lowering reaches an algebraic `let`: the value
        // bound for the body.
        if let SurfaceTerm::AlgebraicLet { name, value, body } = term {
            let body_environment = self.let_body_environment(name, value, environment)?;
            return self.lower_surface_algebraic(body, &body_environment);
        }
        // As the Syntax lowering reads a name among the algebraic bindings.
        // As the Syntax lowering reads a generated algebraic binder.
        if let SurfaceTerm::GeneratedAlgebraic { binder, .. } = term {
            return environment
                .algebraic_values
                .get(binder)
                .cloned()
                .ok_or_else(|| format!("unbound specification binder `{binder}`"));
        }
        // As the Syntax lowering reads a resolved algebraic variable.
        if let SurfaceTerm::AlgebraicVariable {
            name,
            algebraic_type,
            binder_index,
        } = term
        {
            if let Some(value) = environment.algebraic_values.get(name) {
                return Ok(value.clone());
            }
            return self.symbolic_algebraic_variable(name, algebraic_type, *binder_index);
        }
        if let SurfaceTerm::AlgebraicName { name, .. } = term {
            return environment
                .algebraic_values
                .get(name)
                .cloned()
                .ok_or_else(|| format!("`{name}` is not an algebraic binding in this scope"));
        }
        // As the Syntax lowering applies a function returning an algebraic
        // value.
        if let SurfaceTerm::AlgebraicApply {
            definition,
            arguments,
        } = term
        {
            let ClickType::Algebraic(result_type) = definition.return_type() else {
                unreachable!("elaborated as returning an algebraic value");
            };
            let algebraic_type = self.cached_algebraic_kernel_type(result_type)?;
            let arguments =
                self.lower_click_function_surface_arguments(definition, arguments, environment)?;
            return Ok(SpecAlgebraicExpression {
                algebraic_type,
                node: SpecAlgebraicExpressionNode::PureFunctionApplication {
                    name: definition.name().to_string(),
                    arguments,
                },
            });
        }
        // As the Syntax lowering reaches an algebraic `match`: the
        // scrutinee, then each arm's body with its bindings bound to the
        // variant's fields, the result at the first arm's type. A match of a
        // rigid result over a constructor is the arm it selects.
        if let SurfaceTerm::AlgebraicMatch { scrutinee, arms } = term {
            let scrutinee = self.lower_surface_algebraic(scrutinee, environment)?;
            let mut lowered_arms = Vec::new();
            let mut result_type = None;
            for arm in arms {
                let fields = scrutinee
                    .algebraic_type
                    .variants
                    .iter()
                    .find(|variant| variant.name == arm.variant)
                    .map(|variant| variant.fields.clone())
                    .ok_or_else(|| format!("unknown match variant `{}`", arm.variant))?;
                let body_environment =
                    self.symbolic_match_scope(environment, &arm.bindings, &fields)?;
                let body = self.lower_surface_algebraic(&arm.body, &body_environment)?;
                result_type.get_or_insert_with(|| body.algebraic_type.clone());
                lowered_arms.push(crate::kernel::SpecAlgebraicResultMatchArm {
                    variant: arm.variant.clone(),
                    bindings: arm
                        .bindings
                        .iter()
                        .map(SurfaceBinder::kernel_name)
                        .collect(),
                    binding_types: fields.clone(),
                    binding_variables: super::match_binding_variables(
                        &body_environment,
                        &arm.bindings,
                        &fields,
                    ),
                    body: Box::new(body),
                });
            }
            if result_type.as_ref().is_some_and(|ty| ty.rigid)
                && let SpecAlgebraicExpressionNode::Constructor { variant, fields } =
                    &scrutinee.node
                && let Some(selected) = arms.iter().find(|arm| arm.variant == *variant)
            {
                let environment =
                    super::constructor_match_scope(environment, &selected.bindings, fields);
                return self.lower_surface_algebraic(&selected.body, &environment);
            }
            return Ok(SpecAlgebraicExpression {
                algebraic_type: result_type
                    .ok_or_else(|| "an algebraic match must have an arm".to_string())?,
                node: SpecAlgebraicExpressionNode::Match {
                    scrutinee: Box::new(scrutinee),
                    arms: lowered_arms,
                },
            });
        }
        let SurfaceTerm::AlgebraicConstructor {
            algebraic_type,
            variant,
            fields,
        } = term
        else {
            return self.lower_contract_algebraic_to_spec(term.untyped_syntax(), environment);
        };
        let algebraic_type = self.cached_algebraic_kernel_type(algebraic_type)?;
        let fields = fields
            .iter()
            .map(|field| match field {
                crate::surface::SurfaceField::Integer(value) => self
                    .lower_surface_integer(value, environment)
                    .map(SpecAlgebraicValue::Integer),
                crate::surface::SurfaceField::Algebraic(value) => self
                    .lower_surface_algebraic(value, environment)
                    .map(SpecAlgebraicValue::Algebraic),
                // As the Syntax lowering reads a C-valued field at its
                // type.
                crate::surface::SurfaceField::Program(field) => match field {
                    crate::surface::SurfaceProgramField::Value(value) => Ok(
                        SpecAlgebraicValue::Program(SpecExpression::value(value.clone())),
                    ),
                    crate::surface::SurfaceProgramField::Native { term, conversion } => {
                        let value = self.lower_surface_native(term, environment)?;
                        Ok(SpecAlgebraicValue::Program(match conversion {
                            crate::surface::FieldConversion::None => value,
                            crate::surface::FieldConversion::Coerce(ty) => {
                                SpecExpression::PointerCoercion(Box::new(value), *ty)
                            }
                            crate::surface::FieldConversion::Widen(ty) => {
                                SpecExpression::Cast(Box::new(value), *ty)
                            }
                        }))
                    }
                },
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(SpecAlgebraicExpression {
            algebraic_type,
            node: SpecAlgebraicExpressionNode::Constructor {
                variant: variant.clone(),
                fields,
            },
        })
    }

    /// Lower an elaborated array reference: a name read where it is bound,
    /// or through the array reference it is bound to; `old` and `at` in
    /// that state's context; a step by whole elements; and any other pointer
    /// in the current state; each at the element type elaboration chose.
    pub(super) fn lower_surface_array_ref(
        &mut self,
        array: &crate::surface::SurfaceArrayRef,
        environment: &SpecElaborationContext,
    ) -> Result<crate::surface::SpecArrayRef, String> {
        use crate::surface::SpecArrayRef;
        use crate::surface::SurfaceArrayRefForm as Form;
        let element_type = array.element_type;
        match &array.form {
            Form::Name(name) => {
                if let Some(array_ref) = environment.array_refs.get(name) {
                    return Ok(array_ref.clone());
                }
                let (point, pointer) = self.array_name_location(name, environment)?;
                Ok(SpecArrayRef {
                    point,
                    pointer,
                    element_type,
                })
            }
            Form::Old(array) => {
                let entry = self.entry_scope(environment)?;
                self.lower_surface_array_ref(array, &entry)
            }
            Form::At { selector, array } => {
                if let Some(retained_state) = self.point_environment(selector, environment)? {
                    return self.lower_surface_array_ref(array, &retained_state);
                }
                match self.resolve_visit_selector(selector, environment)? {
                    ResolvedProgramPoint::Current => {
                        self.lower_surface_array_ref(array, environment)
                    }
                    ResolvedProgramPoint::FunctionEntry => {
                        let entry = self.entry_scope(environment)?;
                        self.lower_surface_array_ref(array, &entry)
                    }
                    ResolvedProgramPoint::LoopEntry(loop_index) => {
                        if environment.current_loop_entry != Some(loop_index) {
                            return Err(format!(
                                "`at(loop({loop_index}).entry, ...)` is currently supported only inside that loop's invariant"
                            ));
                        }
                        let SpecArrayRef {
                            point,
                            pointer,
                            element_type,
                        } = self.lower_surface_array_ref(array, environment)?;
                        Ok(SpecArrayRef {
                            point: match point {
                                SpecPoint::Current => SpecPoint::LoopEntry,
                                point => point,
                            },
                            pointer: SpecExpression::LoopEntryState(Box::new(pointer)),
                            element_type,
                        })
                    }
                }
            }
            Form::Step {
                array,
                offset,
                backward,
            } => {
                let array = self.lower_surface_array_ref(array, environment)?;
                let offset = self.lower_surface_native(offset, environment)?;
                let elements = if *backward {
                    SpecExpression::Subtract(
                        Box::new(SpecExpression::int32_literal(0)),
                        Box::new(offset),
                    )
                } else {
                    offset
                };
                Ok(SpecArrayRef {
                    point: array.point,
                    pointer: SpecExpression::PointerOffset {
                        pointer: Box::new(array.pointer),
                        elements: Box::new(elements),
                        byte_width: array.element_type.byte_width(),
                    },
                    element_type: array.element_type,
                })
            }
            Form::Pointer(pointer) => Ok(SpecArrayRef {
                point: environment.current_point.clone(),
                pointer: self.lower_surface_native(pointer, environment)?,
                element_type,
            }),
        }
    }

    /// Lower an elaborated resource subject, as the Syntax lowering lowers
    /// the subject it was elaborated from.
    fn lower_surface_resource(
        &mut self,
        resource: &crate::surface::SurfaceResource,
        environment: &SpecElaborationContext,
    ) -> Result<SpecResource, String> {
        use crate::surface::SurfaceResource as R;
        match resource {
            R::At { selector, resource } => {
                if let R::Instance { name, identity, .. } = resource.as_ref()
                    && let Some(instance) =
                        self.recorded_resource_instance(selector, *identity, name)?
                {
                    return Ok(instance);
                }
                if let Some(snapshot) = self.point_environment(selector, environment)? {
                    return self.lower_surface_resource(resource, &snapshot);
                }
                match self.resolve_visit_selector(selector, environment)? {
                    ResolvedProgramPoint::Current => {
                        self.lower_surface_resource(resource, environment)
                    }
                    ResolvedProgramPoint::FunctionEntry => {
                        let old = self.entry_scope(environment)?;
                        self.lower_surface_resource(resource, &old)
                    }
                    _ => Err("`at(...)` resources require a recorded state".into()),
                }
            }
            R::Emp => Ok(SpecResource::Value(Resource::Emp)),
            R::Star(left, right) => Ok(SpecResource::Star(
                Box::new(self.lower_surface_resource(left, environment)?),
                Box::new(self.lower_surface_resource(right, environment)?),
            )),
            R::Instance { name, identity, at } => {
                self.lower_resource_instance(name, *identity, at.as_ref(), environment)
            }
            R::Footprint(region) => self.lower_resource_footprint(region),
            R::Parameter { index, .. } => Ok(SpecResource::Value(
                crate::kernel::Resource::Parameter(crate::kernel::Variable(*index as u64)),
            )),
            R::Captured { value } => Ok(SpecResource::Value(value.clone())),
            // As the Syntax lowering reads a contract segment, in the state
            // it names, at the width elaboration gave it.
            R::Memory {
                segment,
                element_width,
            } => {
                let environment = self.spec_segment_environment(segment, environment)?;
                #[cfg(debug_assertions)]
                if let Ok(width) = self.contract_segment_element_width(segment, &environment) {
                    debug_assert_eq!(
                        width, *element_width,
                        "segment `{segment:?}` elaborates to a width lowering does not read"
                    );
                }
                Ok(SpecResource::Memory {
                    base: self.lower_contract_segment_base_to_spec(&segment.base, &environment)?,
                    start: self.lower_program_expression_to_spec(&segment.start, &environment)?,
                    end: self.lower_program_expression_to_spec(&segment.end, &environment)?,
                    element_width: *element_width,
                })
            }
            R::SavedMemory {
                base,
                start,
                end,
                element_width,
            } => {
                let base = self.lower_surface_native(base, environment)?;
                let start = self.lower_surface_native(start, environment)?;
                let end = match end {
                    Some(end) => Some(self.lower_surface_native(end, environment)?),
                    None => None,
                };
                Ok(super::saved_memory_resource(
                    base,
                    start,
                    end,
                    *element_width,
                ))
            }
            R::Declared {
                kind,
                name,
                arguments,
            } => {
                let arguments = arguments
                    .iter()
                    .map(|argument| self.lower_surface_native(argument, environment))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(super::declared_resource(*kind, name, arguments))
            }
        }
    }

    /// The context of a `let`'s body: `name` holds the lowered value,
    /// shadowing it in every carrier, as the Syntax lowering binds it.
    fn let_body_environment(
        &mut self,
        name: &SurfaceBinder,
        value: &crate::surface::SurfaceLetValue,
        environment: &SpecElaborationContext,
    ) -> Result<SpecElaborationContext, String> {
        let mut body_environment = environment.clone();
        body_environment.values.remove(name);
        body_environment.integer_values.remove(name);
        body_environment.algebraic_values.remove(name);
        body_environment.array_refs.remove(name);
        match value {
            crate::surface::SurfaceLetValue::Integer(value) => {
                let value = self.lower_surface_integer(value, environment)?;
                body_environment.integer_values.insert(name.clone(), value);
            }
            crate::surface::SurfaceLetValue::Algebraic(value) => {
                let value = self.lower_surface_algebraic(value, environment)?;
                body_environment
                    .algebraic_values
                    .insert(name.clone(), value);
            }
            crate::surface::SurfaceLetValue::Native { term, click_type } => {
                let value = super::typed_let_program_value(
                    self.lower_surface_native(term, environment)?,
                    click_type.as_ref(),
                );
                body_environment.values.insert(name.clone(), value);
            }
        }
        Ok(body_environment)
    }

    /// Lower an elaborated comparison. Each operand is lowered as its
    /// comparison's kind says; nothing here looks at the operands to decide.
    fn lower_surface_comparison(
        &mut self,
        kind: ComparisonKind,
        left: &SurfaceTerm,
        operator: ComparisonOperator,
        right: &SurfaceTerm,
        environment: &SpecElaborationContext,
    ) -> Result<SpecProposition, String> {
        if kind == ComparisonKind::Native {
            return Ok(SpecProposition::Comparison {
                left: self.lower_surface_native(left, environment)?,
                operator: c_comparison_operator(operator),
                right: self.lower_surface_native(right, environment)?,
            });
        }
        if kind == ComparisonKind::Integer {
            return Ok(SpecProposition::IntegerComparison {
                left: self.lower_surface_integer(left, environment)?,
                operator: integer_comparison_operator(operator)?,
                right: self.lower_surface_integer(right, environment)?,
            });
        }
        let equal = operator == ComparisonOperator::Equal;
        if kind == ComparisonKind::Algebraic {
            return Ok(SpecProposition::AlgebraicComparison {
                left: self.lower_surface_algebraic(left, environment)?,
                equal,
                right: self.lower_surface_algebraic(right, environment)?,
            });
        }
        match kind {
            ComparisonKind::Integer => unreachable!("lowered above"),
            ComparisonKind::Algebraic => unreachable!("lowered above"),
            ComparisonKind::Sequence if operator == ComparisonOperator::In => {
                Ok(SpecProposition::SequenceMembership {
                    element: self.lower_surface_native(left, environment)?,
                    sequence: self.lower_surface_sequence(right, environment)?,
                })
            }
            ComparisonKind::Sequence => Ok(SpecProposition::SequenceComparison {
                left: self.lower_surface_sequence(left, environment)?,
                equal,
                right: self.lower_surface_sequence(right, environment)?,
            }),
            ComparisonKind::Native => unreachable!("lowered above"),
        }
    }

    /// Lower an elaborated sequence, as `lower_contract_sequence_to_spec`
    /// lowers the syntax it was elaborated from.
    fn lower_surface_sequence(
        &mut self,
        term: &SurfaceTerm,
        environment: &SpecElaborationContext,
    ) -> Result<crate::kernel::SpecSequenceExpression, String> {
        use crate::kernel::SpecSequenceExpression;
        match term {
            SurfaceTerm::SequenceLiteral { elements } => Ok(SpecSequenceExpression::Literal(
                elements
                    .iter()
                    .map(|element| self.lower_surface_native(element, environment))
                    .collect::<Result<Vec<_>, _>>()?,
            )),
            SurfaceTerm::SequenceConcat { left, right } => Ok(SpecSequenceExpression::Concat(
                Box::new(self.lower_surface_sequence(left, environment)?),
                Box::new(self.lower_surface_sequence(right, environment)?),
            )),
            SurfaceTerm::Old { operand } => {
                let entry = self.entry_scope(environment)?;
                self.lower_surface_sequence(operand, &entry)
            }
            SurfaceTerm::At { selector, operand } => {
                if let Some(retained_state) = self.point_environment(selector, environment)? {
                    return self.lower_surface_sequence(operand, &retained_state);
                }
                match self.resolve_visit_selector(selector, environment)? {
                    ResolvedProgramPoint::Current => {
                        self.lower_surface_sequence(operand, environment)
                    }
                    ResolvedProgramPoint::FunctionEntry => {
                        let entry = self.entry_scope(environment)?;
                        self.lower_surface_sequence(operand, &entry)
                    }
                    ResolvedProgramPoint::LoopEntry(_) => Err(
                        "sequence states at loop entry are not in the first sequence slice"
                            .to_string(),
                    ),
                }
            }
            SurfaceTerm::Untyped(syntax) => {
                self.lower_contract_sequence_to_spec(syntax, environment)
            }
            // Elaboration refused the term: report its reason.
            SurfaceTerm::Refused { message } => Err(message.clone()),
            _ => unreachable!("a sequence operand elaborates to a sequence form: {term:?}"),
        }
    }
}

/// The Integer Surface form of an operand of an Integer comparison: its `+`,
/// `-`, `*` and negation are Integer arithmetic, and every other construct
/// stays `Untyped`. A negated literal stays `Untyped`: lowering reads it as
/// the literal `-n`, not as a negation.
impl Elaborator<'_> {
    pub(super) fn integer_surface_term(
        &self,
        term: SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> SurfaceTerm {
        // A generated binder bound as an Integer, by the clause or an
        // enclosing scope such as a witness's `let` alias.
        if let Some(binder) = term.generated_binder()
            && typing.is_integer_binding(&crate::surface::binders::SurfaceBinder::Generated(binder))
        {
            return SurfaceTerm::GeneratedInteger { binder };
        }
        let binary = |op, left: Box<SyntaxTerm>, right: Box<SyntaxTerm>| SurfaceTerm::Binary {
            op,
            kind: ArithmeticKind::Integer,
            left: Box::new(self.integer_surface_term(*left, typing)),
            right: Box::new(self.integer_surface_term(*right, typing)),
        };
        // A lambda application, or a `let` of a lambda or a `Prop` value,
        // is reduced first, as lowering reduces it, and its reduction
        // elaborated here. One whose reduction fails stays `Untyped`, so
        // lowering refuses it as before.
        match lambdas::reduce_head(&term) {
            Ok(Some(reduced)) => return self.integer_surface_term(reduced, typing),
            Ok(None) => {}
            Err(_) => return SurfaceTerm::Untyped(term),
        }
        // An application lowering inlines, because it passes a callback or
        // returns a proposition, is its specialized body, elaborated here
        // as an Integer operand as lowering lowers it.
        if let SyntaxTerm::Call { name, arguments } = &term
            && let Some(body) = self.specialized_application(name, arguments, typing)
        {
            return SurfaceTerm::Specialized {
                body: Box::new(self.integer_surface_term(body, typing)),
            };
        }
        // An application of a Click function that returns an Integer, as
        // lowering reads it: at the definition instantiated for its
        // arguments, an Integer parameter's argument an Integer and any
        // other's read at its parameter's type.
        if let SyntaxTerm::Call { name, arguments } = &term
            && let Some(definition) = self.plain_integer_application(name, arguments, typing)
        {
            let SyntaxTerm::Call { arguments, .. } = term else {
                unreachable!("matched above");
            };
            let arguments = self.surface_arguments(&definition, arguments, typing);
            return SurfaceTerm::Apply {
                definition: Box::new(definition),
                arguments,
            };
        }
        match term {
            SyntaxTerm::Add(left, right) => binary(ArithmeticOperator::Add, left, right),
            SyntaxTerm::Subtract(left, right) => binary(ArithmeticOperator::Subtract, left, right),
            SyntaxTerm::Multiply(left, right) => binary(ArithmeticOperator::Multiply, left, right),
            SyntaxTerm::Negate(operand) => SurfaceTerm::Negate {
                kind: ArithmeticKind::Integer,
                operand: Box::new(self.integer_surface_term(*operand, typing)),
            },
            SyntaxTerm::IntegerLiteral(text) => SurfaceTerm::IntegerLiteral {
                text,
                ty: LeafType::Integer,
            },
            // A Click binder of an Integer comparison is an Integer binder:
            // lowering reads it among the Integer bindings or refuses it.
            // (A generated binder is never a `Binding`.)
            SyntaxTerm::Binding(name) => SurfaceTerm::Name {
                name,
                ty: LeafType::Integer,
            },
            // A C-variable spelling of an Integer binder names the same binder.
            // A C variable that is no Integer binder stays `Untyped`.
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) if typing.is_integer_binding(&name) => SurfaceTerm::Name {
                name,
                ty: LeafType::Integer,
            },
            // An Integer resource field carries the type the parser resolved
            // for it.
            SyntaxTerm::ResourceField(access) if access.click_type == Some(ClickType::Integer) => {
                SurfaceTerm::ResourceField { access }
            }
            // An Integer context's operand is an Integer.
            SyntaxTerm::IntegerContext(operand) => SurfaceTerm::IntegerContext {
                operand: Box::new(self.integer_surface_term(*operand, typing)),
            },
            // An Integer `let` binds an Integer for its Integer body.
            SyntaxTerm::Let {
                name,
                click_type: Some(ClickType::Integer),
                value,
                body,
            } => SurfaceTerm::IntegerLet {
                value: Box::new(crate::surface::SurfaceLetValue::Integer(
                    self.integer_surface_term(*value, typing),
                )),
                body: Box::new(self.integer_surface_term(
                    *body,
                    &typing.with_declared(name.clone(), ClickType::Integer),
                )),
                name,
            },
            // A `let` of a C value around Integer arithmetic binds the native
            // value for its Integer body, at a type known here.
            SyntaxTerm::Let {
                name,
                click_type: click_type @ (None | Some(ClickType::Program(_))),
                value,
                body,
            } if !self.contract_expression_is_integer(&value, typing) => {
                let declared = click_type.clone().or_else(|| {
                    self.contract_expression_click_type_in_scope(&value, typing, &mut Vec::new())
                });
                match (declared, self.native_operand(&value, typing)) {
                    (Some(declared), Some(term)) => SurfaceTerm::IntegerLet {
                        value: Box::new(crate::surface::SurfaceLetValue::Native {
                            term,
                            click_type,
                        }),
                        body: Box::new(self.integer_surface_term(
                            *body,
                            &typing.with_declared(name.clone(), declared),
                        )),
                        name,
                    },
                    _ => SurfaceTerm::Untyped(SyntaxTerm::Let {
                        name,
                        click_type,
                        value,
                        body,
                    }),
                }
            }
            // An Integer `match` over a scrutinee of a known algebraic type,
            // with one arm per variant: each body an Integer elaborated with
            // its bindings at its variant's field types.
            SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
                match self.match_arm_field_types(&scrutinee, &arms, typing) {
                    Some(field_types) => SurfaceTerm::IntegerMatch {
                        arms: self.surface_match_arms(
                            arms,
                            field_types,
                            typing,
                            Self::integer_surface_term,
                        ),
                        scrutinee: Box::new(self.algebraic_surface_term(*scrutinee, typing)),
                    },
                    None => SurfaceTerm::Untyped(SyntaxTerm::AlgebraicMatch { scrutinee, arms }),
                }
            }
            // An Integer conditional: its condition a clause, its branches
            // Integers.
            SyntaxTerm::If {
                condition,
                then_branch,
                else_branch,
            } => SurfaceTerm::IntegerIf {
                condition: Box::new(self.elaborate_clause(&condition, typing).into_owned()),
                then_branch: Box::new(self.integer_surface_term(*then_branch, typing)),
                else_branch: Box::new(self.integer_surface_term(*else_branch, typing)),
            },
            // A truncating division's operands are Integers.
            SyntaxTerm::Call { name, arguments }
                if is_integer_truncation(&name) && arguments.len() == 2 =>
            {
                let [left, right] = <[SyntaxTerm; 2]>::try_from(arguments).expect("two arguments");
                SurfaceTerm::Truncating {
                    remainder: name == "truncating_remainder",
                    left: Box::new(self.integer_surface_term(left, typing)),
                    right: Box::new(self.integer_surface_term(right, typing)),
                }
            }
            // `to_integer` of an Integer is that Integer, of a natural number
            // its Integer, and of a native operand the machine integer it
            // reads, in the order lowering tries them.
            SyntaxTerm::Call { name, arguments }
                if name == "to_integer"
                    && arguments.len() == 1
                    && (self.contract_expression_is_integer(&arguments[0], typing)
                        || self.is_nat_operand(&arguments[0], typing)
                        || self.native_operand(&arguments[0], typing).is_some()) =>
            {
                let [argument] = <[SyntaxTerm; 1]>::try_from(arguments).expect("one argument");
                if self.contract_expression_is_integer(&argument, typing) {
                    SurfaceTerm::ToInteger {
                        operand: Box::new(self.integer_surface_term(argument, typing)),
                        native: false,
                    }
                } else if self.is_nat_operand(&argument, typing) {
                    SurfaceTerm::NatToInteger {
                        operand: Box::new(self.algebraic_surface_term(argument, typing)),
                    }
                } else {
                    SurfaceTerm::ToInteger {
                        operand: Box::new(
                            self.native_operand(&argument, typing)
                                .expect("checked native above"),
                        ),
                        native: true,
                    }
                }
            }
            // A state reference's operand is typed where it is read, in that
            // point's scope, or in this one where the point has none here.
            SyntaxTerm::Old(operand) => {
                let entry = typing.at_entry(&self.point_inputs()).ok();
                let operand = match &entry {
                    Some(entry) => self.integer_surface_term(*operand, &typing.over(&**entry)),
                    None => self.integer_surface_term(*operand, typing),
                };
                SurfaceTerm::Old {
                    operand: Box::new(operand),
                }
            }
            SyntaxTerm::At {
                selector,
                expression,
            } => {
                let scope = typing
                    .at_point(&selector, &self.point_inputs())
                    .ok()
                    .flatten();
                let operand = match &scope {
                    Some(scope) => self.integer_surface_term(*expression, &typing.over(&**scope)),
                    None => self.integer_surface_term(*expression, typing),
                };
                SurfaceTerm::At {
                    selector,
                    operand: Box::new(operand),
                }
            }
            SyntaxTerm::RangeFold {
                start,
                end,
                initial,
                accumulator,
                item,
                body,
            } if self.range_fold_index_is_known(&start, &end, typing) => {
                self.range_fold(*start, *end, *initial, accumulator, item, *body, typing)
            }
            term => SurfaceTerm::Untyped(term),
        }
    }

    /// A range fold as lowering reads it: an Integer index when an endpoint
    /// is Integer-valued here; otherwise native endpoints, ranging over
    /// `uint64` when both are `uint64` or one is and the other a literal
    /// that fits, and over `int32` otherwise. The body sees the accumulator
    /// as an Integer and the item at the index's type.
    #[allow(clippy::too_many_arguments)]
    fn range_fold(
        &self,
        start: SyntaxTerm,
        end: SyntaxTerm,
        initial: SyntaxTerm,
        accumulator: crate::surface::binders::SurfaceBinder,
        item: crate::surface::binders::SurfaceBinder,
        body: SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> SurfaceTerm {
        use crate::surface::typed_surface::RangeFoldIndex;
        let integer_index = [&start, &end]
            .into_iter()
            .any(|endpoint| self.integer_index_endpoint(endpoint, typing));
        let initial = self.integer_surface_term(initial, typing);
        let (index, start, end, item_type) = if integer_index {
            (
                RangeFoldIndex::Integer,
                self.integer_surface_term(start, typing),
                self.integer_surface_term(end, typing),
                ClickType::Integer,
            )
        } else {
            let uint64 =
                |endpoint: &SyntaxTerm| self.range_bounds_are_uint64(endpoint, endpoint, typing);
            let fits = |endpoint: &SyntaxTerm| match endpoint {
                SyntaxTerm::IntegerLiteral(text) => text
                    .parse::<u64>()
                    .is_ok_and(|value| value <= i32::MAX as u64),
                SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) => value
                    .int32_word()
                    .and_then(|word| word.written_input_view().written_word32())
                    .is_some_and(|bits| bits <= i32::MAX as u32),
                _ => false,
            };
            let unsigned64 = (uint64(&start) || uint64(&end))
                && [&start, &end]
                    .into_iter()
                    .all(|endpoint| uint64(endpoint) || fits(endpoint));
            let (index, item_type) = if unsigned64 {
                (RangeFoldIndex::UInt64, ProgramType::UInt64)
            } else {
                (RangeFoldIndex::Int32, ProgramType::Int32)
            };
            (
                index,
                self.native_surface_term(start, typing),
                self.native_surface_term(end, typing),
                ClickType::Program(generics::interface_type_from_program_type(item_type)),
            )
        };
        let body_typing = typing
            .with_declared(accumulator.clone(), ClickType::Integer)
            .with_declared(item.clone(), item_type);
        SurfaceTerm::RangeFold {
            index,
            start: Box::new(start),
            end: Box::new(end),
            initial: Box::new(initial),
            body: Box::new(self.integer_surface_term(body, &body_typing)),
            accumulator,
            item,
        }
    }

    /// Whether declarations decide a range fold's index here: an Integer
    /// endpoint does, and otherwise each endpoint must be a literal, have
    /// a declared type, or be a C cast, which has the type it names. An endpoint typed only by the value lowering binds
    /// it to, such as a pure function's parameter, leaves the fold
    /// `Untyped`, so lowering decides its index as before.
    fn range_fold_index_is_known(
        &self,
        start: &SyntaxTerm,
        end: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> bool {
        [start, end]
            .into_iter()
            .any(|endpoint| self.integer_index_endpoint(endpoint, typing))
            || [start, end].into_iter().all(|endpoint| {
                matches!(
                    endpoint,
                    SyntaxTerm::IntegerLiteral(_)
                        | SyntaxTerm::ProgramExpression(ProgramExpression::Value(_))
                ) || self
                    .contract_expression_click_type(endpoint, typing)
                    .is_some()
                    || generics::explicit_cast_click_type(endpoint).is_some()
            })
    }

    /// Whether `operand` is a natural number: an algebraic value of the
    /// built-in `Nat`, which `to_integer` converts.
    fn is_nat_operand(&self, operand: &SyntaxTerm, typing: &TypingEnvironment<'_>) -> bool {
        matches!(
            self.contract_expression_click_type(operand, typing),
            Some(ClickType::Algebraic(application))
                if application == crate::surface::AlgebraicTypeApplication::concrete("Nat")
        )
    }

    /// Whether a range fold's endpoint makes its index an Integer, as
    /// lowering decides: an Integer binding, an Integer-valued call, or
    /// arithmetic over one.
    fn integer_index_endpoint(
        &self,
        endpoint: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> bool {
        if let Some(binder) = endpoint.generated_binder() {
            return typing
                .is_integer_binding(&crate::surface::binders::SurfaceBinder::Generated(binder));
        }
        match endpoint {
            SyntaxTerm::IntegerContext(_) => true,
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => typing.is_integer_binding(name.as_str()),
            SyntaxTerm::ResourceField(access) => access.click_type == Some(ClickType::Integer),
            SyntaxTerm::Call { name, .. } => {
                super::is_integer_truncation(name)
                    || self
                        .definitions
                        .functions
                        .get(name)
                        .is_some_and(|function| function.return_type() == &ClickType::Integer)
            }
            SyntaxTerm::Add(left, right)
            | SyntaxTerm::Subtract(left, right)
            | SyntaxTerm::Multiply(left, right) => {
                self.integer_index_endpoint(left, typing)
                    || self.integer_index_endpoint(right, typing)
            }
            _ => false,
        }
    }
}

impl Elaborator<'_> {
    /// The native Surface form of an operand of a native comparison, in the
    /// lowering context it is lowered in: its `-`, `*`, `/`, `%`, shifts and
    /// bitwise operators are native arithmetic, and every other construct
    /// stays `Untyped`. A `-` is a backward pointer step when its left
    /// operand is a pointer with an element width and its right is not, as
    /// lowering decides. An access through a pointer with no pointee type
    /// is refused with the reason lowering reports. A `+`
    /// is elaborated by `native_addition`.
    /// `base[i0][i1]..` of a scalar array field where an index or the base
    /// names the contract's `program::result`, which lowering reads apart
    /// from the front end's flattened access: each index and the base read
    /// on their own, at the field's element type. Any other access is
    /// `None`; one whose operands do not elaborate stays `Untyped`.
    fn multidimensional_result_index(
        &self,
        term: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<SurfaceTerm> {
        let SyntaxTerm::ArrayIndex {
            base,
            indexes,
            dimensions,
            lowered: ProgramExpression::Index(..),
        } = term
        else {
            return None;
        };
        if !contract_expression_has_explicit_program_result_reference(base)
            && !indexes
                .iter()
                .any(contract_expression_has_explicit_program_result_reference)
        {
            return None;
        }
        let SyntaxTerm::Field {
            field_type: Some(field_type),
            ..
        } = base.as_ref()
        else {
            return None;
        };
        let element = field_type.to_kernel_type().array_element_type()?;
        let surface_base = self.native_surface_term(base.as_ref().clone(), typing);
        let surface_indexes = indexes
            .iter()
            .map(|index| self.native_surface_term(index.clone(), typing))
            .collect::<Vec<_>>();
        if let Some(refused) = std::iter::once(&surface_base)
            .chain(&surface_indexes)
            .find(|operand| matches!(operand, SurfaceTerm::Refused { .. }))
        {
            return Some(refused.clone());
        }
        if std::iter::once(&surface_base)
            .chain(&surface_indexes)
            .any(|operand| matches!(operand, SurfaceTerm::Untyped(_)))
        {
            return Some(SurfaceTerm::Untyped(term.clone()));
        }
        Some(SurfaceTerm::MultiIndex {
            base: Box::new(surface_base),
            indexes: surface_indexes,
            dimensions: dimensions.clone(),
            element,
        })
    }

    pub(super) fn native_surface_term(
        &self,
        term: SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> SurfaceTerm {
        use ArithmeticOperator as Op;
        // A lambda application, or a `let` of a lambda or a `Prop` value,
        // is reduced first, as lowering reduces it.
        match lambdas::reduce_head(&term) {
            Ok(Some(reduced)) => return self.native_surface_term(reduced, typing),
            Ok(None) => {}
            Err(message) => return SurfaceTerm::Refused { message },
        }
        // An access through a pointer with no pointee type is refused, as
        // lowering refuses it before reading the term.
        if let Err(message) = self.refuse_untyped_pointer_access(&term, typing) {
            return SurfaceTerm::Refused { message };
        }
        if matches!(term, SyntaxTerm::Add(..)) {
            return self.native_addition(term, typing);
        }
        // A read through a region's record result or by-value parameter,
        // as lowering resolves it in the execution: the typed load, at the
        // producer's exit for an aggregate result. With no execution here
        // it stays `Untyped`.
        if let Some(read) = self.region_record_read(&term) {
            return read;
        }
        if let Some(read) = self.multidimensional_result_index(&term, typing) {
            return read;
        }
        // A conversion to a machine integer converts an Integer operand.
        if let SyntaxTerm::Call { name, arguments } = &term
            && arguments.len() == 1
            && let Some(target) = integer_conversion_target(name)
        {
            let destination =
                crate::kernel::MachineIntegerType::from_program_type(target.to_kernel_type())
                    .expect("conversion target is an integral machine type");
            let SyntaxTerm::Call { arguments, .. } = term else {
                unreachable!("matched above");
            };
            let [argument] = <[SyntaxTerm; 1]>::try_from(arguments).expect("one argument");
            return SurfaceTerm::ToMachine {
                operand: Box::new(self.integer_surface_term(argument, typing)),
                destination,
            };
        }
        // An application of a Click function that returns a C value, as
        // lowering reads it.
        if let SyntaxTerm::Call { name, arguments } = &term
            && let Some(definition) = self.plain_native_application(name, arguments, typing)
        {
            let SyntaxTerm::Call { arguments, .. } = term else {
                unreachable!("matched above");
            };
            let arguments = self.surface_arguments(&definition, arguments, typing);
            return SurfaceTerm::NativeApply {
                definition: Box::new(definition),
                arguments,
            };
        }
        // A slice operation, as lowering reads it before any other call.
        if let SyntaxTerm::Call { name, arguments } = &term
            && AnnotationLowerer::is_slice_operation(name)
            && let Some(operation) = self.slice_operation(name, arguments, typing)
        {
            return operation;
        }
        // An application lowering inlines, because it passes a callback or
        // returns a proposition, is its specialized body, a native term. A
        // slice operation lowering reads first stays `Untyped`.
        if let SyntaxTerm::Call { name, arguments } = &term
            && !AnnotationLowerer::is_slice_operation(name)
            && let Some(body) = self.specialized_application(name, arguments, typing)
        {
            return SurfaceTerm::Specialized {
                body: Box::new(self.native_surface_term(body, typing)),
            };
        }
        // A `let` lowering does not reduce first binds an algebraic or a
        // native value for its native body.
        if matches!(term, SyntaxTerm::Let { .. }) && matches!(lambdas::reduce_head(&term), Ok(None))
        {
            let SyntaxTerm::Let {
                name,
                click_type,
                value,
                body,
            } = term
            else {
                unreachable!("matched above");
            };
            return match self.native_let_value(&value, click_type.as_ref(), typing) {
                Some((bound, declared)) => SurfaceTerm::NativeLet {
                    body: Box::new(match declared {
                        Some(declared) => self.native_surface_term(
                            *body,
                            &typing.with_declared(name.clone(), declared),
                        ),
                        None => self.native_surface_term(*body, typing),
                    }),
                    name,
                    click_type,
                    value: Box::new(bound),
                },
                None => SurfaceTerm::Untyped(SyntaxTerm::Let {
                    name,
                    click_type,
                    value,
                    body,
                }),
            };
        }
        // A cast of a native operand, unless lowering refuses it as a byte
        // view of an operand that is no scalar object pointer.
        if let SyntaxTerm::CUnary {
            operand,
            lowered:
                ProgramExpression::Cast {
                    target_type,
                    pointee_struct,
                    integer_mode,
                    ..
                },
        } = &term
            && !self.refuses_byte_view_cast(
                operand,
                *target_type,
                pointee_struct,
                *integer_mode,
                typing,
            )
            && let Some(operand) = self.native_operand(operand, typing)
        {
            return SurfaceTerm::Cast {
                operand: Box::new(operand),
                target_type: *target_type,
                integer_mode: *integer_mode,
            };
        }
        // A member offset or subobject the front end resolved, of a native
        // pointer operand.
        if let SyntaxTerm::CUnary {
            operand,
            lowered:
                lowered @ (ProgramExpression::PointerOffsetBytes { .. }
                | ProgramExpression::Subobject { .. }),
        } = &term
            && let Some(pointer) = self.native_operand(operand, typing)
        {
            let pointer = Box::new(pointer);
            return match lowered {
                ProgramExpression::PointerOffsetBytes { bytes, .. } => {
                    SurfaceTerm::PointerOffsetBytes {
                        pointer,
                        bytes: *bytes,
                    }
                }
                ProgramExpression::Subobject { width, .. } => SurfaceTerm::Subobject {
                    pointer,
                    width: *width,
                },
                _ => unreachable!("matched above"),
            };
        }
        // `&operand` reads the address the front end resolved, with
        // `result` naming the contract result where it is in scope.
        if let SyntaxTerm::CUnary {
            operand,
            lowered:
                lowered @ (ProgramExpression::AddressOf(_) | ProgramExpression::CheckedObjectAddress(_)),
        } = &term
            && let Ok(expression) = {
                let values = if typing.contract_result_in_scope() {
                    BTreeMap::from([(
                        "result".to_string(),
                        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                            crate::kernel::CONTRACT_RESULT,
                        )),
                    )])
                } else {
                    BTreeMap::new()
                };
                super::substitute_program_expression_in(
                    lowered,
                    &super::ContractSubstitutions::for_contract_result(&values),
                )
            }
        {
            return SurfaceTerm::AddressOf {
                operand: Box::new(self.native_surface_term((**operand).clone(), typing)),
                expression,
            };
        }
        // A typed read the front end built reads its native pointer
        // operand at that type.
        if let SyntaxTerm::MemoryLoad { pointer, .. } = &term
            && let Some(pointer) = self.native_operand(pointer, typing)
        {
            let SyntaxTerm::MemoryLoad {
                value_type,
                volatile,
                pointee_constant,
                ..
            } = term
            else {
                unreachable!("matched above");
            };
            return SurfaceTerm::Read {
                pointer: Box::new(pointer),
                value_type,
                volatile,
                pointee_constant,
            };
        }
        // A load the front end typed reads its native pointer operand at
        // that type.
        if let SyntaxTerm::CUnary {
            operand,
            lowered: ProgramExpression::TypedLoad { value_type, .. },
        } = &term
            && let Some(pointer) = self.native_operand(operand, typing)
        {
            return SurfaceTerm::Dereference {
                pointer: Box::new(pointer),
                value_type: *value_type,
            };
        }
        // A load the front end left untyped reads at its pointer's pointee
        // type, where elaboration knows it and the access is not refused.
        if let SyntaxTerm::CUnary {
            operand,
            lowered: ProgramExpression::Load(_),
        } = &term
            && let Some(value_type) = self.pointee_element_type(operand, typing)
            && let Some(pointer) = self.native_operand(operand, typing)
        {
            return SurfaceTerm::Dereference {
                pointer: Box::new(pointer),
                value_type,
            };
        }
        // A C expression the front end resolved is read as it resolved it,
        // once lowering would not refuse it as an untyped pointer access.
        if let Some(expression) = self.resolved_program_expression(&term, typing) {
            return SurfaceTerm::Program { expression };
        }
        if self.is_current_field_read(&term, typing) {
            let SyntaxTerm::Field { lowered, .. } = term else {
                unreachable!("matched above");
            };
            return SurfaceTerm::Field { read: lowered };
        }
        // Any other field read, as lowering reads it: one through a state
        // reference or `result` reads the field from its typed base; one of
        // a C value with no fields is refused; any other is the read the
        // front end resolved. A read through a region's parameter or
        // result is an access path lowering reads from the execution, and
        // is not typed here yet.
        if region_parameter_read(&term).is_none()
            && region_result_read(&term).is_none()
            && let SyntaxTerm::Field {
                base,
                field,
                lowered,
                offset_bytes,
                ..
            } = term
        {
            if contract_expression_has_explicit_program_result_reference(&base)
                || matches!(
                    base.as_ref(),
                    SyntaxTerm::Old(_) | SyntaxTerm::At { .. } | SyntaxTerm::Exact(_)
                )
            {
                return SurfaceTerm::StateField {
                    base: Box::new(self.native_surface_term(*base, typing)),
                    read: lowered,
                    offset_bytes,
                };
            }
            if let Some(ClickType::Program(interface_type)) =
                self.contract_expression_click_type(&base, typing)
                && !interface_type.is_pointer()
            {
                return SurfaceTerm::Refused {
                    message: format!(
                        "cannot read field `{field}` of `{}`: `{}` has no fields",
                        diagnostics::describe_contract_expression(&base),
                        describe_interface_type(interface_type),
                    ),
                };
            }
            return SurfaceTerm::Field { read: lowered };
        }
        if let SyntaxTerm::Index(base, _) = &term
            && let Some((array, element)) = self.declared_array_element(base, typing)
        {
            let SyntaxTerm::Index(_, index) = term else {
                unreachable!("matched above");
            };
            return SurfaceTerm::Element {
                array,
                index: Box::new(self.native_surface_term(*index, typing)),
                element,
            };
        }
        // `base[index]` of an array field, or of a resolved C value such as
        // a local array, whose access path may project a by-value
        // aggregate, read at the element type its declaration gives it.
        // Lowering decides whether it projects. A named C variable is read
        // through its name instead.
        if let SyntaxTerm::Index(base, _) = &term
            && let SyntaxTerm::Field { lowered, .. } | SyntaxTerm::ProgramExpression(lowered) =
                base.as_ref()
            && !matches!(
                lowered,
                ProgramExpression::Variable(crate::kernel::BindingName::Named(_))
            )
            && let Some(root) = super::aggregate_projection_root(lowered)
            && self.declarations.may_project_aggregate(root)
            && let Some(element) = self.pointee_element_type(base, typing)
        {
            let root = root.clone();
            let SyntaxTerm::Index(base, index) = term else {
                unreachable!("matched above");
            };
            let base = self.native_surface_term(*base, typing);
            if matches!(base, SurfaceTerm::Untyped(_)) {
                return SurfaceTerm::Untyped(SyntaxTerm::Index(
                    Box::new(base.untyped_syntax().clone()),
                    index,
                ));
            }
            if let SurfaceTerm::Refused { .. } = base {
                return base;
            }
            return SurfaceTerm::FieldElement {
                base: Box::new(base),
                root,
                index: Box::new(self.native_surface_term(*index, typing)),
                element,
            };
        }
        let binary = |op, left, right| SurfaceTerm::Binary {
            op,
            kind: ArithmeticKind::Native,
            left,
            right,
        };
        match term {
            SyntaxTerm::Subtract(left, right) => {
                // A struct with no known layout steps by no width: the
                // term stays untyped, as lowering refuses it.
                let (Ok(left_width), Ok(right_width)) = (
                    self.contract_pointer_element_width(&left, typing),
                    self.contract_pointer_element_width(&right, typing),
                ) else {
                    return SurfaceTerm::Untyped(SyntaxTerm::Subtract(left, right));
                };
                match (left_width, right_width) {
                    (Some(element_width), None) => SurfaceTerm::PointerStep {
                        pointer: Box::new(self.native_surface_term(*left, typing)),
                        elements: Box::new(self.native_surface_term(*right, typing)),
                        element_width,
                        backward: true,
                    },
                    _ => binary(
                        Op::Subtract,
                        Box::new(self.native_surface_term(*left, typing)),
                        Box::new(self.native_surface_term(*right, typing)),
                    ),
                }
            }
            SyntaxTerm::Multiply(left, right) => binary(
                Op::Multiply,
                Box::new(self.native_surface_term(*left, typing)),
                Box::new(self.native_surface_term(*right, typing)),
            ),
            SyntaxTerm::Divide(left, right) => binary(
                Op::Divide,
                Box::new(self.native_surface_term(*left, typing)),
                Box::new(self.native_surface_term(*right, typing)),
            ),
            SyntaxTerm::Remainder(left, right) => binary(
                Op::Remainder,
                Box::new(self.native_surface_term(*left, typing)),
                Box::new(self.native_surface_term(*right, typing)),
            ),
            SyntaxTerm::ShiftLeft(left, right) => binary(
                Op::ShiftLeft,
                Box::new(self.native_surface_term(*left, typing)),
                Box::new(self.native_surface_term(*right, typing)),
            ),
            SyntaxTerm::RustShiftLeft(left, right) => binary(
                Op::RustShiftLeft,
                Box::new(self.native_surface_term(*left, typing)),
                Box::new(self.native_surface_term(*right, typing)),
            ),
            SyntaxTerm::ShiftRight(left, right) => binary(
                Op::ShiftRight,
                Box::new(self.native_surface_term(*left, typing)),
                Box::new(self.native_surface_term(*right, typing)),
            ),
            SyntaxTerm::RustShiftRight(left, right) => binary(
                Op::RustShiftRight,
                Box::new(self.native_surface_term(*left, typing)),
                Box::new(self.native_surface_term(*right, typing)),
            ),
            SyntaxTerm::BitwiseAnd(left, right) => binary(
                Op::BitwiseAnd,
                Box::new(self.native_surface_term(*left, typing)),
                Box::new(self.native_surface_term(*right, typing)),
            ),
            SyntaxTerm::BitwiseOr(left, right) => binary(
                Op::BitwiseOr,
                Box::new(self.native_surface_term(*left, typing)),
                Box::new(self.native_surface_term(*right, typing)),
            ),
            SyntaxTerm::BitwiseXor(left, right) => binary(
                Op::BitwiseXor,
                Box::new(self.native_surface_term(*left, typing)),
                Box::new(self.native_surface_term(*right, typing)),
            ),
            SyntaxTerm::BitwiseNot(operand) => SurfaceTerm::BitwiseNot {
                operand: Box::new(self.native_surface_term(*operand, typing)),
            },
            // A native `match` over a scrutinee of a known algebraic type,
            // with one arm per variant: each body a native term elaborated
            // with its bindings at its variant's field types, and whether it
            // is written as a leaf, which lowering's arm selection reads.
            SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
                match self.match_arm_field_types(&scrutinee, &arms, typing) {
                    Some(field_types) => SurfaceTerm::NativeMatch {
                        leaf_arms: arms
                            .iter()
                            .map(|arm| {
                                arm.body.generated_binder().is_some()
                                    || matches!(
                                        &arm.body,
                                        SyntaxTerm::IntegerLiteral(_)
                                            | SyntaxTerm::Binding(_)
                                            | SyntaxTerm::ProgramBinding(_)
                                            | SyntaxTerm::ProgramExpression(
                                                ProgramExpression::Variable(_)
                                                    | ProgramExpression::Value(_)
                                            )
                                    )
                            })
                            .collect(),
                        arms: self.surface_match_arms(
                            arms,
                            field_types,
                            typing,
                            Self::native_surface_term,
                        ),
                        scrutinee: Box::new(self.algebraic_surface_term(*scrutinee, typing)),
                    },
                    None => SurfaceTerm::Untyped(SyntaxTerm::AlgebraicMatch { scrutinee, arms }),
                }
            }
            // A C-valued fold: its endpoints, seed and body native terms,
            // the body seeing both binders at `int32`, as lowering binds
            // them.
            SyntaxTerm::RangeFold {
                start,
                end,
                initial,
                accumulator,
                item,
                body,
            } => {
                let int32 = ClickType::Program(InterfaceType::Int32);
                let body_typing = typing
                    .with_declared(accumulator.clone(), int32.clone())
                    .with_declared(item.clone(), int32);
                SurfaceTerm::NativeRangeFold {
                    start: Box::new(self.native_surface_term(*start, typing)),
                    end: Box::new(self.native_surface_term(*end, typing)),
                    initial: Box::new(self.native_surface_term(*initial, typing)),
                    body: Box::new(self.native_surface_term(*body, &body_typing)),
                    accumulator,
                    item,
                }
            }
            // A native conditional: its condition a clause, its branches
            // native terms.
            SyntaxTerm::If {
                condition,
                then_branch,
                else_branch,
            } => SurfaceTerm::NativeIf {
                condition: Box::new(self.elaborate_clause(&condition, typing).into_owned()),
                then_branch: Box::new(self.native_surface_term(*then_branch, typing)),
                else_branch: Box::new(self.native_surface_term(*else_branch, typing)),
            },
            // Lowering refuses the negation of an Integer, which stays
            // `Untyped`, so lowering refuses it again.
            SyntaxTerm::Negate(operand)
                if !self.contract_expression_is_integer(&operand, typing) =>
            {
                SurfaceTerm::Negate {
                    kind: ArithmeticKind::Native,
                    operand: Box::new(self.native_surface_term(*operand, typing)),
                }
            }
            // A region's result, at the type of the value its call
            // recorded; one the execution has no value for is refused with
            // the reason. With no execution here it stays `Untyped`.
            SyntaxTerm::RegionResult(region) if let Some(states) = self.retained_states => {
                match states.region_result_value_at(&region, typing.call_result_point()) {
                    Ok(value) => SurfaceTerm::RegionResult {
                        region,
                        ty: value.value().program_type(),
                    },
                    Err(message) => SurfaceTerm::Refused { message },
                }
            }
            // A region's allocation, at the type of the value its call
            // recorded; one the execution has no allocation for is refused
            // with the reason. With no execution here it stays `Untyped`.
            SyntaxTerm::RegionAllocation(region) if let Some(states) = self.retained_states => {
                match states.region_allocation(&region) {
                    Ok(value) => SurfaceTerm::RegionAllocation {
                        region,
                        ty: value.program_type(),
                    },
                    Err(message) => SurfaceTerm::Refused { message },
                }
            }
            // A C name the program binds, at the type its declaration
            // gives it; one with no known type stays `Untyped`.
            SyntaxTerm::ProgramBinding(name)
                if let Some(interface_type) = typing
                    .program_binding_click_type(name.as_str())
                    .and_then(|click_type| click_type.interface_type()) =>
            {
                SurfaceTerm::ProgramBinding {
                    name,
                    ty: interface_type.to_kernel_type(),
                }
            }
            // A Click binder read as a C value is read as the C name of its
            // spelling, typed as that name is. An algebraic one, which
            // lowering refuses here, and one with no known type stay
            // `Untyped`.
            SyntaxTerm::Binding(name) if !typing.binding_is_algebraic(name.as_str()) => {
                match self.native_surface_term(
                    SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                        crate::kernel::BindingName::Named(name.clone()),
                    )),
                    typing,
                ) {
                    SurfaceTerm::Untyped(_) => SurfaceTerm::Untyped(SyntaxTerm::Binding(name)),
                    typed => typed,
                }
            }
            // A binder the clause declares, read by its C spelling, is a
            // name at the type its binder declares.
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) if typing.declares(name.as_str()) => match typing
                .program_binding_click_type(name.as_str())
                .and_then(|click_type| click_type.interface_type())
            {
                Some(interface_type) => SurfaceTerm::Name {
                    name,
                    ty: LeafType::Program(interface_type.to_kernel_type()),
                },
                None => SurfaceTerm::Untyped(SyntaxTerm::ProgramExpression(
                    ProgramExpression::Variable(crate::kernel::BindingName::Named(name)),
                )),
            },
            // A C variable with a known declared type is a typed name; one
            // with no known type stays `Untyped`.
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => match self
                .program_name_type(name.as_str(), typing)
                .or_else(|| typing.point_local_type(&name))
            {
                Some(ty) => SurfaceTerm::Name {
                    name,
                    ty: LeafType::Program(ty),
                },
                None => SurfaceTerm::Untyped(SyntaxTerm::ProgramExpression(
                    ProgramExpression::Variable(crate::kernel::BindingName::Named(name)),
                )),
            },
            // A generated binder bound to a native value, by the clause or
            // an enclosing scope, is read at that value's type.
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                name @ crate::kernel::BindingName::Generated(_),
            )) if typing
                .program_binding_click_type(&name)
                .is_some_and(|click_type| click_type.interface_type().is_some()) =>
            {
                SurfaceTerm::Program {
                    expression: ProgramExpression::Variable(name),
                }
            }
            // A C name the front end resolved, with a known declared type,
            // is read as the resolved name; one with no known type stays
            // `Untyped`.
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name))
                if !matches!(name, crate::kernel::BindingName::Generated(_))
                    && self.program_name_type(name.clone(), typing).is_some() =>
            {
                SurfaceTerm::Program {
                    expression: ProgramExpression::Variable(name),
                }
            }
            // `count(R(..))` of a population lowering counts: its
            // arguments native terms, a wildcard kept as `None`.
            SyntaxTerm::ResourceCount(resource)
                if matches!(resource.as_ref(), ResourceClause::Declared { arguments, .. }
                    if super::resource_count_pattern_is_valid(arguments)) =>
            {
                let ResourceClause::Declared {
                    name, arguments, ..
                } = *resource
                else {
                    unreachable!("matched above");
                };
                SurfaceTerm::ResourceCount {
                    name,
                    arguments: arguments
                        .into_iter()
                        .map(|argument| match argument {
                            SyntaxTerm::ResourceWildcard => None,
                            argument => Some(self.native_surface_term(argument, typing)),
                        })
                        .collect(),
                }
            }
            // A resource's scalar field carries the type the parser
            // resolved for it.
            SyntaxTerm::ResourceField(access)
                if matches!(access.click_type, Some(ClickType::Program(_))) =>
            {
                SurfaceTerm::ResourceField { access }
            }
            // C types an unsuffixed decimal constant by its value. One too
            // large for `uint64` stays `Untyped`: lowering refuses it.
            SyntaxTerm::IntegerLiteral(text) => match text.parse::<u64>() {
                Ok(value) => SurfaceTerm::IntegerLiteral {
                    text,
                    ty: LeafType::Program(if value <= i32::MAX as u64 {
                        ProgramType::Int32
                    } else if value <= i64::MAX as u64 {
                        ProgramType::Int64
                    } else {
                        ProgramType::UInt64
                    }),
                },
                Err(_) => SurfaceTerm::Untyped(SyntaxTerm::IntegerLiteral(text)),
            },
            // A state reference's operand is typed where it is read, in
            // that point's scope.
            SyntaxTerm::Old(operand) => {
                // Where the entry has no scope of its own here, the operand
                // is typed in this one: its names' types do not depend on
                // the point, and lowering resolves the point itself.
                let entry = typing.at_entry(&self.point_inputs()).ok();
                let operand = match &entry {
                    Some(entry) => self.native_surface_term(*operand, &typing.over(&**entry)),
                    None => self.native_surface_term(*operand, typing),
                };
                SurfaceTerm::Old {
                    operand: Box::new(operand),
                }
            }
            SyntaxTerm::At {
                selector,
                expression,
            } => {
                let term = SyntaxTerm::At {
                    selector,
                    expression,
                };
                let SyntaxTerm::At {
                    selector,
                    expression,
                } = term
                else {
                    unreachable!("rebuilt above");
                };
                let scope = typing
                    .at_point(&selector, &self.point_inputs())
                    .ok()
                    .flatten();
                let operand = match &scope {
                    Some(scope) => self.native_surface_term(*expression, &typing.over(&**scope)),
                    None => self.native_surface_term(*expression, typing),
                };
                SurfaceTerm::At {
                    selector,
                    operand: Box::new(operand),
                }
            }
            SyntaxTerm::Exact(operand) => SurfaceTerm::Exact {
                place: diagnostics::describe_contract_expression(&operand),
                operand: Box::new(self.native_surface_term(*operand, typing)),
            },
            term => SurfaceTerm::Untyped(term),
        }
    }

    /// The array `base` names and its declared element type, where
    /// lowering reads `base[i]` from the declaration of a C name: a pointer
    /// or array the function, a global or a static declares, read here or,
    /// through `old` and `at`, at another state, and moved by `+` or `-`
    /// whole elements. A name read through an aggregate's entry value,
    /// `result`, or one with no declared element type stays `Untyped`, so
    /// lowering decides it as before.
    fn declared_array_element(
        &self,
        base: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<(SurfaceArray, ProgramType)> {
        match base {
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) if self.declarations.is_aggregate_root(name) => None,
            base => self
                .declared_memory_array(base, typing)
                .or_else(|| self.pointer_array(base, typing)),
        }
    }

    /// A pointer-valued base lowering reads as a pointer at the current
    /// state, at the element type its pointer's declaration gives it, such
    /// as a C++ reference's carrier. A base lowering reads otherwise (a
    /// name, `old`, `at`, a step or a call), one that may project a by-value
    /// aggregate, and one with no known element type stay `Untyped`.
    fn pointer_array(
        &self,
        base: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<(SurfaceArray, ProgramType)> {
        let projection_root = match base {
            SyntaxTerm::Binding(_)
            | SyntaxTerm::Old(_)
            | SyntaxTerm::At { .. }
            | SyntaxTerm::Add(..)
            | SyntaxTerm::Subtract(..)
            | SyntaxTerm::Call { .. }
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(_),
            )) => return None,
            SyntaxTerm::Field { lowered, .. }
            | SyntaxTerm::ArrayIndex { lowered, .. }
            | SyntaxTerm::ProgramExpression(lowered) => super::aggregate_projection_root(lowered),
            _ => None,
        };
        if projection_root.is_some_and(|root| self.declarations.may_project_aggregate(root)) {
            return None;
        }
        // A read through a region's parameter is lowered from its recorded
        // storage, not as a pointer here. So is one through a record
        // result, which `region_record_read` reads before this; any other
        // region result is a pointer like any other, once the recorded
        // states that tell the two apart are in hand.
        let mut root = base;
        while let SyntaxTerm::Field { base, .. } | SyntaxTerm::Index(base, _) = root {
            root = base;
        }
        match root {
            SyntaxTerm::RegionParameter { .. } => return None,
            SyntaxTerm::RegionResult(_) if self.retained_states.is_none() => return None,
            _ => {}
        }
        let element = self.pointee_element_type(base, typing)?;
        Some((
            SurfaceArray::Pointer(Box::new(self.native_surface_term(base.clone(), typing))),
            element,
        ))
    }

    /// The array `base` names, read from memory as `lower_array_ref_to_spec`
    /// reads it: an aggregate's name there is an array like any other. A
    /// step's offset is typed where its array is read.
    /// The array `base` names as lowering reads an array ref: a declared
    /// array, or else a pointer-valued base.
    fn memory_or_pointer_array(
        &self,
        base: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<(SurfaceArray, ProgramType)> {
        self.declared_memory_array(base, typing)
            .or_else(|| self.pointer_array(base, typing))
    }

    fn declared_memory_array(
        &self,
        base: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<(SurfaceArray, ProgramType)> {
        match base {
            // A name a binder here declares, such as a typed `let`, is read
            // at its declared type's pointee, shadowing any declaration of
            // the same name; a binder of another type is no array.
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) if typing.declares(name.as_str()) => Some((
                SurfaceArray::Name(name.clone()),
                typing
                    .binding_click_type(name.as_str())?
                    .interface_type()?
                    .to_kernel_type()
                    .pointee_type()?,
            )),
            // The contract result is read as lowering reads it: the result
            // pointer's pointee, from the declared result type or else the
            // one the context carries.
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) if name == "result" && typing.contract_result_in_scope() => Some((
                SurfaceArray::Name(name.clone()),
                self.name_pointee_element_type(name, typing)?,
            )),
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => self.declared_name_array(name).or_else(|| {
                Some((
                    SurfaceArray::Name(name.clone()),
                    typing.point_local_array_element_type(name)?,
                ))
            }),
            // A pointer-valued pure call steps by its result's pointee, as
            // lowering reads it at the current state: `slice::as_ptr(s)[1]`
            // reads the element at offset 1. A call whose result has no
            // known pointee stays `Untyped`, so lowering decides it.
            SyntaxTerm::Call { .. } => {
                let element = self
                    .infer_unconstrained_call_argument_type(base, typing)
                    .ok()??
                    .interface_type()?
                    .pointee_type()?
                    .to_kernel_type();
                Some((
                    SurfaceArray::Pointer(Box::new(self.native_surface_term(base.clone(), typing))),
                    element,
                ))
            }
            SyntaxTerm::Old(array) => {
                let entry = typing.at_entry(&self.point_inputs()).ok();
                // Lowering reads the operand's array at entry as it reads one
                // here: a declared array, or else a pointer-valued base.
                let (array, element) = match &entry {
                    Some(entry) => self.memory_or_pointer_array(array, &typing.over(&**entry)),
                    None => self.memory_or_pointer_array(array, typing),
                }?;
                Some((SurfaceArray::Old(Box::new(array)), element))
            }
            SyntaxTerm::At {
                selector,
                expression,
            } => {
                let scope = typing
                    .at_point(selector, &self.point_inputs())
                    .ok()
                    .flatten();
                let (array, element) = match &scope {
                    Some(scope) => self.memory_or_pointer_array(expression, &typing.over(&**scope)),
                    None => self.memory_or_pointer_array(expression, typing),
                }?;
                Some((
                    SurfaceArray::At {
                        selector: selector.clone(),
                        array: Box::new(array),
                    },
                    element,
                ))
            }
            // Lowering moves the left operand's array when it is one, as
            // here, and reads the right operand as the step.
            SyntaxTerm::Add(array, elements) | SyntaxTerm::Subtract(array, elements) => {
                let (array, element) = self.declared_memory_array(array, typing)?;
                Some((
                    SurfaceArray::Step {
                        array: Box::new(array),
                        elements: Box::new(self.native_surface_term((**elements).clone(), typing)),
                        backward: matches!(base, SyntaxTerm::Subtract(..)),
                    },
                    element,
                ))
            }
            _ => None,
        }
    }

    /// The value a native `let` binds, as lowering decides, and the type
    /// its body reads the name at where the `let` declares one: an
    /// algebraic or a native value. An Integer value, which lowering refuses
    /// in a native operand, has none. The value's own type is not read:
    /// where it is known depends on the scope elaboration runs in.
    fn native_let_value(
        &self,
        value: &SyntaxTerm,
        click_type: Option<&ClickType>,
        typing: &TypingEnvironment<'_>,
    ) -> Option<(crate::surface::SurfaceLetValue, Option<ClickType>)> {
        if contract_expression_is_algebraic(
            value,
            self.definitions.functions,
            typing,
            &mut Vec::new(),
        ) {
            // The body sees the name at its stated algebraic type, or else
            // at the type of its value, as an algebraic body's `let` does.
            let declared = self.let_algebraic_type(value, click_type, typing);
            return Some((
                crate::surface::SurfaceLetValue::Algebraic(
                    self.algebraic_surface_term(value.clone(), typing),
                ),
                declared,
            ));
        }
        if matches!(click_type, Some(ClickType::Integer))
            || self.contract_expression_is_integer(value, typing)
        {
            return None;
        }
        let term = self.native_operand(value, typing)?;
        // The body sees the name at its stated type, or else at its C
        // value's, as an algebraic `let`'s body does.
        let declared = click_type.cloned().or_else(|| {
            self.contract_expression_click_type_in_scope(value, typing, &mut Vec::new())
                .filter(|click_type| click_type.interface_type().is_some())
        });
        Some((
            crate::surface::SurfaceLetValue::Native {
                term,
                click_type: click_type.cloned(),
            },
            declared,
        ))
    }

    /// The algebraic type a `let` binds its name at: the stated one, or
    /// else its value's. A call's value is of its definition's result
    /// instantiated for its arguments, as lowering applies it, so a
    /// generic function's `Vec<T>` result is the `Vec<uint32>` it returns
    /// here.
    fn let_algebraic_type(
        &self,
        value: &SyntaxTerm,
        click_type: Option<&ClickType>,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ClickType> {
        if let Some(declared @ ClickType::Algebraic(_)) = click_type {
            return Some(declared.clone());
        }
        let inferred = match value {
            SyntaxTerm::Call { name, arguments } => {
                let definition = self.definitions.functions.get(name)?;
                self.instantiate_click_function_for_call(definition, arguments, typing)
                    .ok()?
                    .return_type()
                    .clone()
            }
            _ => self.contract_expression_click_type_in_scope(value, typing, &mut Vec::new())?,
        };
        matches!(inferred, ClickType::Algebraic(_)).then_some(inferred)
    }

    /// The value an algebraic body's `let` binds, classified as lowering
    /// classifies it: an Integer, stated or inferred; else an algebraic
    /// value, stated or inferred; else a native value. With it, the type the
    /// body sees the name at: an Integer's, an algebraic value's type known
    /// here, or a native value's stated type. `None` for a native value
    /// with no native form here.
    fn algebraic_let_value(
        &self,
        value: &SyntaxTerm,
        click_type: Option<&ClickType>,
        typing: &TypingEnvironment<'_>,
    ) -> Option<(crate::surface::SurfaceLetValue, Option<ClickType>)> {
        if click_type == Some(&ClickType::Integer)
            || (click_type.is_none() && self.contract_expression_is_integer(value, typing))
        {
            return Some((
                crate::surface::SurfaceLetValue::Integer(
                    self.integer_surface_term(value.clone(), typing),
                ),
                Some(ClickType::Integer),
            ));
        }
        if matches!(click_type, Some(ClickType::Algebraic(_)))
            || contract_expression_is_algebraic(
                value,
                self.definitions.functions,
                typing,
                &mut Vec::new(),
            )
        {
            let declared = self.let_algebraic_type(value, click_type, typing);
            return Some((
                crate::surface::SurfaceLetValue::Algebraic(
                    self.algebraic_surface_term(value.clone(), typing),
                ),
                declared,
            ));
        }
        let term = self.native_operand(value, typing)?;
        Some((
            crate::surface::SurfaceLetValue::Native {
                term,
                click_type: click_type.cloned(),
            },
            click_type.cloned(),
        ))
    }

    /// Whether lowering refuses a cast to `uint8 *` as a byte view: of an
    /// operand that is not a 64-bit integer, states a pointee, and is no
    /// scalar object pointer.
    fn refuses_byte_view_cast(
        &self,
        operand: &SyntaxTerm,
        target_type: ProgramType,
        pointee_struct: &Option<String>,
        integer_mode: crate::kernel::IntegerCastMode,
        typing: &TypingEnvironment<'_>,
    ) -> bool {
        target_type == ProgramType::UInt8Pointer
            && pointee_struct.is_none()
            && integer_mode != crate::kernel::IntegerCastMode::PointerCoercion
            && !matches!(
                self.contract_expression_click_type(operand, typing),
                Some(ClickType::Program(
                    InterfaceType::Int64(_) | InterfaceType::UInt64(_)
                ))
            )
            && self.pointee_less_operand(operand, typing).is_none()
            && !self
                .contract_pointer_element_type(operand, typing)
                .is_some_and(|element| !element.is_pointer() && element.byte_width() > 0)
    }

    /// The C expression the front end resolved `term` to, where lowering
    /// reads `term` as that expression: a resolved expression other than a
    /// name, a qualified C name, or an array element not read through a
    /// region or `result`, which lowering would not refuse as an untyped
    /// pointer access. A name keeps its own typed form.
    fn resolved_program_expression(
        &self,
        term: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ProgramExpression> {
        let expression = match term {
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(_)) => return None,
            SyntaxTerm::ProgramExpression(expression)
            | SyntaxTerm::QualifiedC {
                lowered: expression,
                ..
            } => expression,
            SyntaxTerm::ArrayIndex {
                base,
                indexes,
                lowered,
                ..
            } if region_parameter_read(term).is_none()
                && !contract_expression_has_explicit_program_result_reference(base)
                && !indexes
                    .iter()
                    .any(contract_expression_has_explicit_program_result_reference) =>
            {
                lowered
            }
            _ => return None,
        };
        self.refuse_untyped_pointer_access(term, typing)
            .is_ok()
            .then(|| expression.clone())
    }

    /// A read through a region's record result or by-value parameter, as
    /// lowering resolves it, or the reason lowering refuses it; `None` for
    /// any other term, or with no execution to resolve it in.
    fn region_record_read(&self, term: &SyntaxTerm) -> Option<SurfaceTerm> {
        self.retained_states?;
        let resolved = match region_result_record_read(self.retained_states, term) {
            Err(message) => return Some(SurfaceTerm::Refused { message }),
            Ok(Some((region, accesses, through_pointer))) => {
                resolve_region_result_read(self.retained_states, region, &accesses, through_pointer)
                    .map(|(expression, exit)| {
                        let read = SurfaceTerm::Program { expression };
                        match exit {
                            None => read,
                            Some(selector) => SurfaceTerm::At {
                                selector,
                                operand: Box::new(read),
                            },
                        }
                    })
            }
            Ok(None) => {
                let (region, name, accesses) = region_parameter_read(term)?;
                resolve_region_parameter_read(self.retained_states, region, name, &accesses)
                    .map(|expression| SurfaceTerm::Program { expression })
            }
        };
        Some(resolved.unwrap_or_else(|message| SurfaceTerm::Refused { message }))
    }

    /// Whether `term` is a field read lowering reads as the front end
    /// resolved it, here: not one through a region's parameter or result,
    /// at another state, or through `result`, and not one of a base that
    /// is a C value with no fields, which lowering refuses. A value of a
    /// type parameter may have fields: a struct-valued one is the pointer to
    /// its storage, as for a struct parameter.
    fn is_current_field_read(&self, term: &SyntaxTerm, typing: &TypingEnvironment<'_>) -> bool {
        let SyntaxTerm::Field { base, .. } = term else {
            return false;
        };
        region_parameter_read(term).is_none()
            && region_result_read(term).is_none()
            && !contract_expression_has_explicit_program_result_reference(base)
            && !matches!(
                base.as_ref(),
                SyntaxTerm::Old(_) | SyntaxTerm::At { .. } | SyntaxTerm::Exact(_)
            )
            && !matches!(
                self.contract_expression_click_type(base, typing),
                Some(ClickType::Program(interface_type))
                    if !interface_type.is_pointer()
                        && !matches!(interface_type, InterfaceType::Parameter(_))
            )
    }

    /// The arguments of an application at `definition`: an Integer
    /// parameter's argument elaborated as an Integer operand, any other's
    /// kept as written.
    fn surface_arguments(
        &self,
        definition: &ClickFunctionDefinition,
        arguments: Vec<SyntaxTerm>,
        typing: &TypingEnvironment<'_>,
    ) -> Vec<crate::surface::SurfaceArgument> {
        definition
            .parameters()
            .iter()
            .zip(arguments)
            .map(|(parameter, argument)| match parameter.click_type() {
                ClickType::Integer => crate::surface::SurfaceArgument::Integer(
                    self.integer_surface_term(argument, typing),
                ),
                ClickType::Algebraic(_) => crate::surface::SurfaceArgument::Algebraic(
                    self.algebraic_surface_term(argument, typing),
                ),
                ClickType::Program(interface_type)
                | ClickType::CObjectPointer { interface_type, .. }
                    if crate::surface::lowering::argument_is_null_pointer_constant(
                        &argument,
                        *interface_type,
                    ) =>
                {
                    crate::surface::SurfaceArgument::NullPointer
                }
                // An array reference, read at the element type elaboration
                // gives it, and viewed as the parameter's own element when
                // its elements are of the other signedness.
                ClickType::Program(_) | ClickType::CObjectPointer { .. }
                    if crate::surface::parameter_is_click_array_ref(parameter) =>
                {
                    match self.surface_array_ref(&argument, typing) {
                        Some(array) => {
                            let view = crate::surface::click_array_element_type(
                                parameter.interface_type(),
                            )
                            .filter(|expected| {
                                array.element_type != *expected
                                    && crate::surface::validation::array_ref_elements_compatible(
                                        array.element_type,
                                        *expected,
                                    )
                                    && expected.pointer_to().is_some()
                            });
                            crate::surface::SurfaceArgument::ArrayRef { array, view }
                        }
                        None => crate::surface::SurfaceArgument::Untyped(argument),
                    }
                }
                ClickType::Program(_) | ClickType::CObjectPointer { .. } => {
                    match self.native_operand(&argument, typing) {
                        Some(term) => crate::surface::SurfaceArgument::Native(term),
                        None => crate::surface::SurfaceArgument::Untyped(argument),
                    }
                }
                _ => crate::surface::SurfaceArgument::Untyped(argument),
            })
            .collect()
    }

    /// The definition `name(arguments)` applies, instantiated for its
    /// arguments as lowering instantiates it, when lowering reads the call
    /// as a plain C-valued application: a declared function returning a C
    /// value, not a slice operation, taking no callback and not returning a
    /// proposition, applied to one argument per parameter. Any other call,
    /// and a generic one whose type arguments do not follow from its
    /// arguments here, stays `Untyped`, so lowering reads or refuses it as
    /// before.
    fn plain_native_application(
        &self,
        name: &str,
        arguments: &[SyntaxTerm],
        typing: &TypingEnvironment<'_>,
    ) -> Option<ClickFunctionDefinition> {
        if integer_conversion_target(name).is_some() {
            return None;
        }
        let definition = self.definitions.functions.get(name)?;
        let definition = self
            .instantiate_click_function_for_call(definition, arguments, typing)
            .ok()?;
        (!AnnotationLowerer::is_slice_operation(definition.name())
            && !lambdas::has_function_parameters(&definition)
            && definition.return_type() != &ClickType::Proposition
            && definition.parameters().len() == arguments.len()
            && definition.return_type().interface_type().is_some())
        .then_some(definition)
    }

    /// The body lowering inlines for `name(arguments)`: the call of a
    /// declared function that takes a callback or returns a proposition,
    /// specialized for its arguments at the definition instantiated for
    /// them. `None` for any other call, and for one whose instantiation or
    /// specialization fails, which stays `Untyped`, so lowering reports it.
    fn specialized_application(
        &self,
        name: &str,
        arguments: &[SyntaxTerm],
        typing: &TypingEnvironment<'_>,
    ) -> Option<SyntaxTerm> {
        if name == "to_integer" || is_integer_truncation(name) {
            return None;
        }
        let definition = self.definitions.functions.get(name)?;
        if !lambdas::has_function_parameters(definition)
            && definition.return_type() != &ClickType::Proposition
        {
            return None;
        }
        let definition = self
            .instantiate_click_function_for_call(definition, arguments, typing)
            .ok()?;
        lambdas::specialize_call(&definition, arguments).ok()?
    }

    /// The definition `name(arguments)` applies, instantiated for its
    /// arguments as lowering instantiates it, when lowering reads the call
    /// as a plain Integer application: a declared function returning an
    /// Integer at this call, with no callback parameter, applied to one
    /// argument per parameter. A generic function whose type arguments do
    /// not follow from its arguments, and any other call, stays `Untyped`.
    fn plain_integer_application(
        &self,
        name: &str,
        arguments: &[SyntaxTerm],
        typing: &TypingEnvironment<'_>,
    ) -> Option<ClickFunctionDefinition> {
        if name == "to_integer" || is_integer_truncation(name) {
            return None;
        }
        let definition = self.definitions.functions.get(name)?;
        if lambdas::has_function_parameters(definition)
            || definition.parameters().len() != arguments.len()
        {
            return None;
        }
        let definition = self
            .instantiate_click_function_for_call(definition, arguments, typing)
            .ok()?;
        (definition.return_type() == &ClickType::Integer).then_some(definition)
    }

    /// The array reference `term` reads, decided from types: a name at its
    /// pointee, `old` and `at` in that state's scope, a step of whichever
    /// operand is an array (the left one first), a call at its result's
    /// pointee, and any other pointer at its pointee. `None` where no
    /// element type is known, which lowering refuses or reads at the
    /// placeholder as before.
    pub(super) fn surface_array_ref(
        &self,
        term: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<crate::surface::SurfaceArrayRef> {
        use crate::surface::{SurfaceArrayRef, SurfaceArrayRefForm as Form};
        let pointer = |term: &SyntaxTerm, element_type| SurfaceArrayRef {
            form: Form::Pointer(self.native_surface_term(term.clone(), typing)),
            element_type,
        };
        match term {
            SyntaxTerm::Old(inner) => {
                let entry = typing.at_entry(&self.point_inputs()).ok();
                let array = match &entry {
                    Some(entry) => self.surface_array_ref(inner, &typing.over(&**entry)),
                    None => self.surface_array_ref(inner, typing),
                }?;
                Some(SurfaceArrayRef {
                    element_type: array.element_type,
                    form: Form::Old(Box::new(array)),
                })
            }
            SyntaxTerm::At {
                selector,
                expression,
            } => {
                let scope = typing
                    .at_point(selector, &self.point_inputs())
                    .ok()
                    .flatten();
                let array = match &scope {
                    Some(scope) => self.surface_array_ref(expression, &typing.over(&**scope)),
                    None => self.surface_array_ref(expression, typing),
                }?;
                Some(SurfaceArrayRef {
                    element_type: array.element_type,
                    form: Form::At {
                        selector: selector.clone(),
                        array: Box::new(array),
                    },
                })
            }
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => Some(SurfaceArrayRef {
                element_type: self.pointee_element_type(term, typing)?,
                form: Form::Name(name.clone()),
            }),
            SyntaxTerm::Add(left, right) => {
                let step = |array: SurfaceArrayRef, offset: &SyntaxTerm| SurfaceArrayRef {
                    element_type: array.element_type,
                    form: Form::Step {
                        array: Box::new(array),
                        offset: self.native_surface_term(offset.clone(), typing),
                        backward: false,
                    },
                };
                if let Some(array) = self.surface_array_ref(left, typing) {
                    return Some(step(array, right));
                }
                if let Some(array) = self.surface_array_ref(right, typing) {
                    return Some(step(array, left));
                }
                Some(pointer(term, self.pointee_element_type(term, typing)?))
            }
            SyntaxTerm::Subtract(left, right) => {
                if let Some(array) = self.surface_array_ref(left, typing) {
                    return Some(SurfaceArrayRef {
                        element_type: array.element_type,
                        form: Form::Step {
                            array: Box::new(array),
                            offset: self.native_surface_term((**right).clone(), typing),
                            backward: true,
                        },
                    });
                }
                Some(pointer(term, self.pointee_element_type(term, typing)?))
            }
            // A pointer-valued pure call steps by its result's pointee.
            SyntaxTerm::Call { .. } => {
                let element_type = match self
                    .infer_unconstrained_call_argument_type(term, typing)
                    .ok()?
                    .and_then(|result| result.interface_type())
                    .and_then(|result| result.pointee_type())
                {
                    Some(element_type) => element_type.to_kernel_type(),
                    None => self.pointee_element_type(term, typing)?,
                };
                Some(pointer(term, element_type))
            }
            term => Some(pointer(term, self.pointee_element_type(term, typing)?)),
        }
    }

    /// The Surface form of the predicate call `name(arguments)`, as
    /// lowering reads it: a `Prop` function's specialized body, elaborated
    /// as a proposition value, or `held`, `little_endian` or
    /// `same_allocation` over native operands. `None` for a termination
    /// atom, a contract or user predicate, and a call lowering refuses,
    /// which stay `Untyped`.
    fn predicate_call(
        &self,
        name: &str,
        arguments: &[SyntaxTerm],
        typing: &TypingEnvironment<'_>,
    ) -> Option<SurfaceProposition<'static>> {
        if let Some(definition) = self
            .definitions
            .functions
            .get(name)
            .filter(|definition| definition.return_type() == &ClickType::Proposition)
        {
            let definition = self
                .instantiate_click_function_for_call(definition, arguments, typing)
                .ok()?;
            let body = lambdas::specialize_call(&definition, arguments).ok()??;
            return self.elaborate_proposition_value(&body, typing);
        }
        if let Some(kind) = crate::kernel::TerminationAtomKind::from_spelling(name) {
            return self.termination_atom(kind, arguments);
        }
        if !matches!(name, "held" | "little_endian" | "same_allocation")
            && let Some(signature) = self.definitions.predicates.contract_signature(name)
        {
            return self.contract_predicate(name, &signature, arguments, typing);
        }
        match (name, arguments) {
            ("held", [mutex]) => Some(SurfaceProposition::MutexHeld {
                mutex: self.native_operand(mutex, typing)?,
            }),
            ("little_endian", []) => Some(SurfaceProposition::LittleEndian),
            ("same_allocation", [left, right]) => Some(SurfaceProposition::SameAllocation {
                left: self.native_operand(left, typing)?,
                right: self.native_operand(right, typing)?,
            }),
            // A call lowering refuses for its name or its number of
            // arguments is refused with lowering's reason.
            ("held", _) => Some(SurfaceProposition::Refused {
                message: format!("held expects one mutex pointer, got {}", arguments.len()),
            }),
            ("little_endian", _) => Some(SurfaceProposition::Refused {
                message: "little_endian expects no arguments".to_string(),
            }),
            ("same_allocation", _) => Some(SurfaceProposition::Refused {
                message: format!(
                    "same_allocation expects two pointer arguments, got {}",
                    arguments.len()
                ),
            }),
            _ => match self.definitions.predicates.get(name) {
                None => Some(SurfaceProposition::Refused {
                    message: format!("unknown predicate `{name}`"),
                }),
                Some(definition) if definition.parameters().len() != arguments.len() => {
                    Some(SurfaceProposition::Refused {
                        message: format!(
                            "predicate `{}` expects {} argument(s), got {}",
                            definition.name(),
                            definition.parameters().len(),
                            arguments.len()
                        ),
                    })
                }
                Some(_) => self.user_predicate(name, arguments, typing),
            },
        }
    }

    /// A user predicate applied to its arguments, as lowering applies it
    /// when every parameter is a C value: an array reference, viewed as
    /// the parameter's own elements when its elements are of the other
    /// signedness, or a native value. A predicate with any other parameter
    /// is inlined by lowering, and stays `Untyped`, as does a call lowering
    /// refuses for incompatible elements.
    fn user_predicate(
        &self,
        name: &str,
        arguments: &[SyntaxTerm],
        typing: &TypingEnvironment<'_>,
    ) -> Option<SurfaceProposition<'static>> {
        let definition = self.definitions.predicates.get(name)?;
        if definition.parameters().len() != arguments.len() {
            return None;
        }
        let definition = self
            .instantiate_predicate_for_call(definition, arguments, typing)
            .ok()?;
        if definition
            .parameters()
            .iter()
            .any(|parameter| matches!(parameter.click_type(), ClickType::Algebraic(_)))
        {
            return self.inlined_predicate(definition, arguments, typing);
        }
        let arguments = definition
            .parameters()
            .iter()
            .zip(arguments)
            .map(|(parameter, argument)| match parameter.click_type() {
                ClickType::Program(_) | ClickType::CObjectPointer { .. }
                    if crate::surface::parameter_is_click_array_ref(parameter) =>
                {
                    let expected =
                        crate::surface::click_array_element_type(parameter.interface_type())?;
                    let array = self.surface_array_ref(argument, typing)?;
                    crate::surface::validation::array_ref_elements_compatible(
                        array.element_type,
                        expected,
                    )
                    .then(|| crate::surface::SurfaceArgument::ArrayRef {
                        view: (array.element_type != expected).then_some(expected),
                        array,
                    })
                }
                ClickType::Program(_) | ClickType::CObjectPointer { .. } => Some(
                    crate::surface::SurfaceArgument::Native(self.native_operand(argument, typing)?),
                ),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        Some(SurfaceProposition::UserPredicate {
            definition: Box::new(definition),
            arguments,
        })
    }

    /// A user predicate with an algebraic parameter, as lowering inlines
    /// it: each argument an algebraic value, an array reference read as
    /// written, or a native value, and the body elaborated in the scope of
    /// the parameters alone. A parameter lowering refuses, of any other
    /// kind, leaves the call `Untyped`.
    fn inlined_predicate(
        &self,
        definition: PredicateDefinition,
        arguments: &[SyntaxTerm],
        typing: &TypingEnvironment<'_>,
    ) -> Option<SurfaceProposition<'static>> {
        let arguments = definition
            .parameters()
            .iter()
            .zip(arguments)
            .map(|(parameter, argument)| match parameter.click_type() {
                ClickType::Algebraic(_) => Some(crate::surface::SurfaceArgument::Algebraic(
                    self.algebraic_surface_term(argument.clone(), typing),
                )),
                ClickType::Program(_) | ClickType::CObjectPointer { .. }
                    if crate::surface::parameter_is_click_array_ref(parameter) =>
                {
                    Some(crate::surface::SurfaceArgument::ArrayRef {
                        array: self.surface_array_ref(argument, typing)?,
                        view: None,
                    })
                }
                ClickType::Program(_) | ClickType::CObjectPointer { .. } => Some(
                    crate::surface::SurfaceArgument::Native(self.native_operand(argument, typing)?),
                ),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        let scope = predicate_scope::PredicateScope {
            parameters: definition.parameters(),
        };
        let body = self
            .elaborate_clause(definition.body(), &TypingEnvironment::in_scope(&scope))
            .into_owned();
        Some(SurfaceProposition::InlinedPredicate {
            definition: Box::new(definition),
            arguments,
            body: Box::new(body),
        })
    }

    /// The contract predicate `name` of a function pointer of `signature`
    /// and its value parameters' arguments, as lowering reads it: a written
    /// function resolved to its execution's address, any other function
    /// pointer and each value a native operand. `None` for the wrong number
    /// of arguments, which lowering refuses.
    fn contract_predicate(
        &self,
        name: &str,
        signature: &InterfaceType,
        arguments: &[SyntaxTerm],
        typing: &TypingEnvironment<'_>,
    ) -> Option<SurfaceProposition<'static>> {
        let value_count = self
            .definitions
            .predicates
            .contract_definition(name)
            .map_or(0, |definition| definition.value_parameters().len());
        let (function, values) = arguments
            .split_first()
            .filter(|(_, values)| values.len() == value_count)?;
        let function = match crate::surface::contract_expression_function_address(function) {
            Some(target) => {
                crate::surface::SurfaceContractFunction::Address(ProgramValue::typed_pointer(
                    Address::function(
                        self.definitions
                            .predicates
                            .function_execution_name(target)
                            .to_string(),
                    ),
                    signature.to_kernel_type(),
                ))
            }
            None => crate::surface::SurfaceContractFunction::Native(
                self.native_operand(function, typing)?,
            ),
        };
        Some(SurfaceProposition::ContractPredicate {
            predicate: FunctionContract::predicate_name_for(name),
            function,
            values: values
                .iter()
                .map(|value| self.native_operand(value, typing))
                .collect::<Option<Vec<_>>>()?,
        })
    }

    /// The termination atom of `kind` applied to `arguments`, resolved in the
    /// `termination by` proof's scope to the predicate it names. `None`
    /// outside such a proof or for invalid arguments, which lowering refuses.
    fn termination_atom(
        &self,
        kind: crate::kernel::TerminationAtomKind,
        arguments: &[SyntaxTerm],
    ) -> Option<SurfaceProposition<'static>> {
        let scope = self.definitions.termination_scope?;
        let function = match (kind, arguments) {
            (crate::kernel::TerminationAtomKind::Callbacks, []) => "",
            (_, [SyntaxTerm::Binding(name)])
                if kind != crate::kernel::TerminationAtomKind::Callbacks =>
            {
                name
            }
            _ => return None,
        };
        let function = self.definitions.termination_function_key(function).ok()?;
        let crate::kernel::Proposition::Predicate { name, .. } = scope.atom(kind, function).ok()?
        else {
            unreachable!("a termination atom is a predicate");
        };
        Some(SurfaceProposition::TerminationAtom { predicate: name })
    }

    /// A resource subject as lowering reads it, its C operands native
    /// terms and a saved range's element width the pointer's declared one.
    /// `None` for a segment, an operand with no native form here, or a
    /// saved range whose width lowering learns only from the lowered base.
    pub(super) fn surface_resource(
        &self,
        subject: &ResourceSubject,
        typing: &TypingEnvironment<'_>,
    ) -> Option<crate::surface::SurfaceResource> {
        use crate::surface::SurfaceResource as R;
        Some(match subject {
            ResourceSubject::At { selector, resource } => {
                let scope = typing
                    .at_point(selector, &self.point_inputs())
                    .ok()
                    .flatten();
                let resource = match &scope {
                    Some(scope) => self.surface_resource(resource, &typing.over(&**scope)),
                    None => self.surface_resource(resource, typing),
                }?;
                R::At {
                    selector: selector.clone(),
                    resource: Box::new(resource),
                }
            }
            ResourceSubject::Star(left, right) => R::Star(
                Box::new(self.surface_resource(left, typing)?),
                Box::new(self.surface_resource(right, typing)?),
            ),
            ResourceSubject::Emp => R::Emp,
            ResourceSubject::Instance { name, identity, at } => R::Instance {
                name: name.clone(),
                identity: *identity,
                at: at.clone(),
            },
            ResourceSubject::Footprint(region) => R::Footprint(region.clone()),
            ResourceSubject::Parameter { name, index } => R::Parameter {
                name: name.clone(),
                index: *index,
            },
            ResourceSubject::Captured { value, .. } => R::Captured {
                value: value.clone(),
            },
            ResourceSubject::SavedMemory { base, start, end } => R::SavedMemory {
                element_width: self.contract_pointer_element_width(base, typing).ok()??,
                base: self.native_operand(base, typing)?,
                start: self.native_operand(start, typing)?,
                end: match end {
                    Some(end) => Some(self.native_operand(end, typing)?),
                    None => None,
                },
            },
            ResourceSubject::Memory(segment) => R::Memory {
                element_width: self.segment_element_width(segment, typing)?,
                segment: Box::new(segment.clone()),
            },
            ResourceSubject::Declared {
                kind,
                name,
                arguments,
                ..
            } => R::Declared {
                kind: *kind,
                name: name.clone(),
                arguments: arguments
                    .iter()
                    .map(|argument| self.native_operand(argument, typing))
                    .collect::<Option<Vec<_>>>()?,
            },
        })
    }

    /// The width of the element a contract segment steps by, from the
    /// declarations of its base where the segment is read: a whole object's
    /// four-byte carrier, a field's width, a parameter's declared pointee
    /// width, or the base's declared pointer element. `None` where no
    /// declaration gives one.
    fn segment_element_width(
        &self,
        segment: &crate::surface::ContractSegment,
        typing: &TypingEnvironment<'_>,
    ) -> Option<u32> {
        match segment.state {
            crate::surface::ContractSegmentState::Current => {
                self.segment_element_width_here(segment, typing)
            }
            crate::surface::ContractSegmentState::Old => {
                let entry = typing.at_entry(&self.point_inputs()).ok()?;
                self.segment_element_width_here(segment, &typing.over(&*entry))
            }
        }
    }

    fn segment_element_width_here(
        &self,
        segment: &crate::surface::ContractSegment,
        typing: &TypingEnvironment<'_>,
    ) -> Option<u32> {
        use crate::surface::ContractSegmentSurface as Surface;
        if matches!(
            segment.surface,
            Surface::Object(_) | Surface::ObjectPlace { .. }
        ) {
            return Some(4);
        }
        if let Some(width) = segment.field_element_width() {
            return Some(width);
        }
        if !matches!(segment.surface, Surface::Range { .. }) {
            return Some(
                self.program_expression_array_element_type(&segment.base, typing)?
                    .byte_width(),
            );
        }
        // A struct with no known layout gives no width, rather than its
        // carrier's.
        match self.program_expression_array_element_width(&segment.base, typing) {
            Ok(Some(width)) => Some(width),
            Ok(None) => Some(
                self.program_expression_array_element_type(&segment.base, typing)?
                    .byte_width(),
            ),
            Err(_) => None,
        }
    }

    /// The Surface form of the slice operation `name(arguments)`, as
    /// `lower_slice_operation_to_spec` reads it at the definition lowering
    /// instantiates: a string or slice's length or data pointer, a slice
    /// cast, a slice from raw parts, or a subslice, whose components owe its
    /// bounds. `None` for a call lowering refuses: an unknown or
    /// uninstantiable function, or the wrong number of arguments.
    fn slice_operation(
        &self,
        name: &str,
        arguments: &[SyntaxTerm],
        typing: &TypingEnvironment<'_>,
    ) -> Option<SurfaceTerm> {
        let definition = self.definitions.functions.get(name)?;
        let definition = self
            .instantiate_click_function_for_call(definition, arguments, typing)
            .ok()?;
        let name = super::generic_instance_source_name(definition.name());
        let native = |term: &SyntaxTerm| Box::new(self.native_surface_term(term.clone(), typing));
        let requires =
            |requirement: &SyntaxProposition, value: SurfaceTerm| SurfaceTerm::Requires {
                requirement: Box::new(self.elaborate_clause(requirement, typing).into_owned()),
                value: Box::new(value),
            };
        Some(match (name, arguments) {
            (crate::surface::RUST_STR_LEN, [slice]) => SurfaceTerm::SliceLength {
                slice: native(slice),
            },
            (crate::surface::RUST_STR_AS_PTR, [slice]) => SurfaceTerm::SliceData {
                slice: native(slice),
            },
            (crate::surface::RUST_STR_AS_BYTES, [slice]) => SurfaceTerm::SliceCast {
                slice: native(slice),
                element: crate::kernel::SliceElement::UInt8,
            },
            (crate::surface::RUST_STR_FROM_UTF8_UNCHECKED, [slice]) => SurfaceTerm::SliceCast {
                slice: native(slice),
                element: crate::kernel::SliceElement::Str,
            },
            (crate::surface::RUST_SLICE_LEN | crate::surface::RUST_SLICE_AS_PTR, [slice]) => {
                let length = name == crate::surface::RUST_SLICE_LEN;
                match slice {
                    // A component of a subslice is the subslice's own
                    // component, owing its bounds.
                    SyntaxTerm::Call {
                        name: inner,
                        arguments: inner_arguments,
                    } if super::generic_instance_source_name(inner)
                        == crate::surface::RUST_SUBSLICE =>
                    {
                        let [slice, start, end] = inner_arguments.as_slice() else {
                            return None;
                        };
                        let (requirement, data, count) = super::subslice_parts(slice, start, end);
                        let component = if length { count } else { data };
                        requires(&requirement, *native(&component))
                    }
                    slice if length => SurfaceTerm::SliceLength {
                        slice: native(slice),
                    },
                    slice => SurfaceTerm::SliceData {
                        slice: native(slice),
                    },
                }
            }
            (crate::surface::RUST_SLICE_FROM_RAW_PARTS, [data, count]) => {
                SurfaceTerm::SliceFromRawParts {
                    data: native(data),
                    count: native(count),
                }
            }
            (crate::surface::RUST_SUBSLICE, [slice, start, end]) => {
                let (requirement, data, count) = super::subslice_parts(slice, start, end);
                requires(
                    &requirement,
                    SurfaceTerm::SliceFromRawParts {
                        data: native(&data),
                        count: native(&count),
                    },
                )
            }
            _ => return None,
        })
    }

    /// The sequence Surface form of a sequence operand, as lowering reads
    /// it: a literal of native elements, a concatenation, or a sequence read
    /// at the entry or at a state, elaborated in that state's scope. Any
    /// other operand stays `Untyped`, so lowering refuses it as before.
    fn sequence_surface_term(
        &self,
        term: SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> SurfaceTerm {
        match term {
            SyntaxTerm::SequenceLiteral(elements) => SurfaceTerm::SequenceLiteral {
                elements: elements
                    .into_iter()
                    .map(|element| self.native_surface_term(element, typing))
                    .collect(),
            },
            SyntaxTerm::SequenceConcat(left, right) => SurfaceTerm::SequenceConcat {
                left: Box::new(self.sequence_surface_term(*left, typing)),
                right: Box::new(self.sequence_surface_term(*right, typing)),
            },
            SyntaxTerm::Old(operand) => {
                let entry = typing.at_entry(&self.point_inputs()).ok();
                let operand = match &entry {
                    Some(entry) => self.sequence_surface_term(*operand, &typing.over(&**entry)),
                    None => self.sequence_surface_term(*operand, typing),
                };
                SurfaceTerm::Old {
                    operand: Box::new(operand),
                }
            }
            SyntaxTerm::At {
                selector,
                expression,
            } => {
                let scope = typing
                    .at_point(&selector, &self.point_inputs())
                    .ok()
                    .flatten();
                let operand = match &scope {
                    Some(scope) => self.sequence_surface_term(*expression, &typing.over(&**scope)),
                    None => self.sequence_surface_term(*expression, typing),
                };
                SurfaceTerm::At {
                    selector,
                    operand: Box::new(operand),
                }
            }
            term => SurfaceTerm::Untyped(term),
        }
    }

    /// A constructor's C-valued field at its field type, as lowering reads
    /// it (`lower_algebraic_program_field`): a literal `0` at a pointer
    /// type is the typed null pointer; an integer constant at an integer
    /// type is that type's value; any other native operand is coerced to an
    /// untyped pointer field's type, widened from another integer type, or
    /// kept. `None` where lowering refuses the field or the operand has no
    /// native form here.
    fn program_field(
        &self,
        argument: &SyntaxTerm,
        field_type: &AlgebraicValueType,
        typing: &TypingEnvironment<'_>,
    ) -> Option<crate::surface::SurfaceProgramField> {
        let (AlgebraicValueType::Program(interface_type)
        | AlgebraicValueType::ObjectPointer(interface_type, _)) = field_type
        else {
            unreachable!("a C-valued field has a program type");
        };
        let interface_type = *interface_type;
        let machine = crate::kernel::MachineIntegerType::from_program_type(interface_type);
        if interface_type.is_pointer()
            && matches!(argument, SyntaxTerm::IntegerLiteral(text) if text == "0")
        {
            return Some(crate::surface::SurfaceProgramField::Value(
                crate::kernel::ProgramValue::typed_pointer(
                    crate::kernel::Address::null(),
                    interface_type,
                ),
            ));
        }
        if matches!(field_type, AlgebraicValueType::Program(_))
            && let Some(ty) = machine
            && let Some(text) = super::integer_constant_spelling(argument)
        {
            return crate::kernel::MachineIntegerConstant::parse_decimal(ty.format(), &text)
                .and_then(|value| ty.constant_value(value))
                .map(crate::surface::SurfaceProgramField::Value);
        }
        let widens = machine.is_some()
            && self
                .infer_unconstrained_call_argument_type(argument, typing)
                .ok()?
                .and_then(|actual| actual.interface_type())
                .is_some_and(|actual| actual.to_kernel_type() != interface_type);
        let term = self.native_operand(argument, typing)?;
        Some(crate::surface::SurfaceProgramField::Native {
            term,
            conversion: if matches!(
                interface_type,
                ProgramType::VoidPointer | ProgramType::Pointer
            ) {
                crate::surface::FieldConversion::Coerce(interface_type)
            } else if widens {
                crate::surface::FieldConversion::Widen(interface_type)
            } else {
                crate::surface::FieldConversion::None
            },
        })
    }

    /// The arms of a typed `match`, each body elaborated by `body` with its
    /// bindings declared at its variant's field types.
    fn surface_match_arms(
        &self,
        arms: Vec<crate::surface::AlgebraicMatchArm>,
        field_types: Vec<Vec<AlgebraicValueType>>,
        typing: &TypingEnvironment<'_>,
        body: impl Fn(&Self, SyntaxTerm, &TypingEnvironment<'_>) -> SurfaceTerm,
    ) -> Vec<crate::surface::SurfaceMatchArm> {
        arms.into_iter()
            .zip(field_types)
            .map(|(arm, fields)| {
                let arm_typing = typing.with_declared_all(arm.bindings.iter().zip(&fields).map(
                    |(binding, field)| {
                        (
                            binding.clone(),
                            crate::surface::generics::click_type_from_algebraic_value_type(field),
                        )
                    },
                ));
                crate::surface::SurfaceMatchArm {
                    body: body(self, arm.body, &arm_typing),
                    variant: arm.variant,
                    bindings: arm.bindings,
                }
            })
            .collect()
    }

    /// The field types each arm of `match scrutinee { arms }` binds, when
    /// lowering reads the match: a scrutinee of a known algebraic type, and
    /// one arm per variant, each binding one name per field. `None` for a
    /// match lowering refuses, or one whose scrutinee's type is not known
    /// here.
    fn match_arm_field_types(
        &self,
        scrutinee: &SyntaxTerm,
        arms: &[crate::surface::AlgebraicMatchArm],
        typing: &TypingEnvironment<'_>,
    ) -> Option<Vec<Vec<AlgebraicValueType>>> {
        // A program value that holds a Rust enum or tuple is matched as
        // the algebraic value it holds, of that value's own type.
        let kernel = match self.enum_program_value_type(scrutinee, typing) {
            Some(enum_type) => enum_type.algebraic_type(),
            None => {
                let ClickType::Algebraic(application) = self
                    .contract_expression_click_type_in_scope(scrutinee, typing, &mut Vec::new())?
                else {
                    return None;
                };
                if application.rigid {
                    return None;
                }
                super::algebraic_kernel_type(self.definitions.functions, &application).ok()?
            }
        };
        let mut seen = std::collections::BTreeSet::new();
        let field_types = arms
            .iter()
            .map(|arm| {
                let schema = kernel
                    .variants
                    .iter()
                    .find(|schema| schema.name == arm.variant)?;
                (seen.insert(arm.variant.clone()) && arm.bindings.len() == schema.fields.len())
                    .then(|| schema.fields.clone())
            })
            .collect::<Option<Vec<_>>>()?;
        (seen.len() == kernel.variants.len()).then_some(field_types)
    }

    /// The definition `name(arguments)` applies, instantiated for its
    /// arguments as lowering instantiates it, when lowering reads the call
    /// as a plain algebraic application: a declared function returning an
    /// algebraic value at this call, not one it specializes, applied to one
    /// argument per parameter. `to_nat`, and any other call, stays `Untyped`.
    fn plain_algebraic_application(
        &self,
        name: &str,
        arguments: &[SyntaxTerm],
        typing: &TypingEnvironment<'_>,
    ) -> Option<ClickFunctionDefinition> {
        if name == "to_nat" {
            return None;
        }
        let definition = self.definitions.functions.get(name)?;
        let definition = self
            .instantiate_click_function_for_call(definition, arguments, typing)
            .ok()?;
        (matches!(lambdas::specialize_call(&definition, arguments), Ok(None))
            && matches!(definition.return_type(), ClickType::Algebraic(_))
            && definition.parameters().len() == arguments.len())
        .then_some(definition)
    }

    /// The algebraic Surface form of an operand of an algebraic comparison:
    /// a constructor whose type and variant lowering resolves, each field
    /// at the kind the type's definition gives it, and every other
    /// construct `Untyped`, which lowering reads as before. A constructor of
    /// a generic type left unapplied, of an unknown variant, or with the
    /// wrong number of fields stays `Untyped`, so lowering refuses it.
    pub(super) fn algebraic_surface_term(
        &self,
        term: SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> SurfaceTerm {
        // A generated binder the clause declares at an algebraic type.
        if let Some(binder) = term.generated_binder()
            && typing.declares(&crate::surface::binders::SurfaceBinder::Generated(binder))
            && let Some(ClickType::Algebraic(algebraic_type)) = typing.algebraic_binding_click_type(
                &crate::surface::binders::SurfaceBinder::Generated(binder),
            )
        {
            return SurfaceTerm::GeneratedAlgebraic {
                binder,
                algebraic_type,
            };
        }
        // A lambda application, or a `let` of a lambda or a `Prop` value,
        // is reduced first, as lowering reduces it.
        match lambdas::reduce_head(&term) {
            Ok(Some(reduced)) => return self.algebraic_surface_term(reduced, typing),
            Ok(None) => {}
            Err(message) => return SurfaceTerm::Refused { message },
        }
        // A program value of an enum type is read as the algebraic value it
        // holds, as lowering decides before reading any other form.
        if let Some(enum_type) = self.enum_program_value_type(&term, typing) {
            return SurfaceTerm::EnumValue {
                enum_type,
                value: Box::new(self.native_surface_term(term, typing)),
            };
        }
        // A program's constructor of a `spec enum` is that constructor
        // applied to its fields, each the program value it names, as
        // lowering reads it.
        if let SyntaxTerm::ProgramExpression(ProgramExpression::EnumConstruct {
            enum_type,
            variant,
            fields,
        }) = &term
            && let Some(algebraic_type) = AlgebraicTypeApplication::of_enum_interface_type(
                InterfaceType::Parameter(*enum_type),
            )
        {
            return self.algebraic_surface_term(
                SyntaxTerm::AlgebraicConstructor {
                    algebraic_type,
                    variant: variant.clone(),
                    arguments: fields
                        .iter()
                        .cloned()
                        .map(SyntaxTerm::ProgramExpression)
                        .collect(),
                },
                typing,
            );
        }
        // A resource field the parser typed as algebraic.
        // A variable the parser resolved carries its binder and type.
        if let SyntaxTerm::AlgebraicVariable {
            name,
            algebraic_type,
            binder_index,
        } = term
        {
            return SurfaceTerm::AlgebraicVariable {
                name,
                algebraic_type,
                binder_index,
            };
        }
        if let SyntaxTerm::ResourceField(access) = &term
            && matches!(access.click_type, Some(ClickType::Algebraic(_)))
        {
            let SyntaxTerm::ResourceField(access) = term else {
                unreachable!("matched above");
            };
            return SurfaceTerm::AlgebraicResourceField { access };
        }
        // A Click binder, or a C-variable spelling of one, whose algebraic
        // type is known here: lowering reads it among the algebraic
        // bindings.
        if let SyntaxTerm::Binding(name)
        | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::BindingName::Named(name),
        )) = &term
            && let Some(ClickType::Algebraic(algebraic_type)) =
                typing.algebraic_binding_click_type(name)
        {
            return SurfaceTerm::AlgebraicName {
                name: name.clone(),
                algebraic_type,
            };
        }
        // A name with no algebraic binding here, other than a generated
        // binder lowering looks up among its values, is refused.
        if let SyntaxTerm::Binding(name)
        | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::BindingName::Named(name),
        )) = &term
            && term.generated_binder().is_none()
        {
            return SurfaceTerm::Refused {
                message: format!("`{name}` is not an algebraic binding in this scope"),
            };
        }
        // A `let` lowering does not reduce first binds an Integer, an
        // algebraic or a native value, as lowering classifies it, for an
        // algebraic body.
        if matches!(term, SyntaxTerm::Let { .. }) && matches!(lambdas::reduce_head(&term), Ok(None))
        {
            let SyntaxTerm::Let {
                name,
                click_type,
                value,
                body,
            } = term
            else {
                unreachable!("matched above");
            };
            return match self.algebraic_let_value(&value, click_type.as_ref(), typing) {
                Some((bound, declared)) => SurfaceTerm::AlgebraicLet {
                    body: Box::new(match declared {
                        Some(declared) => self.algebraic_surface_term(
                            *body,
                            &typing.with_declared(name.clone(), declared),
                        ),
                        None => self.algebraic_surface_term(*body, typing),
                    }),
                    name,
                    value: Box::new(bound),
                },
                None => SurfaceTerm::Untyped(SyntaxTerm::Let {
                    name,
                    click_type,
                    value,
                    body,
                }),
            };
        }
        // A state reference's operand is typed where it is read, in that
        // point's scope, or in this one where the point has none here.
        if let SyntaxTerm::Old(_) = &term {
            let SyntaxTerm::Old(operand) = term else {
                unreachable!("matched above");
            };
            let entry = typing.at_entry(&self.point_inputs()).ok();
            let operand = match &entry {
                Some(entry) => self.algebraic_surface_term(*operand, &typing.over(&**entry)),
                None => self.algebraic_surface_term(*operand, typing),
            };
            return SurfaceTerm::Old {
                operand: Box::new(operand),
            };
        }
        if let SyntaxTerm::At { .. } = &term {
            let SyntaxTerm::At {
                selector,
                expression,
            } = term
            else {
                unreachable!("matched above");
            };
            let scope = typing
                .at_point(&selector, &self.point_inputs())
                .ok()
                .flatten();
            let operand = match &scope {
                Some(scope) => self.algebraic_surface_term(*expression, &typing.over(&**scope)),
                None => self.algebraic_surface_term(*expression, typing),
            };
            return SurfaceTerm::At {
                selector,
                operand: Box::new(operand),
            };
        }
        // `to_nat` of one operand converts an Integer; with any other
        // number of operands it stays `Untyped`, so lowering refuses it.
        if let SyntaxTerm::Call { name, arguments } = &term
            && name == "to_nat"
            && arguments.len() == 1
        {
            let SyntaxTerm::Call { arguments, .. } = term else {
                unreachable!("matched above");
            };
            let [operand] = <[SyntaxTerm; 1]>::try_from(arguments).expect("one argument");
            return SurfaceTerm::ToNat {
                operand: Box::new(self.integer_surface_term(operand, typing)),
            };
        }
        // An application lowering inlines, because it passes a callback or
        // returns a proposition, is its specialized body, an algebraic term.
        if let SyntaxTerm::Call { name, arguments } = &term
            && let Some(body) = self.specialized_application(name, arguments, typing)
        {
            return SurfaceTerm::Specialized {
                body: Box::new(self.algebraic_surface_term(body, typing)),
            };
        }
        // An algebraic conditional: its condition a clause, its branches
        // algebraic terms.
        if let SyntaxTerm::If { .. } = &term {
            let SyntaxTerm::If {
                condition,
                then_branch,
                else_branch,
            } = term
            else {
                unreachable!("matched above");
            };
            return SurfaceTerm::AlgebraicIf {
                condition: Box::new(self.elaborate_clause(&condition, typing).into_owned()),
                then_branch: Box::new(self.algebraic_surface_term(*then_branch, typing)),
                else_branch: Box::new(self.algebraic_surface_term(*else_branch, typing)),
            };
        }
        if let SyntaxTerm::Call { name, arguments } = &term
            && let Some(definition) = self.plain_algebraic_application(name, arguments, typing)
        {
            let SyntaxTerm::Call { arguments, .. } = term else {
                unreachable!("matched above");
            };
            let arguments = self.surface_arguments(&definition, arguments, typing);
            return SurfaceTerm::AlgebraicApply {
                definition: Box::new(definition),
                arguments,
            };
        }
        if let SyntaxTerm::AlgebraicMatch { scrutinee, arms } = &term
            && let Some(field_types) = self.match_arm_field_types(scrutinee, arms, typing)
        {
            let SyntaxTerm::AlgebraicMatch { scrutinee, arms } = term else {
                unreachable!("matched above");
            };
            return SurfaceTerm::AlgebraicMatch {
                arms: self.surface_match_arms(
                    arms,
                    field_types,
                    typing,
                    Self::algebraic_surface_term,
                ),
                scrutinee: Box::new(self.algebraic_surface_term(*scrutinee, typing)),
            };
        }
        let SyntaxTerm::AlgebraicConstructor {
            algebraic_type,
            variant,
            arguments,
        } = &term
        else {
            return SurfaceTerm::Untyped(term);
        };
        let unapplied = algebraic_type.arguments.is_empty()
            && !algebraic_type.rigid
            && self
                .definitions
                .functions
                .algebraic_type_definitions
                .get(&algebraic_type.name)
                .is_some_and(|definition| !definition.type_parameters().is_empty());
        let schema = (!unapplied && !algebraic_type.rigid)
            .then(|| super::algebraic_kernel_type(self.definitions.functions, algebraic_type).ok())
            .flatten()
            .and_then(|kernel| {
                kernel
                    .variants
                    .iter()
                    .find(|schema| schema.name == *variant)
                    .map(|schema| schema.fields.clone())
            })
            .filter(|fields| fields.len() == arguments.len());
        let Some(field_types) = schema else {
            return SurfaceTerm::Untyped(term);
        };
        let SyntaxTerm::AlgebraicConstructor {
            algebraic_type,
            variant,
            arguments,
        } = term
        else {
            unreachable!("matched above");
        };
        // A C-valued field lowering refuses, or reads at a conversion not
        // decided here, leaves the constructor `Untyped`, so lowering
        // reaches it in order as before.
        let program_fields = arguments
            .iter()
            .zip(&field_types)
            .map(|(argument, field_type)| match field_type {
                AlgebraicValueType::Program(_) | AlgebraicValueType::ObjectPointer(..) => {
                    self.program_field(argument, field_type, typing).map(Some)
                }
                _ => Some(None),
            })
            .collect::<Option<Vec<_>>>();
        let Some(program_fields) = program_fields else {
            return SurfaceTerm::Untyped(SyntaxTerm::AlgebraicConstructor {
                algebraic_type,
                variant,
                arguments,
            });
        };
        let fields = arguments
            .into_iter()
            .zip(&field_types)
            .zip(program_fields)
            .map(|((argument, field_type), program_field)| match field_type {
                AlgebraicValueType::Integer => crate::surface::SurfaceField::Integer(
                    self.integer_surface_term(argument, typing),
                ),
                AlgebraicValueType::Algebraic { .. } | AlgebraicValueType::Parameter(_) => {
                    crate::surface::SurfaceField::Algebraic(
                        self.algebraic_surface_term(argument, typing),
                    )
                }
                AlgebraicValueType::Program(_) | AlgebraicValueType::ObjectPointer(..) => {
                    crate::surface::SurfaceField::Program(program_field.expect("elaborated above"))
                }
            })
            .collect();
        SurfaceTerm::AlgebraicConstructor {
            algebraic_type,
            variant,
            fields,
        }
    }

    /// The native Surface form of an operand on its own, as a native
    /// comparison's operand is elaborated: one that is an Integer, an
    /// algebraic value or a sequence has no native form here.
    pub(super) fn native_operand(
        &self,
        operand: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<SurfaceTerm> {
        let not_native = self.contract_expression_is_integer(operand, typing)
            || self.enum_program_value_type(operand, typing).is_some()
            || contract_expression_is_algebraic(
                operand,
                self.definitions.functions,
                typing,
                &mut Vec::new(),
            )
            || self.generic_call_returns_algebraic(operand, typing)
            || contract_expression_is_sequence(operand);
        (!not_native).then(|| self.native_surface_term(operand.clone(), typing))
    }

    /// The C name `name` as an array, with the element type its declaration
    /// gives it.
    fn declared_name_array(&self, name: &str) -> Option<(SurfaceArray, ProgramType)> {
        if name == "result" {
            return None;
        }
        let binding = crate::kernel::BindingName::Named(name.to_owned());
        let element = self
            .declarations
            .declared_pointer_element_type(binding.clone())
            .or_else(|| self.declarations.global_array_element_type(&binding))
            .or_else(|| {
                self.declarations
                    .global_object_type(&binding)
                    .and_then(ProgramType::pointee_type)
            })?;
        Some((SurfaceArray::Name(name.to_owned()), element))
    }

    /// The native Surface form of `left + right`, decided as lowering decides
    /// it, with the same checks in the same order:
    ///
    /// - one lowering reads as a chain of literal additions to a
    ///   non-pointer base stays `Untyped` (an untyped pointer step is
    ///   refused before this, by `native_surface_term`);
    /// - a call result's pointer element width on either side, then a
    ///   pointer element width on the left, then on the right, makes a
    ///   forward pointer step from that side;
    /// - an operand read through a call's copied parameter stays `Untyped`,
    ///   since lowering decides that step from the lowered read;
    /// - anything else is native `Add`.
    ///
    /// A check that fails leaves the term `Untyped`, so lowering reports the
    /// same error.
    fn native_addition(&self, term: SyntaxTerm, typing: &TypingEnvironment<'_>) -> SurfaceTerm {
        let SyntaxTerm::Add(left, right) = &term else {
            unreachable!("native_addition elaborates an addition");
        };
        // The literal chain `base + 1 + 2 + ...` lowering reads iteratively.
        let mut literals = 0;
        let mut base = &term;
        while let SyntaxTerm::Add(inner, literal) = base {
            if !matches!(literal.as_ref(), SyntaxTerm::IntegerLiteral(_)) {
                literals = 0;
                break;
            }
            literals += 1;
            base = inner;
        }
        if literals > 0 {
            // As lowering does: the call width is read only for a base with
            // no pointer element type. A base with neither is a chain of
            // native additions, in source order.
            if self.contract_pointer_element_type(base, typing).is_none()
                && !matches!(self.call_pointer_element_width(base, typing), Ok(Some(_)))
            {
                let mut addends = Vec::with_capacity(literals);
                let mut current = term;
                while let SyntaxTerm::Add(inner, literal) = current {
                    addends.push(*literal);
                    current = *inner;
                }
                addends.reverse();
                return SurfaceTerm::AddChain {
                    base: Box::new(self.native_surface_term(current, typing)),
                    addends: addends
                        .into_iter()
                        .map(|addend| self.native_surface_term(addend, typing))
                        .collect(),
                };
            }
        }
        let step = |pointer: &SyntaxTerm, elements: &SyntaxTerm, element_width| {
            (pointer.clone(), elements.clone(), element_width)
        };
        let chosen = match self.call_pointer_element_width(left, typing) {
            Err(_) => return SurfaceTerm::Untyped(term),
            Ok(Some(width)) => Some(step(left, right, width)),
            Ok(None) => match self.call_pointer_element_width(right, typing) {
                Err(_) => return SurfaceTerm::Untyped(term),
                Ok(Some(width)) => Some(step(right, left, width)),
                Ok(None) => match self.contract_pointer_element_width(left, typing) {
                    Err(_) => return SurfaceTerm::Untyped(term),
                    Ok(Some(width)) => Some(step(left, right, width)),
                    Ok(None) => match self.contract_pointer_element_width(right, typing) {
                        Err(_) => return SurfaceTerm::Untyped(term),
                        Ok(width) => width.map(|width| step(right, left, width)),
                    },
                },
            },
        };
        if let Some((pointer, elements, element_width)) = chosen {
            return SurfaceTerm::PointerStep {
                pointer: Box::new(self.native_surface_term(pointer, typing)),
                elements: Box::new(self.native_surface_term(elements, typing)),
                element_width,
                backward: false,
            };
        }
        let copied_parameter_read = |operand: &SyntaxTerm| {
            let mut operand = operand;
            while let SyntaxTerm::At {
                expression: inner, ..
            }
            | SyntaxTerm::Old(inner)
            | SyntaxTerm::Exact(inner) = operand
            {
                operand = inner;
            }
            region_parameter_read(operand).is_some()
        };
        if copied_parameter_read(left) || copied_parameter_read(right) {
            return SurfaceTerm::Untyped(term);
        }
        let SyntaxTerm::Add(left, right) = term else {
            unreachable!()
        };
        SurfaceTerm::Binary {
            op: ArithmeticOperator::Add,
            kind: ArithmeticKind::Native,
            left: Box::new(self.native_surface_term(*left, typing)),
            right: Box::new(self.native_surface_term(*right, typing)),
        }
    }
}
