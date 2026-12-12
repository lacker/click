//! Elaborating and lowering a written comparison.
//!
//! Elaboration chooses the comparison's kind from both operands
//! (`design/typed-surface.md`); lowering then reads the kind and lowers each
//! operand the way the kind says, without inspecting the operands again.
use super::*;
use crate::surface::typed_surface::RangeElementWidth;

/// Lowering's refusal of a cast to `uint8 *` of an operand that is no
/// scalar object pointer.
const BYTE_VIEW_OF_NO_SCALAR_POINTER: &str =
    "native byte-view cast expects a scalar object pointer operand";

/// Lowering's refusal of an algebraic value read as a C value.
const ALGEBRAIC_AS_NATIVE: &str =
    "an algebraic value is valid only as a comparison operand or match scrutinee";

/// Lowering's refusal of a sequence value where a C value is expected.
const NATIVE_SEQUENCE_VALUE: &str = "a sequence value is only valid as an operand of `==` or `!=`";

/// Lowering's refusal of `value` read as a C value, where `value` is an
/// algebraic or a sequence value it refuses whatever the scope.
fn native_value_refusal(value: &SyntaxTerm) -> Option<&'static str> {
    if algebraic_value(value) {
        return Some(ALGEBRAIC_AS_NATIVE);
    }
    matches!(
        value,
        SyntaxTerm::SequenceLiteral(_) | SyntaxTerm::SequenceConcat(_, _)
    )
    .then_some(NATIVE_SEQUENCE_VALUE)
}

/// The C type a native term states for its value, where its form records
/// one: a typed name, read, or region value, through `old`, `at` and
/// `exact`. `None` for a form that states none.
fn stated_program_type(term: &SurfaceTerm) -> Option<ProgramType> {
    match term {
        SurfaceTerm::Name {
            ty: LeafType::Program(ty),
            ..
        } => Some(*ty),
        SurfaceTerm::RegionResult { ty, .. }
        | SurfaceTerm::RegionParameter { ty, .. }
        | SurfaceTerm::ProgramBinding { ty, .. }
        | SurfaceTerm::RegionResultField { value_type: ty, .. }
        | SurfaceTerm::Read { value_type: ty, .. }
        | SurfaceTerm::Dereference { value_type: ty, .. } => Some(*ty),
        SurfaceTerm::Program {
            expression: ProgramExpression::TypedLoad { value_type, .. },
        }
        | SurfaceTerm::Field {
            read: ProgramExpression::TypedLoad { value_type, .. },
        } => Some(*value_type),
        SurfaceTerm::Old { operand }
        | SurfaceTerm::At { operand, .. }
        | SurfaceTerm::Exact { operand, .. } => stated_program_type(operand),
        _ => None,
    }
}

/// A form no checked clause reaches with a type elaboration cannot find,
/// refused as the internal error it would be.
fn unelaborated(form: &str) -> SurfaceTerm {
    SurfaceTerm::Refused {
        message: crate::surface::typed_surface::unelaborated_message(form),
    }
}

/// Whether `region` names a volatile read's event, whose `.result` the
/// execution records apart from any local.
fn reads_volatile_event(region: &crate::surface::CodeRegionRef) -> bool {
    volatile_read_event(region).is_some()
}

/// The region and event number `region` names when it names a volatile
/// read's event.
fn volatile_read_event(
    region: &crate::surface::CodeRegionRef,
) -> Option<(&[crate::surface::SourcePathStep], usize)> {
    let crate::surface::CodeRegionRef::Path(steps) = region else {
        return None;
    };
    match steps.split_last()? {
        (crate::surface::SourcePathStep::ReadEvent(event), parent) => Some((parent, *event)),
        _ => None,
    }
}

/// The operand `term` reads at the function's entry, under `old` or an
/// `at` of the entry, or `term` itself: lowering reads it there as it
/// would here, so it refuses the same operand.
fn at_entry_operand(term: &SyntaxTerm) -> &SyntaxTerm {
    match term {
        SyntaxTerm::Old(inner)
        | SyntaxTerm::At {
            selector:
                crate::surface::ProgramPointSelector::ProgramPoint(crate::surface::ProgramPointRef {
                    region: crate::surface::CodeRegionRef::Function,
                    kind: crate::surface::ProgramPointKind::Entry,
                }),
            expression: inner,
        } => at_entry_operand(inner),
        term => term,
    }
}

/// Whether `term` is an algebraic constructor or variable, read now or at
/// entry: a term native lowering refuses with `ALGEBRAIC_AS_NATIVE`.
fn algebraic_value(term: &SyntaxTerm) -> bool {
    match term {
        SyntaxTerm::Old(operand) => algebraic_value(operand),
        SyntaxTerm::AlgebraicConstructor { .. } | SyntaxTerm::AlgebraicVariable { .. } => true,
        _ => false,
    }
}

impl Elaborator<'_> {
    /// Elaborate a proposition to Surface in the lowering context it is
    /// lowered in: its connectives, and each construct under them by
    /// `elaborate_leaf`. Connectives do not change the context, so each
    /// construct is elaborated in the context lowering would use for it.
    pub(super) fn elaborate_proposition(
        &self,
        proposition: &SyntaxProposition,
        typing: &TypingEnvironment<'_>,
    ) -> SurfaceProposition {
        crate::surface::elaborate_connectives(proposition, &mut |leaf| {
            self.elaborate_leaf(leaf, typing)
        })
    }

    /// The Surface form of a construct under a proposition's connectives:
    /// a comparison with its kind, a binder form with its body elaborated
    /// where the binder is in scope, and each other construct with its
    /// operands typed. One elaboration refuses becomes `Refused` with the
    /// reason, which lowering reports where it reaches the construct.
    fn elaborate_leaf(
        &self,
        leaf: &SyntaxProposition,
        typing: &TypingEnvironment<'_>,
    ) -> SurfaceProposition {
        let unelaborated = |form: &str| SurfaceProposition::Refused {
            message: crate::surface::typed_surface::unelaborated_message(form),
        };
        match leaf {
            SyntaxProposition::And(..)
            | SyntaxProposition::Or(..)
            | SyntaxProposition::Implies(..)
            | SyntaxProposition::Not(_) => {
                unreachable!("connectives are elaborated by `elaborate_connectives`")
            }
            SyntaxProposition::ForAll { .. }
            | SyntaxProposition::Exists { .. }
            | SyntaxProposition::RangeAll { .. }
            | SyntaxProposition::RangeAny { .. } => self
                .elaborate_binder(leaf, typing)
                .expect("a binder form elaborates"),
            // The body is elaborated where it is read, in that point's scope
            // with the clause's binders, or in this one where the point has
            // none here.
            SyntaxProposition::At {
                selector,
                proposition,
            } => {
                let scope = typing
                    .at_point(selector, &self.point_inputs())
                    .ok()
                    .flatten();
                let body = match &scope {
                    Some(scope) => self.elaborate_clause(proposition, &typing.over(&**scope)),
                    None => self.elaborate_clause(proposition, typing),
                };
                SurfaceProposition::At {
                    selector: selector.clone(),
                    body: Box::new(body),
                }
            }
            SyntaxProposition::Comparison {
                left,
                operator,
                right,
            } => match self.elaborate_comparison(left, *operator, right, typing) {
                Ok(comparison) => comparison,
                Err(message) => SurfaceProposition::Refused { message },
            },
            SyntaxProposition::Value(expression) => self
                .elaborate_proposition_value(expression, typing)
                .unwrap_or_else(|| unelaborated("proposition value")),
            SyntaxProposition::Defined { expression } => {
                // `defined(e)` claims `e`'s root operation reaches a value.
                // An Integer operation always does, so the claim says
                // nothing.
                if self.contract_expression_is_integer(expression, typing) {
                    SurfaceProposition::Refused {
                        message: format!(
                            "`defined` of the Integer expression `{}` states nothing: an Integer operation is always defined; `defined` applies to a C operation",
                            crate::surface::diagnostics::describe_contract_expression(expression)
                        ),
                    }
                } else if let Some(operand) = self.native_operand(expression, typing) {
                    SurfaceProposition::Defined { operand }
                } else if algebraic_value(expression) {
                    // Lowering reads the operand as a C value, which an
                    // algebraic value, now or at entry, is not.
                    SurfaceProposition::Refused {
                        message: ALGEBRAIC_AS_NATIVE.to_string(),
                    }
                } else {
                    // Nor is the result of a function that returns none,
                    // now or at entry.
                    match self.refusal_as_c_value(at_entry_operand(expression), typing) {
                        Some(message) => SurfaceProposition::Refused { message },
                        None => unelaborated("`defined` operand"),
                    }
                }
            }
            SyntaxProposition::FloatClassification {
                expression,
                classification,
            } => match self.native_operand(expression, typing) {
                // A C function's contract is checked against its C types
                // only here: a classification of an operand of another
                // type is refused as the checker refuses one in a theorem.
                Some(operand)
                    if let Some(actual) = stated_program_type(&operand)
                        && !matches!(actual, ProgramType::Float32 | ProgramType::Float64) =>
                {
                    SurfaceProposition::Refused {
                        message: format!(
                            "float classification expects a float expression, got {}",
                            crate::kernel::program_type_spelling(actual)
                        ),
                    }
                }
                Some(operand) => SurfaceProposition::FloatClassification {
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
                },
                None => unelaborated("classified operand"),
            },
            SyntaxProposition::PredicateCall { name, arguments } => self
                .predicate_call(name, arguments, typing)
                .unwrap_or_else(|| unelaborated("predicate call")),
            SyntaxProposition::Loadable { segment } => {
                let segment = self.typed_segment(segment, typing);
                match self.range_element_width(&segment, typing) {
                    Ok(element_width) => SurfaceProposition::Loadable {
                        segment: Box::new(segment),
                        element_width,
                    },
                    Err(message) => SurfaceProposition::Refused { message },
                }
            }
            SyntaxProposition::Separate { left, right } => {
                match self.surface_resource_pair(left, right, typing) {
                    Ok(Some((left, right))) => SurfaceProposition::Separate { left, right },
                    Err(message) => SurfaceProposition::Refused { message },
                    Ok(None) => unelaborated("resource"),
                }
            }
            SyntaxProposition::Contains { parent, child } => {
                match self.surface_resource_pair(parent, child, typing) {
                    Ok(Some((parent, child))) => SurfaceProposition::Contains { parent, child },
                    Err(message) => SurfaceProposition::Refused { message },
                    Ok(None) => unelaborated("resource"),
                }
            }
            SyntaxProposition::ResourceViewable { resource } => {
                match self.surface_resource(resource, typing) {
                    Some(resource) => SurfaceProposition::ResourceViewable { resource },
                    None => match self.surface_resource_refusal(resource, typing) {
                        Some(message) => SurfaceProposition::Refused { message },
                        None => unelaborated("resource"),
                    },
                }
            }
            SyntaxProposition::IsA { class, pointer } => match self.native_operand(pointer, typing)
            {
                Some(pointer) => SurfaceProposition::IsA {
                    class: class.clone(),
                    pointer,
                },
                None => unelaborated("`is_a` pointer"),
            },
        }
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
    /// `None` for every other value, which the clause refuses.
    fn elaborate_proposition_value(
        &self,
        expression: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<SurfaceProposition> {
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
                return Some(self.elaborate_clause(proposition, typing));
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
    /// `name` at its algebraic type. `None` for one whose type is not known
    /// here.
    fn elaborate_let_value(
        &self,
        name: &crate::surface::binders::SurfaceBinder,
        click_type: Option<&ClickType>,
        value: &SyntaxTerm,
        body: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<SurfaceProposition> {
        let kind = self.contract_let_kind(click_type, value, typing)?;
        if kind == ContractLetKind::Proposition {
            let substituted = substitute_contract_expression(
                body,
                &BTreeMap::from([(name.clone(), value.clone())]),
            )
            .ok()?;
            return self.elaborate_proposition_value(&substituted, typing);
        }
        let (bound, declared) = match kind {
            ContractLetKind::Integer => (
                crate::surface::SurfaceLetValue::Integer(
                    self.integer_surface_term(value.clone(), typing),
                ),
                ClickType::Integer,
            ),
            ContractLetKind::Algebraic(declared) => (
                crate::surface::SurfaceLetValue::Algebraic(
                    self.algebraic_surface_term(value.clone(), typing),
                ),
                declared,
            ),
            ContractLetKind::Native(declared) => {
                // Lowering lowers the value as a C value, which refuses a
                // sequence value.
                if let Some(message) = native_value_refusal(value) {
                    return Some(SurfaceProposition::Refused {
                        message: message.to_string(),
                    });
                }
                let declared = declared?;
                (
                    crate::surface::SurfaceLetValue::Native {
                        term: self.native_operand(value, typing)?,
                        click_type: click_type.cloned(),
                    },
                    declared,
                )
            }
            ContractLetKind::Proposition => unreachable!("handled above"),
        };
        let body =
            self.elaborate_proposition_value(body, &typing.with_declared(name.clone(), declared))?;
        Some(SurfaceProposition::Let {
            name: name.clone(),
            value: bound,
            body: Box::new(body),
        })
    }

    /// How a `let name = value` binds its value, as lowering reads it: a
    /// `Prop` value is substituted; an Integer, algebraic or native value is
    /// bound at its type. `None` for a non-native value whose type is not
    /// known here.
    pub(super) fn contract_let_kind(
        &self,
        click_type: Option<&ClickType>,
        value: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<ContractLetKind> {
        if click_type == Some(&ClickType::Proposition)
            || self.contract_expression_click_type_in_scope(value, typing, &mut Vec::new())
                == Some(ClickType::Proposition)
        {
            return Some(ContractLetKind::Proposition);
        }
        if click_type == Some(&ClickType::Integer)
            || (click_type.is_none() && self.contract_expression_is_integer(value, typing))
        {
            return Some(ContractLetKind::Integer);
        }
        if matches!(click_type, Some(ClickType::Algebraic(_)))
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
            return Some(ContractLetKind::Algebraic(declared));
        }
        Some(ContractLetKind::Native(click_type.cloned().or_else(|| {
            self.contract_expression_click_type_in_scope(value, typing, &mut Vec::new())
        })))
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
    ) -> Result<SurfaceProposition, String> {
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
            || self.generic_call_returns_algebraic(right, typing)
            || self.region_view_read_is_algebraic(left)
            || self.region_view_read_is_algebraic(right);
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
    /// its operands' lowerings; a comparison by its elaborated kind; and
    /// each other construct by its Surface form. Iterative, so a long chain
    /// needs no deep stack.
    pub(super) fn lower_surface_proposition(
        &mut self,
        proposition: &SurfaceProposition,
        environment: &SpecElaborationContext,
    ) -> Result<SpecProposition, String> {
        enum Frame<'p> {
            Visit(&'p SurfaceProposition),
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
            // One visit per node: a connective or an elaborated construct.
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
                // Elaboration refused the clause: report its reason.
                SurfaceProposition::Refused { message } => return Err(message.clone()),
                SurfaceProposition::Truth(value) => lowered.push(SpecProposition::Truth(*value)),
                // Binds a `let` claimed as a
                // proposition: the name holds the lowered value in the body.
                SurfaceProposition::Let { name, value, body } => {
                    let body_environment = self.let_body_environment(name, value, environment)?;
                    lowered.push(self.lower_surface_proposition(body, &body_environment)?);
                }
                // Checks definedness: the operand is
                // lowered in a context that checks its operations.
                SurfaceProposition::Defined { operand } => {
                    let mut checked_environment = environment.clone();
                    checked_environment.checking_definedness = true;
                    lowered.push(SpecProposition::OperationDefined(
                        self.lower_surface_native(operand, &checked_environment)?,
                    ));
                }
                // Applies a contract predicate.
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
                        arguments.push(match value {
                            crate::surface::SurfaceArgument::Native(term) => {
                                crate::kernel::SpecPredicateArgument::Value(
                                    self.lower_surface_native(term, environment)?,
                                )
                            }
                            crate::surface::SurfaceArgument::Algebraic(term) => {
                                crate::kernel::SpecPredicateArgument::Algebraic(
                                    self.lower_surface_algebraic(term, environment)?,
                                )
                            }
                            _ => return Err("invalid contract value argument".into()),
                        });
                    }
                    lowered.push(SpecProposition::Predicate {
                        resource_state_dependent: false,
                        resource_snapshot: None,
                        name: predicate.clone(),
                        arguments,
                    })
                }
                // Applies a user predicate whose
                // parameters are C values.
                SurfaceProposition::UserPredicate {
                    definition,
                    arguments,
                } => lowered.push(self.lower_user_predicate(definition, arguments, environment)?),
                // Inlines a predicate with an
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
                // Reads a segment's loadability, in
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
                    let start = self
                        .lower_program_expression_to_spec(&segment.start, &segment_environment)?;
                    let end =
                        self.lower_program_expression_to_spec(&segment.end, &segment_environment)?;
                    lowered.push(SpecProposition::MemoryLoadable {
                        point: segment_environment.current_point.clone(),
                        base,
                        start,
                        end,
                        element_width: self.segment_width(
                            segment,
                            *element_width,
                            &segment_environment,
                        )?,
                    })
                }
                // Reads a termination atom.
                SurfaceProposition::TerminationAtom { predicate } => {
                    lowered.push(SpecProposition::Predicate {
                        name: predicate.clone(),
                        arguments: vec![],
                        resource_state_dependent: false,
                        resource_snapshot: None,
                    })
                }
                // Reads the built-in predicates.
                SurfaceProposition::MutexHeld { mutex } => {
                    lowered.push(SpecProposition::MutexHeld(Box::new(
                        self.lower_surface_native(mutex, environment)?,
                    )))
                }
                SurfaceProposition::LittleEndian => lowered.push(SpecProposition::Predicate {
                    resource_state_dependent: false,
                    resource_snapshot: None,
                    name: crate::kernel::LITTLE_ENDIAN_PREDICATE_NAME.into(),
                    arguments: vec![],
                }),
                SurfaceProposition::SameAllocation { left, right } => {
                    lowered.push(SpecProposition::Predicate {
                        resource_state_dependent: false,
                        resource_snapshot: None,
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
                // Reads resource propositions.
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
                // Classifies a float.
                SurfaceProposition::FloatClassification {
                    operand,
                    classification,
                } => lowered.push(SpecProposition::FloatClassification {
                    expression: self.lower_surface_native(operand, environment)?,
                    classification: *classification,
                }),
                // States the type evidence about the
                // pointer, as a typed call's domain records it.
                SurfaceProposition::IsA { class, pointer } => {
                    lowered.push(SpecProposition::Predicate {
                        name: crate::kernel::object_type_predicate_name(class),
                        arguments: vec![crate::kernel::SpecPredicateArgument::Value(
                            self.lower_surface_native(pointer, environment)?,
                        )],
                        resource_state_dependent: false,
                        resource_snapshot: None,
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
                SurfaceProposition::Quantified {
                    quantifier,
                    name,
                    display_name,
                    click_type,
                    body,
                } => {
                    lowered.push(self.lower_surface_quantifier(
                        *quantifier,
                        name,
                        display_name,
                        click_type,
                        body,
                        environment,
                    )?);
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
                } => {
                    let start = self.lower_surface_native(start, environment)?;
                    let end = self.lower_surface_native(end, environment)?;
                    lowered.push(self.lower_range_binder(
                        *quantifier == crate::surface::typed_surface::Quantifier::All,
                        item,
                        *item_type == ProgramType::UInt64,
                        start,
                        end,
                        body,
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

    /// Lower a native Surface term. A native operation is lowered to the
    /// operator's Spec node over its operands' lowerings. Nothing before
    /// those arms applies to these operators: they are never pointer
    /// arithmetic, never refused as untyped pointer access, and never a
    /// region read.
    /// Hands back the binder level.
    pub(super) fn lower_surface_native(
        &mut self,
        term: &SurfaceTerm,
        environment: &SpecElaborationContext,
    ) -> Result<SpecExpression, String> {
        self.binder_scope(|lowerer| lowerer.lower_surface_native_at_level(term, environment))
    }

    fn lower_surface_native_at_level(
        &mut self,
        term: &SurfaceTerm,
        environment: &SpecElaborationContext,
    ) -> Result<SpecExpression, String> {
        use ArithmeticOperator as Op;
        match term {
            // Elaboration refused the term: report its reason.
            SurfaceTerm::Refused { message } => Err(message.clone()),
            SurfaceTerm::Unbound { name } => Err(format!("unbound variable `{name}`")),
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
            // Reads a resolved member offset or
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
            // Reads `base[index]` of an array field:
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
            // Reads a multidimensional access whose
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
            // Reaches a native conditional: its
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
            // Reaches an inlined application: its
            // specialized body.
            SurfaceTerm::Specialized { body } => self.lower_surface_native(body, environment),
            // Reads a slice operation.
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
            SurfaceTerm::PointerWithAddress { pointer, address } => {
                Ok(SpecExpression::PointerWithAddress {
                    pointer: Box::new(self.lower_surface_native(pointer, environment)?),
                    address: Box::new(self.lower_surface_native(address, environment)?),
                })
            }
            SurfaceTerm::Requires { requirement, value } => Ok(SpecExpression::Requires {
                requirement: Box::new(self.lower_surface_proposition(requirement, environment)?),
                value: Box::new(self.lower_surface_native(value, environment)?),
            }),
            // Builds a literal chain: the base, then
            // each addend in source order, iteratively.
            SurfaceTerm::AddChain { base, addends } => {
                let mut lowered = self.lower_surface_native(base, environment)?;
                for addend in addends {
                    let addend = self.lower_surface_native(addend, environment)?;
                    lowered = SpecExpression::Add(Box::new(lowered), Box::new(addend));
                }
                Ok(lowered)
            }
            // Reaches a native `match`: each arm is
            // lowered with its bindings bound to the variant's fields. A
            // constructor scrutinee keeps the match as written; checking
            // selects its arm.
            SurfaceTerm::NativeMatch {
                scrutinee, arms, ..
            } => {
                let scrutinee = self.lower_surface_algebraic(scrutinee, environment)?;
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
                Ok(SpecExpression::AlgebraicMatch {
                    scrutinee: Box::new(scrutinee),
                    arms: lowered_arms,
                })
            }
            // Reads a typed read the front end built.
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
            // Reads through a typed load.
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
                        crate::kernel::int32(OldMachineTerm::constant(value as u32))
                    }
                    ProgramType::Int64 => ProgramValue::int64_literal(value as i64),
                    _ => return Ok(SpecExpression::uint64_literal(value)),
                }))
            }
            // A C variable is resolved at the program point.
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
            // Reaches a C-valued fold: its endpoints,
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
            // Applies a C-valued function: its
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
            // Converts an Integer to a machine
            // integer.
            SurfaceTerm::ToMachine {
                operand,
                destination,
            } => Ok(SpecExpression::IntegerToMachine {
                value: Box::new(self.lower_surface_integer(operand, environment)?),
                destination: *destination,
            }),
            // Reads a field: the read the front end
            // resolved.
            SurfaceTerm::Field { read } => self.lower_program_expression_to_spec(read, environment),
            // Binds a native `let`.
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
                crate::surface::SurfaceLetValue::Integer(value) => {
                    let value = self.lower_surface_integer(value, environment)?;
                    let mut body_environment = environment.clone();
                    body_environment.values.remove(name);
                    body_environment.algebraic_values.remove(name);
                    body_environment.array_refs.remove(name);
                    body_environment.integer_values.insert(name.clone(), value);
                    self.lower_surface_native(body, &body_environment)
                }
            },
            // Casts a native operand.
            SurfaceTerm::Cast {
                operand,
                target_type,
                integer_mode,
            } => Ok(super::cast_to_spec(
                self.lower_surface_native(operand, environment)?,
                *target_type,
                *integer_mode,
            )),
            // Counts a population.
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
            // Reads a region's recorded result.
            SurfaceTerm::RegionResult { region, .. } => {
                let retained_states = self
                    .retained_states
                    .ok_or("`.result` names a region of a function body being executed")?;
                Ok(SpecExpression::value(
                    retained_states
                        .region_result_value_at(region, environment.call_result_point.as_ref())?,
                ))
            }
            // Reads a region's by-value parameter.
            SurfaceTerm::RegionParameter { region, name, .. } => {
                self.lower_region_parameter_object(region, name, environment)
            }
            // Reads a field through a region's record
            // result: the typed load through its recorded address, at the
            // producer's exit for an aggregate result.
            SurfaceTerm::RegionResultField {
                region,
                offset_bytes,
                value_type,
                through_pointer,
            } => {
                let retained_states = self
                    .retained_states
                    .ok_or("aggregate result requires a function execution")?;
                let (expression, exit) = region_result_field_load(
                    retained_states,
                    region,
                    *offset_bytes,
                    *value_type,
                    *through_pointer,
                )?;
                let read = SurfaceTerm::Program { expression };
                match exit {
                    None => self.lower_surface_native(&read, environment),
                    Some(selector) => self.lower_surface_native_at(&selector, &read, environment),
                }
            }
            // Reads a region's recorded allocation.
            SurfaceTerm::RegionAllocation { region, .. } => {
                let retained_states = self
                    .retained_states
                    .ok_or("`.allocation` requires a function execution")?;
                Ok(SpecExpression::value(
                    retained_states.region_allocation(region)?,
                ))
            }
            // Reads a C name the program binds.
            SurfaceTerm::ProgramBinding { name, .. } => {
                self.lower_program_binding_to_spec(name, environment)
            }
            // Reads a resource's scalar field.
            SurfaceTerm::ResourceField { access } => {
                self.lower_native_resource_field(access, environment)
            }
            // Reads an address: the operand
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
            // Reads a resolved C expression.
            SurfaceTerm::Program { expression } => {
                self.lower_program_expression_to_spec(expression, environment)
            }
            // Reads `array[index]`: the element at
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
            // Builds a pointer step: `p - k` moves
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
            // Reads `-n` of a literal `n` that an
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

    /// Lower an elaborated range fold: the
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
            SpecIntegerExpression::Term(
                crate::kernel::IntegerTerm::var(accumulator_variable).into(),
            ),
        );
        let index = match index {
            RangeFoldIndex::Integer => {
                body_environment.integer_values.insert(
                    item.clone(),
                    SpecIntegerExpression::Term(
                        crate::kernel::IntegerTerm::var(item_variable).into(),
                    ),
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
                        crate::kernel::int32(item_term)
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
            names: SurfaceBinder::fold_names(accumulator, item),
        })
    }

    /// Lower an Integer Surface term. Integer arithmetic costs one unit of
    /// integer work,
    /// then the operands, combined over Integer terms when both are terms.
    /// Hands back the binder level.
    pub(super) fn lower_surface_integer(
        &mut self,
        term: &SurfaceTerm,
        environment: &SpecElaborationContext,
    ) -> Result<crate::kernel::SpecIntegerExpression, String> {
        self.binder_scope(|lowerer| lowerer.lower_surface_integer_at_level(term, environment))
    }

    fn lower_surface_integer_at_level(
        &mut self,
        term: &SurfaceTerm,
        environment: &SpecElaborationContext,
    ) -> Result<crate::kernel::SpecIntegerExpression, String> {
        use crate::kernel::SpecIntegerExpression;
        match term {
            // Elaboration refused the term: report its reason.
            SurfaceTerm::Refused { message } => Err(message.clone()),
            // An Integer position reports a name it cannot read as lowering
            // reports any term that is no Integer.
            SurfaceTerm::Unbound { .. } => {
                Err("expected a specification-side Integer expression".into())
            }
            // Reaches a state reference: one unit of
            // integer work, then the operand in that point's context.
            // Reaches `to_integer`: one unit of
            // integer work, then the operand as an Integer or as the machine
            // integer it reads.
            // Reaches a truncating division: one unit
            // of integer work, then its Integer operands.
            // Reaches an application: one unit of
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
            // Reaches an Integer `let`: one unit of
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
                    crate::surface::SurfaceLetValue::Algebraic(value) => {
                        let value = self.lower_surface_algebraic(value, environment)?;
                        body_environment.integer_values.remove(name);
                        body_environment.values.remove(name);
                        body_environment.array_refs.remove(name);
                        body_environment
                            .algebraic_values
                            .insert(name.clone(), value);
                    }
                }
                self.lower_surface_integer(body, &body_environment)
            }
            // Reaches an Integer `match`: one unit of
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
            // Reaches an Integer conditional: one unit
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
            // Reaches an Integer context: one unit
            // of integer work, then its operand.
            SurfaceTerm::IntegerContext { operand } => {
                check_integer_lowering_work(1)?;
                self.lower_surface_integer(operand, environment)
            }
            // Reaches an inlined application: one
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
            // Converts a natural number: its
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
            // Reaches a literal: one unit of integer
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
            // Reads a written binder: one unit of
            // integer work, then the Integer binding or the same refusal.
            // Folds over a range, at the index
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
            // Reads an Integer resource field: one
            // unit of integer work, then the field.
            SurfaceTerm::ResourceField { access }
                if access.click_type == Some(ClickType::Integer) =>
            {
                check_integer_lowering_work(1)?;
                self.integer_resource_field_to_spec(access, environment)
            }
            // Reads a generated Integer binder.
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
            | SurfaceTerm::RegionParameter { .. }
            | SurfaceTerm::RegionAllocation { .. }
            | SurfaceTerm::RegionResultField { .. }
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
            | SurfaceTerm::PointerWithAddress { .. }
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
                // Reads `-n` of a literal `n`: the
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
                            vec![term.into_shared()],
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
    /// lowering builds one, its fields at their kinds.
    /// Hands back the binder level.
    pub(super) fn lower_surface_algebraic(
        &mut self,
        term: &SurfaceTerm,
        environment: &SpecElaborationContext,
    ) -> Result<SpecAlgebraicExpression, String> {
        self.binder_scope(|lowerer| lowerer.lower_surface_algebraic_at_level(term, environment))
    }

    fn lower_surface_algebraic_at_level(
        &mut self,
        term: &SurfaceTerm,
        environment: &SpecElaborationContext,
    ) -> Result<SpecAlgebraicExpression, String> {
        // Elaboration refused the term: report its reason.
        if let SurfaceTerm::Refused { message } = term {
            return Err(message.clone());
        }
        if let SurfaceTerm::Unbound { name } = term {
            return Err(format!("unbound variable `{name}`"));
        }
        // Reads an enum program value.
        if let SurfaceTerm::EnumValue { enum_type, value } = term {
            return Ok(SpecAlgebraicExpression {
                algebraic_type: enum_type.algebraic_type(),
                node: SpecAlgebraicExpressionNode::ProgramValue(Box::new(
                    self.lower_surface_native(value, environment)?,
                )),
            });
        }
        // Reaches an algebraic conditional: its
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
        // Reads an algebraic value at the function's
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
        // Reads an algebraic resource field.
        if let SurfaceTerm::AlgebraicResourceField { access } = term {
            return self.lower_algebraic_resource_field(access, environment);
        }
        // Reaches an inlined application: its
        // specialized body.
        if let SurfaceTerm::Specialized { body } = term {
            return self.lower_surface_algebraic(body, environment);
        }
        // Converts an Integer to a natural number.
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
        // Reaches an algebraic `let`: the value
        // bound for the body.
        if let SurfaceTerm::AlgebraicLet { name, value, body } = term {
            let body_environment = self.let_body_environment(name, value, environment)?;
            return self.lower_surface_algebraic(body, &body_environment);
        }
        // Reads a name among the algebraic bindings.
        // Reads a generated algebraic binder.
        if let SurfaceTerm::GeneratedAlgebraic { binder, .. } = term {
            return environment
                .algebraic_values
                .get(binder)
                .cloned()
                .ok_or_else(|| format!("unbound specification binder `{binder}`"));
        }
        // Reads a resolved algebraic variable.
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
        // Applies a function returning an algebraic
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
        // Reaches an algebraic `match`: the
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
            unreachable!("an algebraic operand elaborates to an algebraic form: {term:?}");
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
                // Reads a C-valued field at its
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
    /// Hands back the binder level.
    pub(super) fn lower_surface_array_ref(
        &mut self,
        array: &crate::surface::SurfaceArrayRef,
        environment: &SpecElaborationContext,
    ) -> Result<crate::surface::SpecArrayRef, String> {
        self.binder_scope(|lowerer| lowerer.lower_surface_array_ref_at_level(array, environment))
    }

    fn lower_surface_array_ref_at_level(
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

    /// Lower an elaborated resource subject.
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
            R::Shadowed { depth, name } => Ok(SpecResource::Value(Resource::Instance(
                self.shadowed_resource(*depth, name)?.clone(),
            ))),
            R::Instance { name, identity, at } => {
                self.lower_resource_instance(name, *identity, at.as_ref(), environment)
            }
            R::Footprint(region) => self.lower_resource_footprint(region),
            R::ParameterObject { region, name } => {
                self.lower_region_parameter_memory(region, name, environment)
            }
            // A parameter an application binds is the resource its
            // argument names; an unbound one is the theorem's own.
            R::Parameter { name, index } => Ok(SpecResource::Value(
                match environment.resource_values.get(name) {
                    Some(resource) => resource.clone(),
                    None => {
                        crate::kernel::Resource::Parameter(crate::kernel::Variable(*index as u64))
                    }
                },
            )),
            R::Captured { value } => Ok(SpecResource::Value(value.clone())),
            // Reads a contract segment, in the state
            // it names, at the width elaboration gave it.
            R::Memory {
                segment,
                element_width,
            } => {
                let environment = self.spec_segment_environment(segment, environment)?;
                Ok(SpecResource::Memory {
                    base: self.lower_contract_segment_base_to_spec(&segment.base, &environment)?,
                    start: self.lower_program_expression_to_spec(&segment.start, &environment)?,
                    end: self.lower_program_expression_to_spec(&segment.end, &environment)?,
                    element_width: self.segment_width(segment, *element_width, &environment)?,
                })
            }
            R::SavedMemory {
                base,
                start,
                end,
                element_width,
            } => {
                let base = self.lower_surface_native(base, environment)?;
                // Reads a saved range's width: from
                // the pointer type a loaded base records.
                let element_width = match element_width {
                    RangeElementWidth::Declared(width) => *width,
                    RangeElementWidth::OfBase => match &base {
                        SpecExpression::MemoryLoad { value_type, .. }
                        | SpecExpression::AggregateFieldValue { value_type, .. } => {
                            match value_type {
                                ProgramType::UInt8Pointer => Some(1),
                                ProgramType::UInt32Pointer => Some(4),
                                _ => None,
                            }
                        }
                        _ => None,
                    }
                    .ok_or("saved memory base must be a pointer with a known element width")?,
                };
                let start = self.lower_surface_native(start, environment)?;
                let end = match end {
                    Some(end) => Some(self.lower_surface_native(end, environment)?),
                    None => None,
                };
                Ok(super::saved_memory_resource(
                    base,
                    start,
                    end,
                    element_width,
                ))
            }
            R::Declared {
                kind,
                name,
                arguments,
                whole_iterated,
            } => {
                if *whole_iterated {
                    let projection = self
                        .spec_definitions
                        .resources
                        .and_then(|resources| resources.iterated_projections.get(name))
                        .ok_or_else(|| {
                            format!("`{name}` has no guarded iterated ownership clause")
                        })?
                        .clone();
                    if projection.parameters.len() != arguments.len() {
                        return Err(format!(
                            "`{name}` expects {} arguments",
                            projection.parameters.len()
                        ));
                    }
                    let arguments = arguments
                        .iter()
                        .map(|argument| self.lower_surface_native(argument, environment))
                        .collect::<Result<Vec<_>, _>>()?;
                    let point = if environment.at_function_entry {
                        SpecPoint::FunctionEntry
                    } else {
                        environment.current_point.clone()
                    };
                    return Ok(SpecResource::Iterated {
                        projection,
                        arguments,
                        point,
                    });
                }
                use crate::kernel::SpecMutexResourceKind;
                let mutex_kind = match name.as_str() {
                    "mutex_guard" => Some(SpecMutexResourceKind::Guard),
                    "mutex_live" => Some(SpecMutexResourceKind::Live),
                    _ => None,
                };
                if let Some(kind) = mutex_kind {
                    let [mutex] = arguments.as_slice() else {
                        return Err(format!("{name} expects one mutex pointer"));
                    };
                    let mutex = self.lower_surface_native(mutex, environment)?;
                    if let Some(state) = &environment.reference_state {
                        let path = crate::kernel::evaluate_speprogram_expression_path(
                            state,
                            &mutex,
                            Some(self.entry_state),
                            &PureFactContext::new(),
                        )?;
                        if !path.obligations.is_empty() {
                            return Err(format!(
                                "{name} at a recorded state must not owe obligations"
                            ));
                        }
                        let pointer = path
                            .value
                            .pointer()
                            .ok_or_else(|| format!("{name} expects a mutex pointer"))?;
                        let resource =
                            kind.resource_at(state, pointer.address()).ok_or_else(|| {
                                match kind {
                                SpecMutexResourceKind::Guard =>
                                    "mutex_guard requires an acquisition at the recorded state",
                                SpecMutexResourceKind::Live =>
                                    "mutex_live requires an initialization at the recorded state",
                            }
                            .to_string()
                            })?;
                        return Ok(SpecResource::Value(resource.resource().clone()));
                    }
                    return Ok(kind.subject(Box::new(mutex), environment.at_function_entry));
                }
                let arguments = arguments
                    .iter()
                    .map(|argument| self.lower_surface_native(argument, environment))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(super::declared_resource(*kind, name, arguments))
            }
            R::Authority {
                family,
                anchor,
                schema,
                population_arity,
            } => Ok(SpecResource::PopulationAuthority {
                family: family.clone(),
                anchor: Box::new(self.lower_surface_native(anchor, environment)?),
                schema: schema.clone(),
                population_arity: *population_arity,
            }),
        }
    }

    /// The width a segment's range steps by where it is read: the one
    /// elaboration read from its declared base, or the one its base gives
    /// in this state, refused as a type error where it points to no cell.
    fn segment_width(
        &mut self,
        segment: &crate::surface::ContractSegment,
        width: RangeElementWidth,
        environment: &SpecElaborationContext,
    ) -> Result<u32, String> {
        match width {
            RangeElementWidth::Declared(width) => {
                #[cfg(debug_assertions)]
                if let Ok(lowered) = self.contract_segment_element_width(segment, environment) {
                    debug_assert_eq!(
                        lowered, width,
                        "segment `{segment:?}` elaborates to a width lowering does not read"
                    );
                }
                Ok(width)
            }
            RangeElementWidth::OfBase => self.typed_segment_element_width(segment, environment),
        }
    }

    /// The context of a `let`'s body: `name` holds the lowered value,
    /// shadowing it in every carrier.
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
            ComparisonKind::IeeeFloatEquality => Ok(SpecProposition::Predicate {
                name: "ieee_eq".into(),
                arguments: vec![
                    crate::kernel::SpecPredicateArgument::Value(
                        self.lower_surface_native(left, environment)?,
                    ),
                    crate::kernel::SpecPredicateArgument::Value(
                        self.lower_surface_native(right, environment)?,
                    ),
                ],
                resource_state_dependent: false,
                resource_snapshot: None,
            }),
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
    /// Hands back the binder level.
    fn lower_surface_sequence(
        &mut self,
        term: &SurfaceTerm,
        environment: &SpecElaborationContext,
    ) -> Result<crate::kernel::SpecSequenceExpression, String> {
        self.binder_scope(|lowerer| lowerer.lower_surface_sequence_at_level(term, environment))
    }

    fn lower_surface_sequence_at_level(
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
            // Elaboration refused the term: report its reason.
            SurfaceTerm::Refused { message } => Err(message.clone()),
            SurfaceTerm::Unbound { name } => Err(format!("unbound variable `{name}`")),
            _ => unreachable!("a sequence operand elaborates to a sequence form: {term:?}"),
        }
    }
}

/// The Integer Surface form of an operand of an Integer comparison: its `+`,
/// `-`, `*` and negation are Integer arithmetic, and each other construct
/// lowering reads as an Integer has its typed form. Any other construct is
/// refused as an internal error: no checked clause reaches one.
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
        // elaborated here. One whose reduction fails is refused with that
        // failure, as lowering refuses it.
        match lambdas::reduce_head(&term) {
            Ok(Some(reduced)) => return self.integer_surface_term(reduced, typing),
            Ok(None) => {}
            Err(message) => return SurfaceTerm::Refused { message },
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
            // A `let` of an algebraic value binds it, at its algebraic type,
            // for its Integer body, as a proposition's `let` does.
            SyntaxTerm::Let {
                name,
                click_type,
                value,
                body,
            } if matches!(click_type, Some(ClickType::Algebraic(_)))
                || (click_type.is_none()
                    && contract_expression_is_algebraic(
                        &value,
                        self.definitions.functions,
                        typing,
                        &mut Vec::new(),
                    )) =>
            {
                let declared = match click_type {
                    Some(declared @ ClickType::Algebraic(_)) => Some(declared),
                    _ => self
                        .contract_expression_click_type_in_scope(&value, typing, &mut Vec::new())
                        .filter(|declared| matches!(declared, ClickType::Algebraic(_))),
                };
                match declared {
                    Some(declared) => SurfaceTerm::IntegerLet {
                        value: Box::new(crate::surface::SurfaceLetValue::Algebraic(
                            self.algebraic_surface_term(*value, typing),
                        )),
                        body: Box::new(self.integer_surface_term(
                            *body,
                            &typing.with_declared(name.clone(), declared),
                        )),
                        name,
                    },
                    None => SurfaceTerm::Refused {
                        message: ALGEBRAIC_AS_NATIVE.to_string(),
                    },
                }
            }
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
                    (declared, Some(term)) => SurfaceTerm::IntegerLet {
                        body: Box::new(self.integer_surface_term(
                            *body,
                            &match declared.or_else(|| native_literal_click_type(&term)) {
                                Some(declared) => typing.with_declared(name.clone(), declared),
                                // Lowering binds the C value though its type
                                // is not known here, so the name is not
                                // unbound.
                                None => typing.with_bound_value(name.clone()),
                            },
                        )),
                        value: Box::new(crate::surface::SurfaceLetValue::Native {
                            term,
                            click_type,
                        }),
                        name,
                    },
                    // Lowering lowers the value as a C value, which refuses
                    // an algebraic or a sequence value.
                    (_, None) if let Some(message) = native_value_refusal(&value) => {
                        SurfaceTerm::Refused {
                            message: message.to_string(),
                        }
                    }
                    (_, None) => unelaborated("`let`"),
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
                    // The checker rejects a match with missing, repeated or
                    // misbound arms, and generic bodies are instantiated
                    // first, so only a scrutinee lowering refuses is left.
                    None => self
                        .refused_algebraic(&scrutinee, typing)
                        .unwrap_or_else(|| unelaborated("`match`")),
                }
            }
            // An Integer conditional: its condition a clause, its branches
            // Integers.
            SyntaxTerm::If {
                condition,
                then_branch,
                else_branch,
            } => SurfaceTerm::IntegerIf {
                condition: Box::new(self.elaborate_clause(&condition, typing)),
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
            // `to_integer` of an algebraic value that is not a natural number
            // reads it as a native operand, which lowering refuses.
            SyntaxTerm::Call { name, arguments }
                if name == "to_integer"
                    && matches!(
                        arguments.as_slice(),
                        [SyntaxTerm::AlgebraicVariable { .. }
                            | SyntaxTerm::AlgebraicConstructor { .. }]
                    ) =>
            {
                SurfaceTerm::Refused {
                    message: ALGEBRAIC_AS_NATIVE.to_string(),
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
            // A C name that nothing in scope types, binds or declares is
            // unbound, as in a native position.
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) if self.program_name_type(name.as_str(), typing).is_none()
                && typing.point_local_type(&name).is_none()
                && self.binds_nothing(&name, typing) =>
            {
                SurfaceTerm::Unbound { name }
            }
            // A C value where an Integer is expected, such as `x + 1u32` for
            // an Integer `x`: Integer arithmetic does not mix with C values.
            term if self.native_operand(&term, typing).is_some() => SurfaceTerm::Refused {
                message: format!(
                    "`{}` is a C value in a mathematical Integer expression; \
                     convert it with `to_integer(...)`",
                    crate::surface::diagnostics::describe_contract_expression(&term)
                ),
            },
            _ => unelaborated("Integer term"),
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
    /// a declared type, or be a C cast or typed load, which has the type it
    /// names, or an element of a declared array. An endpoint typed only by
    /// the value lowering binds it to, such as a pure function's parameter,
    /// leaves the fold's index unknown.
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
                        | SyntaxTerm::MemoryLoad { .. }
                ) || self
                    .contract_expression_click_type(endpoint, typing)
                    .is_some()
                    || generics::explicit_cast_click_type(endpoint).is_some()
                    // An element of a declared array is a typed load.
                    || matches!(endpoint, SyntaxTerm::Index(base, _)
                        if self.declared_array_element(base, typing).is_some())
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
    /// bitwise operators are native arithmetic, and each other construct
    /// lowering reads as a C value has its typed form; any other is refused.
    /// A `-` is a backward pointer step when its left
    /// operand is a pointer with an element width and its right is not, as
    /// lowering decides. An access through a pointer with no pointee type
    /// is refused with the reason lowering reports. A `+`
    /// is elaborated by `native_addition`.
    /// `base[i0][i1]..` of a scalar array field where an index or the base
    /// names the contract's `program::result`, which lowering reads apart
    /// from the front end's flattened access: each index and the base read
    /// on their own, at the field's element type. Any other access is
    /// `None`; one whose operands elaboration refuses is that refusal.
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
        // producer's exit for an aggregate result.
        if let Some(read) = self.region_record_read(&term, typing) {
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
        // `with_address(pointer, word)`, the built-in form.
        if let SyntaxTerm::Call { name, arguments } = &term
            && name == crate::surface::WITH_ADDRESS
            && arguments.len() == 2
        {
            let SyntaxTerm::Call { arguments, .. } = term else {
                unreachable!("matched above");
            };
            let [pointer, address] = <[SyntaxTerm; 2]>::try_from(arguments).expect("two arguments");
            return SurfaceTerm::PointerWithAddress {
                pointer: Box::new(self.native_surface_term(pointer, typing)),
                address: Box::new(self.native_surface_term(address, typing)),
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
        // slice operation lowering reads first is not.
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
                        // Lowering binds the value though its type is not
                        // known here, so the name is not unbound.
                        None => {
                            self.native_surface_term(*body, &typing.with_bound_value(name.clone()))
                        }
                    }),
                    name,
                    click_type,
                    value: Box::new(bound),
                },
                // Lowering refuses an Integer value before it lowers the
                // value, and a sequence value as it lowers it.
                None if matches!(click_type, Some(ClickType::Integer))
                    || self.contract_expression_is_integer(&value, typing) =>
                {
                    SurfaceTerm::Refused {
                        message:
                            "an Integer let expression must be lowered as a comparison operand"
                                .to_string(),
                    }
                }
                None if let Some(message) = native_value_refusal(&value) => SurfaceTerm::Refused {
                    message: message.to_string(),
                },
                None => unelaborated("`let`"),
            };
        }
        // A cast of an operand with no C value, an Integer binder or an
        // application of a function that returns none, is refused.
        if let SyntaxTerm::CUnary {
            operand,
            op: CUnaryOp::Cast(_),
        } = &term
            && let Some(message) = self.refusal_as_c_value(at_entry_operand(operand), typing)
        {
            return SurfaceTerm::Refused { message };
        }
        // A cast of a native operand, unless lowering refuses it as a byte
        // view of an operand that is no scalar object pointer.
        if let SyntaxTerm::CUnary {
            operand,
            op:
                CUnaryOp::Cast(CastShape {
                    target_type,
                    pointee_struct,
                    integer_mode,
                    ..
                }),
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
        // A byte view of a native operand that is no scalar object pointer
        // is refused, after its operand, as lowering refuses it.
        if let SyntaxTerm::CUnary {
            operand,
            op: CUnaryOp::Cast(_),
        } = &term
            && let Some(operand) = self.native_operand(operand, typing)
        {
            return match operand {
                refused @ SurfaceTerm::Refused { .. } => refused,
                _ => SurfaceTerm::Refused {
                    message: BYTE_VIEW_OF_NO_SCALAR_POINTER.to_string(),
                },
            };
        }
        // A member offset or subobject the front end resolved, of a native
        // pointer operand.
        if let SyntaxTerm::CUnary {
            operand,
            op: op @ (CUnaryOp::PointerOffsetBytes(_) | CUnaryOp::Subobject { .. }),
        } = &term
            && let Some(pointer) = self.native_operand(operand, typing)
        {
            let pointer = Box::new(pointer);
            return match op {
                CUnaryOp::PointerOffsetBytes(bytes) => SurfaceTerm::PointerOffsetBytes {
                    pointer,
                    bytes: *bytes,
                },
                CUnaryOp::Subobject { width } => SurfaceTerm::Subobject {
                    pointer,
                    width: *width,
                },
                _ => unreachable!("matched above"),
            };
        }
        // `&operand` reads the address the front end resolved, with
        // `result` naming the contract result where it is in scope, unless
        // the operand names the program's own `result` explicitly.
        // The parser builds an address only over a C operand, so its C form
        // is the operation applied to the operand's.
        if let SyntaxTerm::CUnary {
            operand,
            op: CUnaryOp::AddressOf { .. } | CUnaryOp::CheckedObjectAddress,
        } = &term
            && let Some(lowered) = super::contract_expression_as_program_expression(&term)
            && let Ok(expression) = {
                let values = if typing.contract_result_in_scope()
                    && !super::contract_expression_has_explicit_program_result_reference(operand)
                {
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
                    &lowered,
                    &super::ContractSubstitutions::for_contract_result(&values),
                )
            }
        {
            if matches!(operand.as_ref(), SyntaxTerm::Index(..)) {
                // The C address expression types the place without reading
                // the indexed element.
                return SurfaceTerm::Program { expression };
            }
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
            op: CUnaryOp::TypedLoad(shape),
        } = &term
            && let Some(pointer) = self.native_operand(operand, typing)
        {
            return SurfaceTerm::Dereference {
                pointer: Box::new(pointer),
                value_type: shape.value_type,
            };
        }
        // A load the front end left untyped reads at its pointer's pointee
        // type, where elaboration knows it and the access is not refused.
        if let SyntaxTerm::CUnary {
            operand,
            op: CUnaryOp::Load,
        } = &term
            && let Some(value_type) = self.pointee_element_type(operand, typing)
            && let Some(pointer) = self.native_operand(operand, typing)
        {
            return SurfaceTerm::Dereference {
                pointer: Box::new(pointer),
                value_type,
            };
        }
        // `&f` is the address of the C function `f`, at the signature its
        // declaration gives, as lowering reads it.
        if let SyntaxTerm::CUnary {
            op: CUnaryOp::FunctionAddress { key, signature },
            ..
        } = &term
        {
            return SurfaceTerm::Program {
                expression: crate::surface::c_unary::function_address(key, *signature),
            };
        }
        // A load the front end resolved but left untyped, `*p`, reads its
        // pointer's scalar pointee, as a typed load does.
        if let SyntaxTerm::ProgramExpression(ProgramExpression::Load(pointer)) = &term
            && let Some(value_type) = self
                .declarations
                .program_expression_array_element_type(pointer, typing)
                .filter(|value_type| {
                    matches!(
                        value_type,
                        ProgramType::Int8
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
                    )
                })
            && let Some(pointer) =
                self.native_operand(&SyntaxTerm::ProgramExpression((**pointer).clone()), typing)
            && !matches!(pointer, SurfaceTerm::Refused { .. })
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
        // A field read through a region's result that names no record, as
        // `region_record_read` reads one: the result is refused as lowering
        // refuses it, and a scalar result has no fields.
        if region_result_read(&term).is_some()
            && let SyntaxTerm::Field { base, field, .. } = &term
        {
            return match self.native_surface_term((**base).clone(), typing) {
                SurfaceTerm::RegionResult { ty, .. } if !ty.is_pointer() => SurfaceTerm::Refused {
                    message: format!(
                        "cannot read field `{field}` of `{}`: `{}` has no fields",
                        diagnostics::describe_contract_expression(base),
                        crate::kernel::program_type_spelling(ty),
                    ),
                },
                refused @ SurfaceTerm::Refused { .. } => refused,
                _ => unelaborated("field read"),
            };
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
                // A struct with no known layout steps by no width, which
                // lowering refuses. As there, the right operand's width is
                // read only when the left steps.
                let left_width = match self.contract_pointer_element_width(&left, typing) {
                    Ok(width) => width,
                    Err(message) => return SurfaceTerm::Refused { message },
                };
                let right_width = match left_width {
                    Some(_) => match self.contract_pointer_element_width(&right, typing) {
                        Ok(width) => width,
                        Err(message) => return SurfaceTerm::Refused { message },
                    },
                    None => None,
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
            // Mathematical Integer division has no form yet: C division of
            // an Integer operand is refused as that, not by the operand.
            SyntaxTerm::Divide(ref left, ref right)
            | SyntaxTerm::Remainder(ref left, ref right)
                if self.contract_expression_is_integer(left, typing)
                    || self.contract_expression_is_integer(right, typing) =>
            {
                let operator = if matches!(term, SyntaxTerm::Divide(..)) {
                    "/"
                } else {
                    "%"
                };
                SurfaceTerm::Refused {
                    message: format!(
                        "`{}`: mathematical Integer `{operator}` is not supported; divide C values, or state the quotient with `*`",
                        diagnostics::describe_contract_expression(&term)
                    ),
                }
            }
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
                    // The checker rejects a match with missing, repeated or
                    // misbound arms, and generic bodies are instantiated
                    // first, so only a scrutinee lowering refuses is left.
                    None => self
                        .refused_algebraic(&scrutinee, typing)
                        .unwrap_or_else(|| unelaborated("`match`")),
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
                condition: Box::new(self.elaborate_clause(&condition, typing)),
                then_branch: Box::new(self.native_surface_term(*then_branch, typing)),
                else_branch: Box::new(self.native_surface_term(*else_branch, typing)),
            },
            // The negation of a C value; lowering refuses an Integer's.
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
            // the reason.
            SyntaxTerm::RegionResult(region) if let Some(states) = self.retained_states => {
                match states.region_result_value_at(&region, typing.call_result_point()) {
                    Ok(value) => SurfaceTerm::RegionResult {
                        region,
                        ty: value.value().program_type(),
                    },
                    Err(message) => SurfaceTerm::Refused { message },
                }
            }
            // A region's by-value parameter, at the type of the object its
            // call receives; one the call has no such parameter for is
            // refused with the reason.
            SyntaxTerm::RegionParameter { region, name }
                if let Some(states) = self.retained_states =>
            {
                match states.region_parameter(&region, &name) {
                    Ok((object, _)) => match self.declarations.c_variable_type(object) {
                        Some(ty) => SurfaceTerm::RegionParameter { region, name, ty },
                        None => unelaborated("region parameter"),
                    },
                    Err(message) => SurfaceTerm::Refused { message },
                }
            }
            // A region's allocation, at the type of the value its call
            // recorded; one the execution has no allocation for is refused
            // with the reason.
            SyntaxTerm::RegionAllocation(region) if let Some(states) = self.retained_states => {
                match states.region_allocation(&region) {
                    Ok(value) => SurfaceTerm::RegionAllocation {
                        region,
                        ty: value.program_type(),
                    },
                    Err(message) => SurfaceTerm::Refused { message },
                }
            }
            // Before an execution, as a contract clause is elaborated, a
            // call's result is at the declared type of the local the program
            // assigns it to, and a by-value parameter at its object's: the
            // program, not an execution, gives each its type. A volatile
            // read's result, which no local holds, is read below, and one
            // whose local has no scalar type is refused.
            SyntaxTerm::RegionResult(region)
                if !reads_volatile_event(&region)
                    && let Some(layout) = self.statement_layout() =>
            {
                match layout.region_result_local(&region) {
                    Ok((_, local)) => match self.declarations.c_variable_type(local.clone()) {
                        Some(ty) => SurfaceTerm::RegionResult { region, ty },
                        None => unelaborated("call result"),
                    },
                    Err(message) => SurfaceTerm::Refused { message },
                }
            }
            // A volatile read's result is at the type of the load the
            // program reads it with.
            SyntaxTerm::RegionResult(region)
                if reads_volatile_event(&region)
                    && let Some(layout) = self.statement_layout() =>
            {
                let (parent, event) = volatile_read_event(&region).expect("matched above");
                let index = match parent {
                    [crate::surface::SourcePathStep::Region(index)] => Ok(*index),
                    _ => layout.source_path_region(parent, crate::surface::ProgramPointKind::Exit),
                };
                let read_type = index.map(|index| layout.volatile_read_type(index, event));
                match read_type {
                    Ok(Ok(Some(ty))) => SurfaceTerm::RegionResult { region, ty },
                    // No load of the region is its `event`-th, so no
                    // execution records that result.
                    Ok(Ok(None)) => SurfaceTerm::Refused {
                        message: format!(
                            "`{}.result` has no recorded volatile read result",
                            diagnostics::describe_code_region_ref(&region)
                        ),
                    },
                    Ok(Err(())) => unelaborated("volatile read result"),
                    Err(message) => SurfaceTerm::Refused { message },
                }
            }
            SyntaxTerm::RegionParameter { region, name }
                if let Some(layout) = self.statement_layout() =>
            {
                match layout.region_parameter_object(&region, &name) {
                    Ok((object, _)) => match self.declarations.c_variable_type(object.clone()) {
                        Some(ty) => SurfaceTerm::RegionParameter { region, name, ty },
                        None => unelaborated("region parameter"),
                    },
                    Err(message) => SurfaceTerm::Refused { message },
                }
            }
            // A C name the program binds, at the type its declaration
            // gives it.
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
            // spelling, typed as that name is.
            SyntaxTerm::Binding(name) if !typing.binding_is_algebraic(name.as_str()) => self
                .native_surface_term(
                    SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                        crate::kernel::BindingName::Named(name),
                    )),
                    typing,
                ),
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
                // An Integer binder has no C value.
                None if typing.is_integer_binding(name.as_str()) => SurfaceTerm::Refused {
                    message: integer_binding_as_c_value(&name),
                },
                None => unelaborated("C name"),
            },
            // A C variable with a known declared type is a typed name. One
            // that nothing in scope binds or declares, not even to a value
            // lowering holds, is unbound, the error evaluation gives it; one
            // bound at another kind, only to a value, or declared with no
            // scalar type is refused.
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
                None if typing.is_integer_binding(name.as_str()) => SurfaceTerm::Refused {
                    message: integer_binding_as_c_value(&name),
                },
                // A struct local of the state read here has no C value of
                // its own; its fields do.
                None if self.binds_nothing(&name, typing) && typing.is_aggregate_local(&name) => {
                    SurfaceTerm::Refused {
                        message: format!("`{name}` is a struct; name a field as `{name}.field`"),
                    }
                }
                None if self.binds_nothing(&name, typing) => SurfaceTerm::Unbound { name },
                // A name lowering binds to a value, such as the index of a
                // range fold lowered from its Syntax form, has that value's
                // type.
                None if let Some(interface_type) = typing
                    .program_binding_click_type(name.as_str())
                    .and_then(|click_type| click_type.interface_type()) =>
                {
                    SurfaceTerm::Name {
                        name,
                        ty: LeafType::Program(interface_type.to_kernel_type()),
                    }
                }
                // A global or static aggregate, such as an array of
                // structs, is read as a `uint8` pointer to its storage.
                None if self.declarations.is_global_aggregate(&name) => SurfaceTerm::Name {
                    name,
                    ty: LeafType::Program(ProgramType::UInt8Pointer),
                },
                None => unelaborated("C name"),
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
            // is read as the resolved name.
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
            // Any other count is refused, with lowering's reason.
            SyntaxTerm::ResourceCount(resource) => SurfaceTerm::Refused {
                message: match *resource {
                    ResourceClause::Declared { .. } => {
                        "count requires R(anchor), R(anchor, _, ...), or an exact member"
                    }
                    _ => "`count(...)` expects a declared resource",
                }
                .to_string(),
            },
            // A resource's scalar field carries the type the parser
            // resolved for it.
            SyntaxTerm::ResourceField(access)
                if matches!(access.click_type, Some(ClickType::Program(_))) =>
            {
                SurfaceTerm::ResourceField { access }
            }
            // C types an unsuffixed decimal constant by its value. Lowering
            // refuses one too large for `uint64`.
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
                Err(_) => SurfaceTerm::Refused {
                    message: "an arbitrary Integer literal requires Integer context".to_string(),
                },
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
            // A call with no C value, which no form above reads, is refused
            // as lowering refuses the application.
            // A proof binder the scope neither types nor binds is unbound,
            // as an argument's is.
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                name @ crate::kernel::BindingName::Generated(_),
            )) if typing.binding_click_type(&name).is_none() && !typing.binds_value(&name) => {
                SurfaceTerm::Unbound {
                    name: name.to_string(),
                }
            }
            term => match self.refusal_as_c_value(&term, typing) {
                Some(message) => SurfaceTerm::Refused { message },
                None => unelaborated("C value"),
            },
        }
    }

    /// The array `base` names and its declared element type, where
    /// lowering reads `base[i]` from the declaration of a C name: a pointer
    /// or array the function, a global or a static declares, read here or,
    /// through `old` and `at`, at another state, and moved by `+` or `-`
    /// whole elements. A name read through an aggregate's entry value,
    /// `result`, or one with no declared element type is `None`.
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
    /// aggregate, and one with no known element type are `None`.
    fn pointer_array(
        &self,
        base: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<(SurfaceArray, ProgramType)> {
        let projection_root = match base {
            SyntaxTerm::Field { lowered, .. }
            | SyntaxTerm::ArrayIndex { lowered, .. }
            | SyntaxTerm::ProgramExpression(lowered) => super::aggregate_projection_root(lowered),
            _ => None,
        };
        if projection_root.is_some_and(|root| self.declarations.may_project_aggregate(root)) {
            return None;
        }
        self.pointer_array_unprojected(base, typing)
    }

    /// A pointer-valued base read as a pointer, where lowering projects no
    /// by-value aggregate: at the element type its pointer's declaration
    /// gives it. `None` for a base lowering reads otherwise, or one with no
    /// known element type.
    fn pointer_array_unprojected(
        &self,
        base: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<(SurfaceArray, ProgramType)> {
        if matches!(
            base,
            SyntaxTerm::Binding(_)
                | SyntaxTerm::Old(_)
                | SyntaxTerm::At { .. }
                | SyntaxTerm::Add(..)
                | SyntaxTerm::Subtract(..)
                | SyntaxTerm::Call { .. }
                | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    crate::kernel::BindingName::Named(_),
                ))
        ) {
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

    /// The array `base` names, read from memory: an aggregate's name there is an array like any other. A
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
            // A proof local bound to a captured pointer is read at its
            // pointee, shadowing any declaration of the same name.
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) if typing.proof_local_pointee_type(name.as_str()).is_some() => Some((
                SurfaceArray::Name(name.clone()),
                typing.proof_local_pointee_type(name.as_str())?,
            )),
            // An array reference the scope binds, such as a predicate's
            // array parameter, is read at its element type, shadowing any
            // declaration of the same name.
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) if typing.bound_array_element_type(name.as_str()).is_some() => Some((
                SurfaceArray::Name(name.clone()),
                typing.bound_array_element_type(name.as_str())?,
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
            // known pointee is `None`.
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
                // An index at entry never projects a by-value aggregate:
                // lowering projects only in the current state.
                let (array, element) = match &entry {
                    Some(entry) => {
                        let typing = typing.over(&**entry);
                        self.declared_memory_array(array, &typing)
                            .or_else(|| self.pointer_array_unprojected(array, &typing))
                    }
                    None => self
                        .declared_memory_array(array, typing)
                        .or_else(|| self.pointer_array_unprojected(array, typing)),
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
            // here, and reads the right operand as the step. The left
            // operand may be any pointer-valued base, such as a field load
            // in `(buffer->content + buffer->offset)[0]`, which lowering
            // reads as a pointer at the current state.
            SyntaxTerm::Add(array, elements) | SyntaxTerm::Subtract(array, elements) => {
                let (array, element) = self.memory_or_pointer_array(array, typing)?;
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
        // An Integer value binds a mathematical Integer the native body
        // reads in its own Integer subterms.
        if matches!(click_type, Some(ClickType::Integer))
            || self.contract_expression_is_integer(value, typing)
        {
            return Some((
                crate::surface::SurfaceLetValue::Integer(
                    self.integer_surface_term(value.clone(), typing),
                ),
                Some(ClickType::Integer),
            ));
        }
        let term = self.native_operand(value, typing)?;
        // The body sees the name at its stated type, or else at its C
        // value's, as an algebraic `let`'s body does.
        let declared = click_type
            .cloned()
            .or_else(|| {
                self.contract_expression_click_type_in_scope(value, typing, &mut Vec::new())
                    .filter(|click_type| click_type.interface_type().is_some())
            })
            .or_else(|| native_literal_click_type(&term));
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
        // A constructor sees the declared type of a local, so it cannot
        // recover a widening that was omitted when binding the initializer.
        let mut term = self.native_operand(value, typing)?;
        if let Some(ClickType::Program(target)) = click_type
            && crate::kernel::MachineIntegerType::from_program_type(target.to_kernel_type())
                .is_some()
            && let Some(actual) = self
                .infer_unconstrained_call_argument_type(value, typing)
                .ok()?
                .and_then(|ty| ty.interface_type())
            && actual.to_kernel_type() != target.to_kernel_type()
            && crate::surface::validation::implicitly_converts(actual, *target)
        {
            term = SurfaceTerm::Cast {
                operand: Box::new(term),
                target_type: target.to_kernel_type(),
                integer_mode: crate::kernel::IntegerCastMode::CConversion,
            };
        }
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

    /// Whether `operand`, under any `at`, `old` or `exact`, reads an
    /// algebraic model field of the view a call's reference parameter binds.
    fn region_view_read_is_algebraic(&self, operand: &SyntaxTerm) -> bool {
        let mut operand = operand;
        while let SyntaxTerm::At {
            expression: inner, ..
        }
        | SyntaxTerm::Old(inner)
        | SyntaxTerm::Exact(inner) = operand
        {
            operand = inner;
        }
        region_parameter_read(operand).is_some_and(|(region, name, accesses)| {
            matches!(
                resolve_region_view_read(self.retained_states, region, name, &accesses),
                Some(Ok(access)) if matches!(access.click_type, Some(ClickType::Algebraic(_)))
            )
        })
    }

    /// The type of the field a read through a call's by-value parameter
    /// loads, under any `at`, `old` or `exact`, from the parameter's
    /// recorded layout; `None` for any other operand, or one lowering
    /// refuses.
    fn copied_parameter_read_type(&self, operand: &SyntaxTerm) -> Option<ProgramType> {
        let mut operand = operand;
        while let SyntaxTerm::At {
            expression: inner, ..
        }
        | SyntaxTerm::Old(inner)
        | SyntaxTerm::Exact(inner) = operand
        {
            operand = inner;
        }
        let (region, name, accesses) = region_parameter_read(operand)?;
        if let Some(view) = resolve_region_view_read(self.retained_states, region, name, &accesses)
        {
            return match view.ok()?.click_type? {
                ClickType::Program(field_type) => Some(field_type.to_kernel_type()),
                _ => None,
            };
        }
        match resolve_region_parameter_read(self.retained_states, region, name, &accesses).ok()? {
            ProgramExpression::TypedLoad { value_type, .. } => Some(value_type),
            _ => None,
        }
    }

    /// A read through a region's record result or by-value parameter, as
    /// lowering resolves it, or the reason lowering refuses it; `None` for
    /// any other term, or with no execution to resolve it in.
    fn region_record_read(
        &self,
        term: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<SurfaceTerm> {
        if self.retained_states.is_none() {
            return self.layout_parameter_read(term, typing);
        }
        let resolved = match region_result_record_read(self.retained_states, term) {
            Err(message) => return Some(SurfaceTerm::Refused { message }),
            Ok(Some((region, accesses, through_pointer))) => {
                // Refused as lowering refuses the read; otherwise the field,
                // from the program's layout of the result.
                resolve_region_result_read(self.retained_states, region, &accesses, through_pointer)
                    .and_then(|_| {
                        let states = self.retained_states.expect("checked above");
                        let layout = states
                            .source_layout
                            .as_ref()
                            .ok_or("aggregate result requires a source layout")?;
                        let index = states.result_region_index(region)?;
                        let (offset_bytes, value_type) =
                            region_result_field(layout, index, region, &accesses, through_pointer)?;
                        Ok(SurfaceTerm::RegionResultField {
                            region: region.clone(),
                            offset_bytes,
                            value_type,
                            through_pointer,
                        })
                    })
            }
            Ok(None) => {
                let (region, name, accesses) = region_parameter_read(term)?;
                match resolve_region_view_read(self.retained_states, region, name, &accesses) {
                    // An algebraic field is read where its comparison is
                    // algebraic, below.
                    Some(view) => view.and_then(|access| match access.click_type {
                        Some(ClickType::Program(_)) => Ok(SurfaceTerm::ResourceField { access }),
                        _ => Err(format!(
                            "`{}.{}` is not a C value",
                            access.owner, access.field
                        )),
                    }),
                    // The copy lives only while the call runs, as lowering
                    // refuses a read of it elsewhere.
                    None => {
                        resolve_region_parameter_read(self.retained_states, region, name, &accesses)
                            .and_then(|expression| {
                                let states = self.retained_states.expect("checked above");
                                let (object, _) = states.region_parameter(region, name)?;
                                if !typing.object_lives(&object) {
                                    return Err(super::region_parameter_not_live_message(
                                        region, name,
                                    ));
                                }
                                Ok(SurfaceTerm::Program { expression })
                            })
                    }
                }
            }
        };
        Some(resolved.unwrap_or_else(|message| SurfaceTerm::Refused { message }))
    }

    /// A read through a call's record result or by-value aggregate
    /// parameter with no execution to resolve it in: the same field, from
    /// the program's layout of the result or the call's copy. `None` for any
    /// other term, or for a reference parameter, whose view only an
    /// execution binds.
    fn layout_parameter_read(
        &self,
        term: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<SurfaceTerm> {
        let layout = self.statement_layout()?;
        if let Some(read) = layout_result_read(layout, term) {
            return Some(read);
        }
        let (region, name, accesses) = region_parameter_read(term)?;
        let index = match region {
            CodeRegionRef::Path(steps) => layout
                .source_path_region(steps, ProgramPointKind::Exit)
                .ok()?,
            CodeRegionRef::Region(index) => *index,
            _ => return None,
        };
        if layout.reference_parameter_binding(index, name).is_some() {
            return None;
        }
        let read = layout
            .region_parameter_object(region, name)
            .and_then(|(object, aggregate)| {
                // The copy lives only while the call runs.
                if !typing.object_lives(object) {
                    return Err(super::region_parameter_not_live_message(region, name));
                }
                region_parameter_field_read(object, aggregate, region, name, &accesses)
            });
        Some(match read {
            Ok(expression) => SurfaceTerm::Program { expression },
            Err(message) => SurfaceTerm::Refused { message },
        })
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
                        // A name nothing in scope binds or declares, such
                        // as an arm binding outside its arm, is unbound:
                        // the error evaluation gives its pointer.
                        None => match argument {
                            SyntaxTerm::Binding(name)
                            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                                crate::kernel::BindingName::Named(name),
                            )) if self.binds_nothing(&name, typing) => {
                                crate::surface::SurfaceArgument::Native(SurfaceTerm::Unbound {
                                    name,
                                })
                            }
                            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                                name @ crate::kernel::BindingName::Generated(_),
                            )) if typing.binding_click_type(&name).is_none()
                                && !typing.binds_value(&name) =>
                            {
                                crate::surface::SurfaceArgument::Native(SurfaceTerm::Unbound {
                                    name: name.to_string(),
                                })
                            }
                            argument => match self.pointee_less_operand(&argument, typing) {
                                // A pointee-less pointer is no array, as
                                // lowering refuses it.
                                Some(spelling) => {
                                    crate::surface::SurfaceArgument::Native(SurfaceTerm::Refused {
                                        message:
                                            crate::surface::validation::pointee_less_access_message(
                                                spelling,
                                            ),
                                    })
                                }
                                None => crate::surface::SurfaceArgument::Native(unelaborated(
                                    "array argument",
                                )),
                            },
                        },
                    }
                }
                ClickType::Program(_) | ClickType::CObjectPointer { .. } => {
                    match self.native_operand(&argument, typing) {
                        Some(term) => crate::surface::SurfaceArgument::Native(term),
                        // An argument with no C value for a C parameter is
                        // refused.
                        None => match self.refusal_as_c_value(&argument, typing) {
                            Some(message) => {
                                crate::surface::SurfaceArgument::Native(SurfaceTerm::Refused {
                                    message,
                                })
                            }
                            None => {
                                crate::surface::SurfaceArgument::Native(unelaborated("C argument"))
                            }
                        },
                    }
                }
                // A pure function takes no `Prop`, function-valued or
                // `Resource` argument, and an instantiated definition no
                // argument of a type parameter, as lowering refuses them.
                ClickType::Proposition | ClickType::Function { .. } => {
                    crate::surface::SurfaceArgument::Native(SurfaceTerm::Refused {
                        message: "specification function parameters are not supported yet"
                            .to_string(),
                    })
                }
                ClickType::Resource => {
                    crate::surface::SurfaceArgument::Native(SurfaceTerm::Refused {
                        message: "Resource function parameters are not supported".to_string(),
                    })
                }
                ClickType::Parameter(name) => {
                    crate::surface::SurfaceArgument::Native(SurfaceTerm::Refused {
                        message: format!(
                            "function `{}` has unresolved type parameter `{name}`",
                            definition.name()
                        ),
                    })
                }
            })
            .collect()
    }

    /// The definition `name(arguments)` applies, instantiated for its
    /// arguments as lowering instantiates it, when lowering reads the call
    /// as a plain C-valued application: a declared function returning a C
    /// value, not a slice operation, taking no callback and not returning a
    /// proposition, applied to one argument per parameter. Any other call,
    /// and a generic one whose type arguments do not follow from its
    /// arguments here, is `None`.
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
    /// specialization fails.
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
    /// not follow from its arguments, and any other call, is `None`.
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
            // Any other pointer steps by its pointee, or, where no type for
            // the pointee is known and the pointer is no pointee-less one,
            // by lowering's placeholder element, as lowering reads it.
            term => Some(pointer(
                term,
                self.pointee_element_type(term, typing).or_else(|| {
                    self.pointee_less_operand(term, typing)
                        .is_none()
                        .then(super::unrepresented_pointee_placeholder)
                })?,
            )),
        }
    }

    /// The Surface form of the predicate call `name(arguments)`, as
    /// lowering reads it: a `Prop` function's specialized body, elaborated
    /// as a proposition value, or `held`, `little_endian` or
    /// `same_allocation` over native operands. `None` for a termination
    /// atom, a contract or user predicate, and a call lowering refuses.
    fn predicate_call(
        &self,
        name: &str,
        arguments: &[SyntaxTerm],
        typing: &TypingEnvironment<'_>,
    ) -> Option<SurfaceProposition> {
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
        if !matches!(
            name,
            "held" | "little_endian" | "same_allocation" | "ieee_eq"
        ) && let Some(signature) = self.definitions.predicates.contract_signature(name)
        {
            return self.contract_predicate(name, &signature, arguments, typing);
        }
        match (name, arguments) {
            ("ieee_eq", [left, right]) => {
                let left = self.native_operand(left, typing)?;
                let right = self.native_operand(right, typing)?;
                // Checked against C types only here, as the checker checks
                // a theorem's: two floats of one width.
                let stated = (stated_program_type(&left), stated_program_type(&right));
                if matches!(stated, (Some(ty), _) | (_, Some(ty))
                    if !matches!(ty, ProgramType::Float32 | ProgramType::Float64))
                    || matches!(stated, (Some(left), Some(right)) if left != right)
                {
                    return Some(SurfaceProposition::Refused {
                        message: "ieee_eq expects floating-point operands of the same width"
                            .to_owned(),
                    });
                }
                Some(SurfaceProposition::Comparison {
                    kind: ComparisonKind::IeeeFloatEquality,
                    left,
                    operator: ComparisonOperator::Equal,
                    right,
                })
            }
            ("ieee_eq", _) => Some(SurfaceProposition::Refused {
                message: "ieee_eq expects two floating-point operands".to_owned(),
            }),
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
    /// is inlined by lowering and is `None` here, as is a call lowering
    /// refuses for incompatible elements.
    fn user_predicate(
        &self,
        name: &str,
        arguments: &[SyntaxTerm],
        typing: &TypingEnvironment<'_>,
    ) -> Option<SurfaceProposition> {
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
    /// kind, gives `None`.
    fn inlined_predicate(
        &self,
        definition: PredicateDefinition,
        arguments: &[SyntaxTerm],
        typing: &TypingEnvironment<'_>,
    ) -> Option<SurfaceProposition> {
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
        let body = self.elaborate_clause(definition.body(), &TypingEnvironment::in_scope(&scope));
        Some(SurfaceProposition::InlinedPredicate {
            definition: Box::new(definition),
            arguments,
            body: Box::new(body),
        })
    }

    /// The contract predicate `name` of a function pointer of `signature`
    /// and its value parameters' arguments, as lowering reads it: a written
    /// function resolved to its execution's address, any other function
    /// pointer a native operand, and each value at the declared parameter sort.
    /// `None` for the wrong number
    /// of arguments, which lowering refuses.
    fn contract_predicate(
        &self,
        name: &str,
        signature: &InterfaceType,
        arguments: &[SyntaxTerm],
        typing: &TypingEnvironment<'_>,
    ) -> Option<SurfaceProposition> {
        let contract = self.definitions.predicates.contract_definition(name);
        let value_count = contract.map_or(0, |definition| definition.value_parameters().len());
        let parameters = contract.map_or(&[][..], |definition| {
            let signature = definition.function_block().signature().parameters();
            &signature[signature.len() - value_count..]
        });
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
                .zip(parameters)
                .map(|(value, parameter)| match parameter.interface_type() {
                    InterfaceType::Parameter(_) => {
                        Some(crate::surface::SurfaceArgument::Algebraic(
                            self.algebraic_surface_term(value.clone(), typing),
                        ))
                    }
                    _ => self
                        .native_operand(value, typing)
                        .map(crate::surface::SurfaceArgument::Native),
                })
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
    ) -> Option<SurfaceProposition> {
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
    /// The two resources of a `separate` or `contains`, or the reason
    /// lowering refuses the first that it refuses, as it lowers them in
    /// order; `Ok(None)` where elaboration types neither outcome.
    fn surface_resource_pair(
        &self,
        first: &ResourceSubject,
        second: &ResourceSubject,
        typing: &TypingEnvironment<'_>,
    ) -> Result<
        Option<(
            crate::surface::SurfaceResource,
            crate::surface::SurfaceResource,
        )>,
        String,
    > {
        let mut resources = Vec::with_capacity(2);
        for subject in [first, second] {
            match self.surface_resource(subject, typing) {
                Some(resource) => resources.push(resource),
                None => {
                    return match self.surface_resource_refusal(subject, typing) {
                        Some(message) => Err(message),
                        None => Ok(None),
                    };
                }
            }
        }
        let second = resources.pop().expect("two resources");
        let first = resources.pop().expect("two resources");
        Ok(Some((first, second)))
    }

    /// The reason lowering refuses a resource elaboration does not type,
    /// where elaboration knows it: saved memory whose base has a known
    /// type that is no pointer.
    fn surface_resource_refusal(
        &self,
        subject: &ResourceSubject,
        typing: &TypingEnvironment<'_>,
    ) -> Option<String> {
        if let ResourceSubject::Authority(protected) = subject {
            return match protected.as_ref() {
                ResourceClause::Declared {
                    arguments,
                    type_schema: Some(_),
                    ..
                } => arguments
                    .is_empty()
                    .then(|| "authority requires a pointer anchor".to_string()),
                _ => Some("authority requires a checked resource type".to_string()),
            };
        }
        if let ResourceSubject::Memory(segment) = subject {
            return self.untyped_segment_refusal(&self.typed_segment(segment, typing));
        }
        let ResourceSubject::SavedMemory { base, .. } = subject else {
            return None;
        };
        let ClickType::Program(base_type) =
            self.contract_expression_click_type_in_scope(base, typing, &mut Vec::new())?
        else {
            return None;
        };
        (!base_type.to_kernel_type().is_pointer())
            .then(|| "saved memory base must be a pointer with a known element width".to_string())
    }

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
            ResourceSubject::Shadowed { depth, name } => R::Shadowed {
                depth: *depth,
                name: name.clone(),
            },
            ResourceSubject::Instance { name, identity, at } => R::Instance {
                name: name.clone(),
                identity: *identity,
                at: at.clone(),
            },
            ResourceSubject::Footprint(region) => R::Footprint(region.clone()),
            ResourceSubject::ParameterObject { region, name } => R::ParameterObject {
                region: region.clone(),
                name: name.clone(),
            },
            ResourceSubject::Parameter { name, index } => R::Parameter {
                name: name.clone(),
                index: *index,
            },
            ResourceSubject::Captured { value, .. } => R::Captured {
                value: value.clone(),
            },
            ResourceSubject::SavedMemory { base, start, end } => R::SavedMemory {
                // A copied parameter's unsigned pointer field gives its width
                // through its recorded field type, as lowering reads it.
                element_width: match self.contract_pointer_element_width(base, typing).ok()? {
                    Some(width) => RangeElementWidth::Declared(width),
                    None => match self.copied_parameter_read_type(base) {
                        Some(ProgramType::UInt8Pointer) => RangeElementWidth::Declared(1),
                        Some(ProgramType::UInt32Pointer) => RangeElementWidth::Declared(4),
                        // Lowering reads the width from the lowered base, a
                        // load that records its pointer type.
                        _ => RangeElementWidth::OfBase,
                    },
                },
                base: self.native_operand(base, typing)?,
                start: self.native_operand(start, typing)?,
                end: match end {
                    Some(end) => Some(self.native_operand(end, typing)?),
                    None => None,
                },
            },
            ResourceSubject::Memory(segment) => {
                let segment = self.typed_segment(segment, typing);
                R::Memory {
                    element_width: self.range_element_width(&segment, typing).ok()?,
                    segment: Box::new(segment),
                }
            }
            ResourceSubject::Declared {
                kind,
                name,
                arguments,
                whole_iterated,
                ..
            } => R::Declared {
                kind: *kind,
                name: name.clone(),
                whole_iterated: *whole_iterated,
                arguments: arguments
                    .iter()
                    .map(|argument| self.native_operand(argument, typing))
                    .collect::<Option<Vec<_>>>()?,
            },
            ResourceSubject::Authority(protected) => {
                let ResourceClause::Declared {
                    name,
                    arguments,
                    type_schema: Some(schema),
                    ..
                } = protected.as_ref()
                else {
                    return None;
                };
                let [anchor, ..] = arguments.as_slice() else {
                    return None;
                };
                R::Authority {
                    family: name.clone(),
                    anchor: self.native_operand(anchor, typing)?,
                    schema: schema.clone(),
                    population_arity: (arguments.len() > 1).then_some(arguments.len()),
                }
            }
        })
    }

    /// The type error lowering reports for a range over a function
    /// pointer, which points to code and names no cells: a base whose own
    /// form fixes its type, so the refusal does not depend on the state
    /// lowering reads the range in.
    fn untyped_segment_refusal(&self, segment: &crate::surface::ContractSegment) -> Option<String> {
        let base_type = match &segment.base {
            ProgramExpression::TypedLoad { value_type, .. } => *value_type,
            ProgramExpression::Cast { target_type, .. } => *target_type,
            _ => return None,
        };
        (matches!(
            segment.surface,
            crate::surface::ContractSegmentSurface::Range { .. }
        ) && matches!(base_type, ProgramType::FunctionPointer(_)))
        .then(|| {
            let message = super::resource_lowering::untyped_range_message(segment);
            self.record_type_inference_failure(&message);
            message
        })
    }

    /// `segment` with the cell type its base elaborates to where it is read:
    /// at entry for an `old` range.
    fn typed_segment(
        &self,
        segment: &crate::surface::ContractSegment,
        typing: &TypingEnvironment<'_>,
    ) -> crate::surface::ContractSegment {
        let mut segment = segment.clone();
        match segment.state {
            crate::surface::ContractSegmentState::Current => {
                super::elaborate_range_type(self, &mut segment, typing)
            }
            crate::surface::ContractSegmentState::Old => {
                if let Ok(entry) = typing.at_entry(&self.point_inputs()) {
                    super::elaborate_range_type(self, &mut segment, &typing.over(&*entry));
                }
            }
        }
        segment
    }

    /// The width of the element a contract segment steps by, from the
    /// declarations of its base where the segment is read: a whole object's
    /// four-byte carrier, a field's width, a parameter's declared pointee
    /// width, or the base's declared pointer element. `None` where no
    /// declaration gives one.
    /// The width a segment's range steps by: the one its declared base
    /// gives, the type error of a base that points to no cell, or the one
    /// the base's lowered value gives.
    fn range_element_width(
        &self,
        segment: &crate::surface::ContractSegment,
        typing: &TypingEnvironment<'_>,
    ) -> Result<RangeElementWidth, String> {
        if let Some(width) = self.segment_element_width(segment, typing) {
            return Ok(RangeElementWidth::Declared(width));
        }
        match self.untyped_segment_refusal(segment) {
            Some(message) => Err(message),
            None => Ok(RangeElementWidth::OfBase),
        }
    }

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
        if let Some(width) = segment.stored_element_width() {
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

    /// The Surface form of the slice operation `name(arguments)`, at the
    /// definition lowering instantiates: a string or slice's length or data pointer, a slice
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
                requirement: Box::new(self.elaborate_clause(requirement, typing)),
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
    /// other operand is refused as lowering refuses it.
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
            // Lowering reads no other form as a sequence.
            _ => SurfaceTerm::Refused {
                message: "sequence equality requires a sequence on both sides".to_string(),
            },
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
    /// argument per parameter. `to_nat`, and any other call, is `None`.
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
    /// at the kind the type's definition gives it. A constructor of a
    /// generic type left unapplied is refused as lowering refuses it, and
    /// any other construct, or a constructor of an unknown variant or with
    /// the wrong number of fields, as an internal error.
    pub(super) fn algebraic_surface_term(
        &self,
        term: SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> SurfaceTerm {
        // A generated binder the clause declares, or the scope binds, at an
        // algebraic type: lowering reads it among the algebraic bindings.
        if let Some(binder) = term.generated_binder()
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
        // An algebraic model field of the view a call's reference parameter
        // binds, as a binder's field is read.
        if let Some((region, name, accesses)) = region_parameter_read(&term)
            && let Some(view) =
                resolve_region_view_read(self.retained_states, region, name, &accesses)
        {
            return match view {
                Ok(access) if matches!(access.click_type, Some(ClickType::Algebraic(_))) => {
                    SurfaceTerm::AlgebraicResourceField { access }
                }
                Ok(access) => SurfaceTerm::Refused {
                    message: format!(
                        "`{}.{}` is not an algebraic value",
                        access.owner, access.field
                    ),
                },
                Err(message) => SurfaceTerm::Refused { message },
            };
        }
        // A region's result whose selector does not resolve is refused with
        // that selector error, as `native_surface_term` refuses it.
        if let SyntaxTerm::RegionResult(region) = &term
            && let Some(states) = self.retained_states
            && let Err(message) = states.region_result_value_at(region, typing.call_result_point())
        {
            return SurfaceTerm::Refused { message };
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
                        // Lowering binds the value though its type is not
                        // known here, so the name is not unbound.
                        None => self
                            .algebraic_surface_term(*body, &typing.with_bound_value(name.clone())),
                    }),
                    name,
                    value: Box::new(bound),
                },
                // Lowering lowers the value as a C value, which refuses a
                // sequence value.
                None => match native_value_refusal(&value) {
                    Some(message) => SurfaceTerm::Refused {
                        message: message.to_string(),
                    },
                    None => unelaborated("`let`"),
                },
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
        // `to_nat` of one operand converts an Integer.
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
                condition: Box::new(self.elaborate_clause(&condition, typing)),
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
        if let SyntaxTerm::AlgebraicMatch { scrutinee, .. } = &term
            && let Some(refused) = self.refused_algebraic(scrutinee, typing)
        {
            return refused;
        }
        // An application elaboration cannot type because an algebraic
        // argument is refused, such as an arm binding outside its arm, is
        // refused with that argument, as lowering refuses it when it infers
        // the application's type arguments.
        if let SyntaxTerm::Call { name, arguments } = &term
            && let Some(definition) = self.definitions.functions.get(name)
            && let Some(refused) = definition
                .parameters()
                .iter()
                .zip(arguments)
                .filter(|(parameter, _)| matches!(parameter.click_type(), ClickType::Algebraic(_)))
                .find_map(|(_, argument)| self.refused_algebraic(argument, typing))
        {
            return refused;
        }
        // A proof binder the scope gives no value is no algebraic value,
        // as lowering finds it among no bindings.
        if let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::BindingName::Generated(binder),
        )) = &term
            && typing
                .binding_click_type(&crate::surface::binders::SurfaceBinder::Generated(*binder))
                .is_none()
        {
            return SurfaceTerm::Refused {
                message: "expected an algebraic value".to_string(),
            };
        }
        let SyntaxTerm::AlgebraicConstructor {
            algebraic_type,
            variant,
            arguments,
        } = &term
        else {
            return unelaborated("algebraic term");
        };
        // A generic type's constructor whose type arguments nothing fixed
        // is refused, as lowering refuses it.
        if algebraic_type.arguments.is_empty()
            && !algebraic_type.rigid
            && let Some(definition) = self
                .definitions
                .functions
                .algebraic_type_definitions
                .get(&algebraic_type.name)
            && !definition.type_parameters().is_empty()
        {
            return SurfaceTerm::Refused {
                message: crate::surface::validation::unapplied_constructor_message(
                    definition.name(),
                    variant,
                    definition.type_parameters(),
                ),
            };
        }
        let schema = (!algebraic_type.rigid)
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
            return unelaborated("constructor");
        };
        let SyntaxTerm::AlgebraicConstructor {
            algebraic_type,
            variant,
            arguments,
        } = term
        else {
            unreachable!("matched above");
        };
        // An integer literal its machine field cannot hold is refused, as
        // lowering refuses it, never wrapped.
        if let Some(message) =
            arguments
                .iter()
                .zip(&field_types)
                .find_map(|(argument, field_type)| {
                    let AlgebraicValueType::Program(interface_type) = field_type else {
                        return None;
                    };
                    let ty = crate::kernel::MachineIntegerType::from_program_type(*interface_type)?;
                    let text = super::integer_constant_spelling(argument)?;
                    crate::kernel::MachineIntegerConstant::parse_decimal(ty.format(), &text)
                .and_then(|value| ty.constant_value(value))
                .is_none()
                .then(|| {
                    format!(
                        "the literal `{text}` is not a value of field type `{}` of `{variant}`",
                        crate::surface::printing::machine_integer_type_name(ty)
                    )
                })
                })
        {
            return SurfaceTerm::Refused { message };
        }
        // A C-valued field with no typed form refuses the constructor.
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
            return unelaborated("constructor");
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
    /// Whether nothing in scope binds or declares the C name `name`: no
    /// binder types it, lowering binds it to no value, and no declaration
    /// of any type names it.
    fn binds_nothing(&self, name: &str, typing: &TypingEnvironment<'_>) -> bool {
        typing.binding_click_type(name).is_none()
            && !typing.binds_value(name)
            && (typing.hides_declarations() || !self.declarations.declares_c_object(name))
    }

    /// The refusal of `term` as an algebraic value, such as a name with no
    /// algebraic binding here: a `match` over it or an application that
    /// takes it is refused with it, as lowering refuses the operand it
    /// lowers first.
    fn refused_algebraic(
        &self,
        scrutinee: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<SurfaceTerm> {
        match self.algebraic_surface_term(scrutinee.clone(), typing) {
            refused @ SurfaceTerm::Refused { .. } => Some(refused),
            _ => None,
        }
    }

    /// The refusal of `term` as a C value: an Integer binder, a call of a
    /// name with no definition, native arithmetic over an operand with no C
    /// value, or an application of a non-generic Click function that
    /// returns none, past
    /// the checks lowering makes first (a slice operation, a specialized
    /// callback and the argument count).
    /// Why `term`, which has no native form, is no C value: its refusal as
    /// one where elaboration knows it.
    pub(super) fn no_c_value_refusal(
        &self,
        term: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> String {
        self.refusal_as_c_value(term, typing).unwrap_or_else(|| {
            format!(
                "`{}` is not a C value",
                crate::surface::diagnostics::describe_contract_expression(term)
            )
        })
    }

    fn refusal_as_c_value(
        &self,
        term: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<String> {
        if let SyntaxTerm::Binding(name)
        | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::BindingName::Named(name),
        )) = term
        {
            return typing
                .is_integer_binding(name.as_str())
                .then(|| integer_binding_as_c_value(name));
        }
        // A resource field with no C type, such as an Integer field, has no
        // C value.
        if let SyntaxTerm::ResourceField(access) = term {
            return (!matches!(access.click_type, Some(ClickType::Program(_))))
                .then(|| "expected a scalar resource field".to_string());
        }
        // Native arithmetic lowers its operands in order, so an operand
        // with no C value refuses it.
        if let SyntaxTerm::Add(left, right)
        | SyntaxTerm::Subtract(left, right)
        | SyntaxTerm::Multiply(left, right)
        | SyntaxTerm::Divide(left, right)
        | SyntaxTerm::Remainder(left, right) = term
        {
            return self
                .refusal_as_c_value(left, typing)
                .or_else(|| self.refusal_as_c_value(right, typing));
        }
        let SyntaxTerm::Call { name, arguments } = term else {
            return None;
        };
        // `with_address(p, word)` is a C value when its operands are.
        if name == crate::surface::WITH_ADDRESS && arguments.len() == 2 {
            return arguments
                .iter()
                .find_map(|argument| self.refusal_as_c_value(argument, typing));
        }
        // A name with no definition, other than a conversion lowering
        // reads itself, is no function lowering can apply.
        let Some(definition) = self.definitions.functions.get(name) else {
            return integer_conversion_target(name)
                .is_none()
                .then(|| format!("unknown function `{name}`"));
        };
        if !AnnotationLowerer::is_slice_operation(name)
            && matches!(lambdas::specialize_call(definition, arguments), Ok(None))
            && arguments.len() != definition.parameters().len()
        {
            return Some(format!(
                "function `{name}` expects {} argument(s), got {}",
                definition.parameters().len(),
                arguments.len()
            ));
        }
        (definition.type_parameters().is_empty()
            && !AnnotationLowerer::is_slice_operation(name)
            && matches!(lambdas::specialize_call(definition, arguments), Ok(None))
            && arguments.len() == definition.parameters().len()
            && definition.return_type().interface_type().is_none())
        .then(|| format!("function `{name}` does not return a C value"))
    }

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
    ///   non-pointer base is that chain (an untyped pointer step is
    ///   refused before this, by `native_surface_term`);
    /// - a call result's pointer element width on either side, then a
    ///   pointer element width on the left, then on the right, makes a
    ///   forward pointer step from that side;
    /// - an operand read through a call's copied parameter steps by the
    ///   pointee of the field type its recorded layout declares;
    /// - anything else is native `Add`.
    ///
    /// A check that fails refuses the term with the error lowering reports.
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
            Err(message) => return SurfaceTerm::Refused { message },
            Ok(Some(width)) => Some(step(left, right, width)),
            Ok(None) => match self.call_pointer_element_width(right, typing) {
                Err(message) => return SurfaceTerm::Refused { message },
                Ok(Some(width)) => Some(step(right, left, width)),
                Ok(None) => match self.contract_pointer_element_width(left, typing) {
                    Err(message) => return SurfaceTerm::Refused { message },
                    Ok(Some(width)) => Some(step(left, right, width)),
                    Ok(None) => match self.contract_pointer_element_width(right, typing) {
                        Err(message) => return SurfaceTerm::Refused { message },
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
        // A copied parameter's pointer field steps by the pointee of the
        // field type its recorded layout declares, left operand first, as
        // lowering reads it.
        let copied_width = |operand: &SyntaxTerm| {
            self.copied_parameter_read_type(operand)
                .and_then(ProgramType::pointee_type)
                .map(ProgramType::byte_width)
        };
        for (pointer, elements) in [(left, right), (right, left)] {
            if let Some(element_width) = copied_width(pointer) {
                return SurfaceTerm::PointerStep {
                    pointer: Box::new(self.native_surface_term(*pointer.clone(), typing)),
                    elements: Box::new(self.native_surface_term(*elements.clone(), typing)),
                    element_width,
                    backward: false,
                };
            }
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

/// The refusal of an Integer binder read as a C value, which has none.
fn integer_binding_as_c_value(name: &str) -> String {
    format!("Integer binding `{name}` is not valid in a C-valued expression")
}

/// The type C gives a native literal, from its value alone, in any scope.
fn native_literal_click_type(term: &SurfaceTerm) -> Option<ClickType> {
    match term {
        SurfaceTerm::IntegerLiteral {
            ty: LeafType::Program(ty),
            ..
        } => Some(ClickType::Program(
            generics::interface_type_from_program_type(*ty),
        )),
        _ => None,
    }
}

/// A field read through the record result of a call, from the program's
/// layout alone, as [`region_result_record_read`] and
/// [`region_result_field`] read it with an execution; `None` for a term
/// that reads no record result's field.
fn layout_result_read(layout: &SourceExecutionLayout, term: &SyntaxTerm) -> Option<SurfaceTerm> {
    let (region, accesses) = region_result_read(term)?;
    let index = match region {
        CodeRegionRef::Path(steps) => {
            match layout.source_path_region(steps, ProgramPointKind::Exit) {
                Ok(index) => index,
                Err(message) => return Some(SurfaceTerm::Refused { message }),
            }
        }
        CodeRegionRef::Region(index) => *index,
        _ => return None,
    };
    let through_pointer = if layout.is_aggregate_result(index) {
        false
    } else if layout.is_pointee_result(index)
        && matches!(accesses.first(), Some(RegionParameterAccess::Field(_)))
    {
        true
    } else {
        return None;
    };
    Some(
        match region_result_field(layout, index, region, &accesses, through_pointer) {
            Ok((offset_bytes, value_type)) => SurfaceTerm::RegionResultField {
                region: region.clone(),
                offset_bytes,
                value_type,
                through_pointer,
            },
            Err(message) => SurfaceTerm::Refused { message },
        },
    )
}

/// How a contract `let` binds its value; see `Elaborator::contract_let_kind`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::surface) enum ContractLetKind {
    Proposition,
    Integer,
    Algebraic(ClickType),
    /// A native value, at its declared or inferred type when known.
    Native(Option<ClickType>),
}
