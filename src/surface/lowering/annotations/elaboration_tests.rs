//! Elaboration from declared types alone (`design/typed-surface.md`).
//!
//! Each test builds an `Elaborator` from declarations and a typing
//! environment over `NoOuterNames`, with no lowerer and no lowering context,
//! and checks the Surface it gives. The declarations hold no kernel state.
use super::typing_environment::NoOuterNames;
use super::*;
use crate::surface::typed_surface::{
    ArithmeticKind, ArithmeticOperator, ComparisonKind, LeafType, Quantifier,
};

/// Click binders with their declared types, and C parameters with theirs.
struct Declared {
    binders: Vec<(&'static str, ClickType)>,
    c_parameters: Vec<(&'static str, ProgramType)>,
}

/// A pointer parameter's declared element: its type and its width.
type PointerElementDeclaration = (&'static str, ProgramType, u32);

impl Declared {
    fn elaborate<'s>(&self, proposition: &'s SyntaxProposition) -> SurfaceProposition<'s> {
        self.run(|elaborator, typing| elaborator.elaborate_proposition(proposition, typing))
    }

    fn elaborate_clause<'s>(&self, proposition: &'s SyntaxProposition) -> SurfaceProposition<'s> {
        self.run(|elaborator, typing| elaborator.elaborate_clause(proposition, typing))
    }

    fn elaborate_comparison(
        &self,
        left: SyntaxTerm,
        operator: ComparisonOperator,
        right: SyntaxTerm,
    ) -> Result<SurfaceProposition<'static>, String> {
        self.run(|elaborator, typing| {
            elaborator.elaborate_comparison(&left, operator, &right, typing)
        })
    }

    fn run<T>(&self, elaborate: impl FnOnce(&Elaborator<'_>, &TypingEnvironment<'_>) -> T) -> T {
        self.run_with_pointer_elements(&[], elaborate)
    }

    fn run_with_pointer_elements<T>(
        &self,
        pointer_elements: &[PointerElementDeclaration],
        elaborate: impl FnOnce(&Elaborator<'_>, &TypingEnvironment<'_>) -> T,
    ) -> T {
        self.run_in(pointer_elements, None, elaborate)
    }

    /// Elaborate in the scope a clause lowered in `context` is written in,
    /// as a proof driver does before lowering it.
    fn run_in_context<T>(
        &self,
        context: &SpecElaborationContext,
        elaborate: impl FnOnce(&Elaborator<'_>, &TypingEnvironment<'_>) -> T,
    ) -> T {
        self.run_in(&[], Some(context), elaborate)
    }

    fn run_in<T>(
        &self,
        pointer_elements: &[PointerElementDeclaration],
        context: Option<&SpecElaborationContext>,
        elaborate: impl FnOnce(&Elaborator<'_>, &TypingEnvironment<'_>) -> T,
    ) -> T {
        let predicates = PredicateEnvironment::new(&[]);
        let functions = ClickFunctionEnvironment::new(&[]);
        let elaborator = Elaborator {
            declarations: Declarations {
                source_bindings: None,
                entry_state: None,
                result_type: ProgramType::Int32,
                entry_values: Default::default(),
                local_type_state: None,
                global_declarations: None,
                program_parameter_types: Arc::new(
                    self.c_parameters
                        .iter()
                        .map(|(name, ty)| (name.to_string(), *ty))
                        .collect(),
                ),
                pointer_element_types: Arc::new(
                    pointer_elements
                        .iter()
                        .map(|(name, element, _)| (name.to_string(), *element))
                        .collect(),
                ),
                parameter_pointer_element_widths: Arc::new(
                    pointer_elements
                        .iter()
                        .map(|(name, _, width)| (name.to_string(), *width))
                        .collect(),
                ),
                spelled_local_types: Default::default(),
                aggregate_parameters: Default::default(),
                statement_declarations: None,
                parameter_pointer_structs: Default::default(),
                result_pointer_struct: None,
                click_parameter_types: Default::default(),
            },
            definitions: SpecDefinitions::new(&predicates, &functions),
            retained_states: None,
            capture_referenced_names: None,
            type_inference_failure: Default::default(),
        };
        let scope = context.map(|context| {
            super::declared_scope::DeclaredScope::of_context(
                &elaborator.declarations,
                context,
                None,
            )
        });
        let mut typing = match &scope {
            Some(scope) => TypingEnvironment::in_scope(scope),
            None => TypingEnvironment::in_scope(&NoOuterNames),
        };
        for (name, declared) in &self.binders {
            typing.declare(*name, declared.clone());
        }
        elaborate(&elaborator, &typing)
    }
}

fn binder(name: &str) -> SyntaxTerm {
    SyntaxTerm::Binding(name.into())
}

fn c_variable(name: &str) -> SyntaxTerm {
    SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.into()))
}

fn literal(text: &str) -> SyntaxTerm {
    SyntaxTerm::IntegerLiteral(text.into())
}

fn integer_name(name: &str) -> SurfaceTerm {
    SurfaceTerm::Name {
        name: name.into(),
        ty: LeafType::Integer,
    }
}

fn program_literal(text: &str, ty: ProgramType) -> SurfaceTerm {
    SurfaceTerm::IntegerLiteral {
        text: text.into(),
        ty: LeafType::Program(ty),
    }
}

#[test]
fn integer_binders_elaborate_to_an_integer_comparison_of_integer_arithmetic() {
    let declared = Declared {
        binders: vec![("n", ClickType::Integer), ("m", ClickType::Integer)],
        c_parameters: vec![],
    };
    let surface = declared.elaborate_comparison(
        SyntaxTerm::Add(Box::new(binder("n")), Box::new(literal("1"))),
        ComparisonOperator::LessEqual,
        binder("m"),
    );
    assert_eq!(
        surface,
        Ok(SurfaceProposition::Comparison {
            kind: ComparisonKind::Integer,
            left: SurfaceTerm::Binary {
                op: ArithmeticOperator::Add,
                kind: ArithmeticKind::Integer,
                left: Box::new(integer_name("n")),
                right: Box::new(SurfaceTerm::IntegerLiteral {
                    text: "1".into(),
                    ty: LeafType::Integer,
                }),
            },
            operator: ComparisonOperator::LessEqual,
            right: integer_name("m"),
        })
    );
}

#[test]
fn c_parameters_elaborate_to_a_native_comparison_at_their_declared_types() {
    let declared = Declared {
        binders: vec![],
        c_parameters: vec![("x", ProgramType::Int32), ("y", ProgramType::Int64)],
    };
    let surface = declared.elaborate_comparison(
        SyntaxTerm::Multiply(Box::new(c_variable("x")), Box::new(literal("2"))),
        ComparisonOperator::Equal,
        literal("6"),
    );
    assert_eq!(
        surface,
        Ok(SurfaceProposition::Comparison {
            kind: ComparisonKind::Native,
            left: SurfaceTerm::Binary {
                op: ArithmeticOperator::Multiply,
                kind: ArithmeticKind::Native,
                left: Box::new(SurfaceTerm::Name {
                    name: "x".into(),
                    ty: LeafType::Program(ProgramType::Int32),
                }),
                right: Box::new(program_literal("2", ProgramType::Int32)),
            },
            operator: ComparisonOperator::Equal,
            right: program_literal("6", ProgramType::Int32),
        })
    );
    // C types an unsuffixed constant by its value: one past `int32` is an
    // `int64`.
    let surface = declared.elaborate_comparison(
        c_variable("y"),
        ComparisonOperator::LessThan,
        literal("3000000000"),
    );
    assert_eq!(
        surface,
        Ok(SurfaceProposition::Comparison {
            kind: ComparisonKind::Native,
            left: SurfaceTerm::Name {
                name: "y".into(),
                ty: LeafType::Program(ProgramType::Int64),
            },
            operator: ComparisonOperator::LessThan,
            right: program_literal("3000000000", ProgramType::Int64),
        })
    );
}

#[test]
fn an_integer_binder_compared_with_a_c_value_is_refused() {
    let declared = Declared {
        binders: vec![("n", ClickType::Integer)],
        c_parameters: vec![("x", ProgramType::Int32)],
    };
    assert_eq!(
        declared.elaborate_comparison(binder("n"), ComparisonOperator::Equal, c_variable("x")),
        Err("mathematical Integer expressions cannot be compared with C values".to_string())
    );
}

#[test]
fn algebraic_binders_elaborate_to_an_algebraic_equality_and_refuse_ordering() {
    let list = ClickType::Algebraic(AlgebraicTypeApplication::concrete("List"));
    let declared = Declared {
        binders: vec![("a", list.clone()), ("b", list)],
        c_parameters: vec![],
    };
    assert_eq!(
        declared.elaborate_comparison(binder("a"), ComparisonOperator::Equal, binder("b")),
        Ok(SurfaceProposition::Comparison {
            kind: ComparisonKind::Algebraic,
            left: SurfaceTerm::AlgebraicName {
                name: "a".to_string(),
                algebraic_type: AlgebraicTypeApplication::concrete("List"),
            },
            operator: ComparisonOperator::Equal,
            right: SurfaceTerm::AlgebraicName {
                name: "b".to_string(),
                algebraic_type: AlgebraicTypeApplication::concrete("List"),
            },
        })
    );
    assert_eq!(
        declared.elaborate_comparison(binder("a"), ComparisonOperator::LessThan, binder("b")),
        Err("algebraic values support only `==` and `!=` comparisons".to_string())
    );
}

#[test]
fn connectives_elaborate_around_each_comparison_and_a_refused_one_carries_its_reason() {
    let declared = Declared {
        binders: vec![("n", ClickType::Integer)],
        c_parameters: vec![("x", ProgramType::Int32)],
    };
    let refused = SyntaxProposition::Comparison {
        left: binder("n"),
        operator: ComparisonOperator::Equal,
        right: c_variable("x"),
    };
    let proposition = SyntaxProposition::And(
        Box::new(SyntaxProposition::Comparison {
            left: binder("n"),
            operator: ComparisonOperator::GreaterThan,
            right: literal("0"),
        }),
        Box::new(SyntaxProposition::Not(Box::new(refused))),
    );
    let SurfaceProposition::And(left, right) = declared.elaborate(&proposition) else {
        panic!("a conjunction elaborates to a conjunction");
    };
    assert_eq!(
        *left,
        SurfaceProposition::Comparison {
            kind: ComparisonKind::Integer,
            left: integer_name("n"),
            operator: ComparisonOperator::GreaterThan,
            right: SurfaceTerm::IntegerLiteral {
                text: "0".into(),
                ty: LeafType::Integer,
            },
        }
    );
    // Lowering reaches the refused comparison and reports its reason there.
    assert_eq!(
        *right,
        SurfaceProposition::Not(Box::new(SurfaceProposition::Refused {
            message: "mathematical Integer expressions cannot be compared with C values"
                .to_string(),
        }))
    );
}

#[test]
fn a_step_through_an_untyped_pointer_parameter_is_refused_with_its_reason() {
    // Elaboration refuses `p - 1` for a `Pointer` `p` from its declared type
    // alone: the step has no pointee type, so it is `Refused` with the reason
    // lowering reports where it reaches it.
    let declared = Declared {
        binders: vec![],
        c_parameters: vec![("p", ProgramType::Pointer)],
    };
    let step = SyntaxTerm::Subtract(Box::new(c_variable("p")), Box::new(literal("1")));
    let Ok(SurfaceProposition::Comparison { kind, left, .. }) =
        declared.elaborate_comparison(step, ComparisonOperator::Equal, c_variable("p"))
    else {
        panic!("a pointer comparison elaborates to a comparison");
    };
    assert_eq!(kind, ComparisonKind::Native);
    let SurfaceTerm::Refused { message } = left else {
        panic!("the untyped pointer step is refused: {left:?}");
    };
    assert!(message.contains("has no pointee type"), "{message}");
}

#[test]
fn a_step_of_a_pointer_parameter_is_a_pointer_step_by_its_declared_element_width() {
    // `p + 1` for an `int32 *` parameter steps by the declared 4-byte
    // element, decided by elaboration from the declaration with no lowerer.
    let declared = Declared {
        binders: vec![],
        c_parameters: vec![("p", ProgramType::Int32Pointer)],
    };
    let step = SyntaxTerm::Add(Box::new(c_variable("p")), Box::new(literal("1")));
    let surface = declared.run_with_pointer_elements(
        &[("p", ProgramType::Int32, 4)],
        |elaborator, typing| {
            elaborator.elaborate_comparison(
                &step,
                ComparisonOperator::Equal,
                &c_variable("p"),
                typing,
            )
        },
    );
    let Ok(SurfaceProposition::Comparison { kind, left, .. }) = surface else {
        panic!("a pointer comparison elaborates to a comparison");
    };
    assert_eq!(kind, ComparisonKind::Native);
    assert_eq!(
        left,
        SurfaceTerm::PointerStep {
            pointer: Box::new(SurfaceTerm::Name {
                name: "p".into(),
                ty: LeafType::Program(ProgramType::Int32Pointer),
            }),
            elements: Box::new(program_literal("1", ProgramType::Int32)),
            element_width: 4,
            backward: false,
        }
    );
}

#[test]
fn a_quantifier_body_elaborates_with_its_binder_declared() {
    // `forall i: Integer. i + 1 > i` with no outer names: the body's
    // comparison is an Integer comparison because the binder is declared an
    // Integer, not because lowering bound it.
    let declared = Declared {
        binders: vec![],
        c_parameters: vec![],
    };
    let body = SyntaxProposition::Comparison {
        left: SyntaxTerm::Add(Box::new(binder("i")), Box::new(literal("1"))),
        operator: ComparisonOperator::GreaterThan,
        right: binder("i"),
    };
    let quantifier = SyntaxProposition::ForAll {
        click_type: ClickType::Integer,
        name: "i".into(),
        written_name: None,
        body: Box::new(body),
    };
    let SurfaceProposition::Quantified {
        quantifier: Quantifier::All,
        name,
        click_type,
        body,
        ..
    } = declared.elaborate_clause(&quantifier)
    else {
        panic!("a quantifier elaborates to a quantified Surface proposition");
    };
    assert_eq!(name, SurfaceBinder::from("i"));
    assert_eq!(click_type, ClickType::Integer);
    let SurfaceProposition::Comparison { kind, right, .. } = *body else {
        panic!("the body elaborates to a comparison");
    };
    assert_eq!(kind, ComparisonKind::Integer);
    assert_eq!(right, integer_name("i"));
    // The connective-only elaboration leaves the quantifier for lowering.
    assert_eq!(
        declared.elaborate(&quantifier),
        SurfaceProposition::Untyped(std::borrow::Cow::Borrowed(&quantifier))
    );
}

#[test]
fn a_range_with_a_uint64_endpoint_ranges_over_uint64() {
    // `forall k in 0..n` for a `uint64` parameter `n`: the item is a
    // `uint64`, as lowering binds it, and the body sees it at that type.
    let declared = Declared {
        binders: vec![],
        c_parameters: vec![("n", ProgramType::UInt64)],
    };
    let range = SyntaxProposition::RangeAll {
        start: literal("0"),
        end: c_variable("n"),
        item: "k".into(),
        written_item: None,
        body: Box::new(SyntaxProposition::Comparison {
            left: c_variable("k"),
            operator: ComparisonOperator::LessThan,
            right: c_variable("n"),
        }),
    };
    let SurfaceProposition::Range {
        quantifier: Quantifier::All,
        item_type,
        body,
        ..
    } = declared.elaborate_clause(&range)
    else {
        panic!("a range elaborates to a range Surface proposition");
    };
    assert_eq!(item_type, ProgramType::UInt64);
    let SurfaceProposition::Comparison { kind, left, .. } = *body else {
        panic!("the body elaborates to a comparison");
    };
    assert_eq!(kind, ComparisonKind::Native);
    // A binder spelled as a C name is read at the type its binder declares.
    assert_eq!(
        left,
        SurfaceTerm::Name {
            name: "k".into(),
            ty: LeafType::Program(ProgramType::UInt64),
        }
    );
}

#[test]
fn a_state_reference_types_its_operand_where_it_is_read() {
    let declared = Declared {
        binders: vec![],
        c_parameters: vec![("x", ProgramType::Int32)],
    };
    let entry = ProgramPointSelector::ProgramPoint(ProgramPointRef {
        region: CodeRegionRef::Function,
        kind: ProgramPointKind::Entry,
    });
    let surface = declared.elaborate_comparison(
        SyntaxTerm::Old(Box::new(c_variable("x"))),
        ComparisonOperator::Equal,
        SyntaxTerm::At {
            selector: entry.clone(),
            expression: Box::new(c_variable("x")),
        },
    );
    let x = || {
        Box::new(SurfaceTerm::Name {
            name: "x".into(),
            ty: LeafType::Program(ProgramType::Int32),
        })
    };
    // With no recorded state for the point here, the operand is typed in
    // this scope: its names' types do not depend on the point.
    assert_eq!(
        surface,
        Ok(SurfaceProposition::Comparison {
            kind: ComparisonKind::Native,
            left: SurfaceTerm::Old { operand: x() },
            operator: ComparisonOperator::Equal,
            right: SurfaceTerm::At {
                selector: entry,
                operand: x(),
            },
        })
    );
}

#[test]
fn an_integer_state_reference_keeps_the_clauses_binders() {
    let declared = Declared {
        binders: vec![("n", ClickType::Integer)],
        c_parameters: vec![],
    };
    let surface = declared.elaborate_comparison(
        SyntaxTerm::Old(Box::new(binder("n"))),
        ComparisonOperator::LessEqual,
        literal("1"),
    );
    // The binder stays in scope inside `old(..)`, as lowering keeps its
    // value there.
    assert_eq!(
        surface,
        Ok(SurfaceProposition::Comparison {
            kind: ComparisonKind::Integer,
            left: SurfaceTerm::Old {
                operand: Box::new(integer_name("n")),
            },
            operator: ComparisonOperator::LessEqual,
            right: SurfaceTerm::IntegerLiteral {
                text: "1".into(),
                ty: LeafType::Integer,
            },
        })
    );
}

#[test]
fn an_at_proposition_elaborates_its_body_where_it_is_read() {
    let declared = Declared {
        binders: vec![],
        c_parameters: vec![("x", ProgramType::Int32)],
    };
    let entry = ProgramPointSelector::ProgramPoint(ProgramPointRef {
        region: CodeRegionRef::Function,
        kind: ProgramPointKind::Entry,
    });
    let proposition = SyntaxProposition::At {
        selector: entry.clone(),
        proposition: Box::new(SyntaxProposition::Comparison {
            left: c_variable("x"),
            operator: ComparisonOperator::Equal,
            right: literal("3"),
        }),
    };
    assert_eq!(
        declared.elaborate_clause(&proposition),
        SurfaceProposition::At {
            selector: entry,
            body: Box::new(SurfaceProposition::Comparison {
                kind: ComparisonKind::Native,
                left: SurfaceTerm::Name {
                    name: "x".into(),
                    ty: LeafType::Program(ProgramType::Int32),
                },
                operator: ComparisonOperator::Equal,
                right: program_literal("3", ProgramType::Int32),
            }),
            syntax: std::borrow::Cow::Borrowed(&proposition),
        }
    );
}

#[test]
fn an_element_of_a_pointer_parameter_is_read_at_its_declared_element_type() {
    // `p[1] == 3` for an `int32 *` parameter reads an `int32` element,
    // decided by elaboration from the declaration with no lowerer.
    let declared = Declared {
        binders: vec![],
        c_parameters: vec![("p", ProgramType::Int32Pointer)],
    };
    let element = SyntaxTerm::Index(Box::new(c_variable("p")), Box::new(literal("1")));
    let surface = declared.run_with_pointer_elements(
        &[("p", ProgramType::Int32, 4)],
        |elaborator, typing| {
            elaborator.elaborate_comparison(
                &element,
                ComparisonOperator::Equal,
                &literal("3"),
                typing,
            )
        },
    );
    let Ok(SurfaceProposition::Comparison { kind, left, .. }) = surface else {
        panic!("an element comparison elaborates to a comparison");
    };
    assert_eq!(kind, ComparisonKind::Native);
    assert_eq!(
        left,
        SurfaceTerm::Element {
            array: crate::surface::SurfaceArray::Name("p".into()),
            index: Box::new(program_literal("1", ProgramType::Int32)),
            element: ProgramType::Int32,
        }
    );
}

#[test]
fn an_element_of_an_entry_array_is_read_from_the_entry_array() {
    // `old(p)[i] == 3`: the array is read at the entry, at the element type
    // `p`'s declaration gives, and the index `i` in the current state.
    let declared = Declared {
        binders: vec![],
        c_parameters: vec![("p", ProgramType::Int32Pointer), ("i", ProgramType::Int32)],
    };
    let element = SyntaxTerm::Index(
        Box::new(SyntaxTerm::Old(Box::new(c_variable("p")))),
        Box::new(c_variable("i")),
    );
    let surface = declared.run_with_pointer_elements(
        &[("p", ProgramType::Int32, 4)],
        |elaborator, typing| {
            elaborator.elaborate_comparison(
                &element,
                ComparisonOperator::Equal,
                &literal("3"),
                typing,
            )
        },
    );
    let Ok(SurfaceProposition::Comparison { left, .. }) = surface else {
        panic!("an element comparison elaborates to a comparison");
    };
    assert_eq!(
        left,
        SurfaceTerm::Element {
            array: crate::surface::SurfaceArray::Old(Box::new(crate::surface::SurfaceArray::Name(
                "p".into()
            ))),
            index: Box::new(SurfaceTerm::Name {
                name: "i".into(),
                ty: LeafType::Program(ProgramType::Int32),
            }),
            element: ProgramType::Int32,
        }
    );
}

#[test]
fn an_element_of_a_stepped_array_steps_by_its_declared_element() {
    // `(p + 1)[0] == 3`: the array is `p` moved by one `int32` element.
    let declared = Declared {
        binders: vec![],
        c_parameters: vec![("p", ProgramType::Int32Pointer)],
    };
    let element = SyntaxTerm::Index(
        Box::new(SyntaxTerm::Add(
            Box::new(c_variable("p")),
            Box::new(literal("1")),
        )),
        Box::new(literal("0")),
    );
    let surface = declared.run_with_pointer_elements(
        &[("p", ProgramType::Int32, 4)],
        |elaborator, typing| {
            elaborator.elaborate_comparison(
                &element,
                ComparisonOperator::Equal,
                &literal("3"),
                typing,
            )
        },
    );
    let Ok(SurfaceProposition::Comparison { left, .. }) = surface else {
        panic!("an element comparison elaborates to a comparison");
    };
    assert_eq!(
        left,
        SurfaceTerm::Element {
            array: crate::surface::SurfaceArray::Step {
                array: Box::new(crate::surface::SurfaceArray::Name("p".into())),
                elements: Box::new(program_literal("1", ProgramType::Int32)),
                backward: false,
            },
            index: Box::new(program_literal("0", ProgramType::Int32)),
            element: ProgramType::Int32,
        }
    );
}

#[test]
fn a_definedness_proposition_elaborates_its_native_operand() {
    // `defined(p[1])` for an `int32 *` parameter: the operand is typed as a
    // native comparison's operand is.
    let declared = Declared {
        binders: vec![],
        c_parameters: vec![("p", ProgramType::Int32Pointer)],
    };
    let proposition = SyntaxProposition::Defined {
        expression: SyntaxTerm::Index(Box::new(c_variable("p")), Box::new(literal("1"))),
    };
    let surface = declared
        .run_with_pointer_elements(&[("p", ProgramType::Int32, 4)], |elaborator, typing| {
            elaborator.elaborate_clause(&proposition, typing)
        });
    assert_eq!(
        surface,
        SurfaceProposition::Defined {
            operand: SurfaceTerm::Element {
                array: crate::surface::SurfaceArray::Name("p".into()),
                index: Box::new(program_literal("1", ProgramType::Int32)),
                element: ProgramType::Int32,
            },
        }
    );
}

#[test]
fn a_field_of_a_pointer_parameter_is_the_read_the_front_end_resolved() {
    // `pool->capacity == 3` for a pointer parameter `pool`: elaboration
    // types the field read as the load the front end resolved.
    let declared = Declared {
        binders: vec![],
        c_parameters: vec![("pool", ProgramType::Int32Pointer)],
    };
    let read = ProgramExpression::Load(Box::new(ProgramExpression::Variable("pool".into())));
    let field = SyntaxTerm::Field {
        pointee_struct: None,
        base: Box::new(c_variable("pool")),
        field: "capacity".into(),
        field_type: None,
        lowered: read.clone(),
        offset_bytes: 4.into(),
    };
    let Ok(SurfaceProposition::Comparison { kind, left, .. }) =
        declared.elaborate_comparison(field, ComparisonOperator::Equal, literal("3"))
    else {
        panic!("a field comparison elaborates to a comparison");
    };
    assert_eq!(kind, ComparisonKind::Native);
    assert_eq!(left, SurfaceTerm::Field { read });
}

#[test]
fn a_field_of_a_type_parameter_value_is_the_read_the_front_end_resolved() {
    // `x.value == 3` for `x: T`, as `Box::new<T>`'s `*result == x` reads
    // at a struct `T`: a struct-valued parameter is the pointer to its
    // storage, so the field is the load the front end resolved, as it is
    // where the clause is lowered.
    let parameter = crate::kernel::TypeParameterName::intern("FieldReadT");
    let declared = Declared {
        binders: vec![(
            "x",
            ClickType::Program(crate::languages::interface::InterfaceType::Parameter(
                parameter,
            )),
        )],
        c_parameters: vec![("x", ProgramType::Parameter(parameter))],
    };
    let read = ProgramExpression::Load(Box::new(ProgramExpression::Variable("x".into())));
    let field = SyntaxTerm::Field {
        pointee_struct: None,
        base: Box::new(c_variable("x")),
        field: "value".into(),
        field_type: None,
        lowered: read.clone(),
        offset_bytes: 0.into(),
    };
    let Ok(SurfaceProposition::Comparison { left, .. }) =
        declared.elaborate_comparison(field, ComparisonOperator::Equal, literal("3"))
    else {
        panic!("a field comparison elaborates to a comparison");
    };
    assert_eq!(left, SurfaceTerm::Field { read });
}

#[test]
fn a_conversion_to_integer_reads_its_operand_as_elaboration_types_it() {
    // `to_integer(x) <= n`: `x` an `int32` parameter is the machine integer
    // it reads, and `to_integer(n)` of the Integer `n` is `n` itself.
    let declared = Declared {
        binders: vec![("n", ClickType::Integer)],
        c_parameters: vec![("x", ProgramType::Int32)],
    };
    let to_integer = |argument| SyntaxTerm::Call {
        name: "to_integer".into(),
        arguments: vec![argument],
    };
    let surface = declared.elaborate_comparison(
        to_integer(c_variable("x")),
        ComparisonOperator::LessEqual,
        to_integer(binder("n")),
    );
    assert_eq!(
        surface,
        Ok(SurfaceProposition::Comparison {
            kind: ComparisonKind::Integer,
            left: SurfaceTerm::ToInteger {
                operand: Box::new(SurfaceTerm::Name {
                    name: "x".into(),
                    ty: LeafType::Program(ProgramType::Int32),
                }),
                native: true,
            },
            operator: ComparisonOperator::LessEqual,
            right: SurfaceTerm::ToInteger {
                operand: Box::new(integer_name("n")),
                native: false,
            },
        })
    );
}

#[test]
fn a_truncating_division_divides_integer_operands() {
    // `truncating_quotient(n, 2) == m`: both operands are Integers.
    let declared = Declared {
        binders: vec![("n", ClickType::Integer), ("m", ClickType::Integer)],
        c_parameters: vec![],
    };
    let surface = declared.elaborate_comparison(
        SyntaxTerm::Call {
            name: "truncating_quotient".into(),
            arguments: vec![binder("n"), literal("2")],
        },
        ComparisonOperator::Equal,
        binder("m"),
    );
    let Ok(SurfaceProposition::Comparison { kind, left, .. }) = surface else {
        panic!("an Integer comparison elaborates to a comparison");
    };
    assert_eq!(kind, ComparisonKind::Integer);
    assert_eq!(
        left,
        SurfaceTerm::Truncating {
            remainder: false,
            left: Box::new(integer_name("n")),
            right: Box::new(SurfaceTerm::IntegerLiteral {
                text: "2".into(),
                ty: LeafType::Integer,
            }),
        }
    );
}

#[test]
fn a_conversion_to_a_machine_integer_converts_its_integer_operand() {
    // `to_int32(n) == x`: a native comparison of the machine integer the
    // Integer `n` converts to.
    let declared = Declared {
        binders: vec![("n", ClickType::Integer)],
        c_parameters: vec![("x", ProgramType::Int32)],
    };
    let surface = declared.elaborate_comparison(
        SyntaxTerm::Call {
            name: "to_int32".into(),
            arguments: vec![binder("n")],
        },
        ComparisonOperator::Equal,
        c_variable("x"),
    );
    let Ok(SurfaceProposition::Comparison { kind, left, .. }) = surface else {
        panic!("a native comparison elaborates to a comparison");
    };
    assert_eq!(kind, ComparisonKind::Native);
    assert_eq!(
        left,
        SurfaceTerm::ToMachine {
            operand: Box::new(integer_name("n")),
            destination: crate::kernel::MachineIntegerType::from_program_type(ProgramType::Int32)
                .expect("int32 is a machine integer"),
        }
    );
}

#[test]
fn a_resolved_c_constant_is_read_as_the_front_end_resolved_it() {
    // `x == 0u64` with the constant resolved by the front end: elaboration
    // types it as that C expression.
    let declared = Declared {
        binders: vec![],
        c_parameters: vec![("x", ProgramType::UInt64)],
    };
    let constant = crate::kernel::program_expression::uint64_literal(0);
    let Ok(SurfaceProposition::Comparison { right, .. }) = declared.elaborate_comparison(
        c_variable("x"),
        ComparisonOperator::Equal,
        SyntaxTerm::ProgramExpression(constant.clone()),
    ) else {
        panic!("a native comparison elaborates to a comparison");
    };
    assert_eq!(
        right,
        SurfaceTerm::Program {
            expression: constant
        }
    );
}

#[test]
fn a_cast_of_a_native_operand_casts_its_typed_operand() {
    // `(int64)x == y` for `int32` `x`: the cast of the typed name.
    let declared = Declared {
        binders: vec![],
        c_parameters: vec![("x", ProgramType::Int32), ("y", ProgramType::Int64)],
    };
    let cast = SyntaxTerm::CUnary {
        operand: Box::new(c_variable("x")),
        lowered: ProgramExpression::Cast {
            expression: Box::new(ProgramExpression::Variable("x".into())),
            target_type: ProgramType::Int64,
            integer_mode: Default::default(),
            pointee_struct: None,
            pointee_struct_size: None,
            pointee_volatile: false,
            pointee_constant: false,
            explicit_qualification: false,
        },
    };
    let Ok(SurfaceProposition::Comparison { left, .. }) =
        declared.elaborate_comparison(cast, ComparisonOperator::Equal, c_variable("y"))
    else {
        panic!("a native comparison elaborates to a comparison");
    };
    assert_eq!(
        left,
        SurfaceTerm::Cast {
            operand: Box::new(SurfaceTerm::Name {
                name: "x".into(),
                ty: LeafType::Program(ProgramType::Int32),
            }),
            target_type: ProgramType::Int64,
            integer_mode: Default::default(),
        }
    );
}

#[test]
fn a_range_fold_ending_at_a_uint64_cast_ranges_over_uint64() {
    // `(0..(uint64)x).fold(0, |acc, k| acc)`, as an unfolded call
    // `total(lo, hi + 1u64)` gives it: the cast endpoint has the type it
    // names, so the fold is typed and ranges over `uint64`.
    let declared = Declared {
        binders: vec![],
        c_parameters: vec![("x", ProgramType::Int32)],
    };
    let end = SyntaxTerm::CUnary {
        operand: Box::new(c_variable("x")),
        lowered: ProgramExpression::Cast {
            expression: Box::new(ProgramExpression::Variable("x".into())),
            target_type: ProgramType::UInt64,
            integer_mode: Default::default(),
            pointee_struct: None,
            pointee_struct_size: None,
            pointee_volatile: false,
            pointee_constant: false,
            explicit_qualification: false,
        },
    };
    let fold = SyntaxTerm::RangeFold {
        start: Box::new(literal("0")),
        end: Box::new(end),
        initial: Box::new(literal("0")),
        accumulator: "acc".into(),
        item: "k".into(),
        body: Box::new(binder("acc")),
    };
    let surface = declared.run(|elaborator, typing| elaborator.integer_surface_term(fold, typing));
    let SurfaceTerm::RangeFold { index, end, .. } = surface else {
        panic!("the fold elaborates to a range fold, not {surface:?}");
    };
    assert_eq!(index, crate::surface::typed_surface::RangeFoldIndex::UInt64);
    assert!(matches!(
        *end,
        SurfaceTerm::Cast {
            target_type: ProgramType::UInt64,
            ..
        }
    ));
}

#[test]
fn a_bool_value_claimed_as_a_proposition_is_its_comparison_with_true() {
    // `flag` for a `bool` parameter is `flag == true`; a written `true` is
    // that truth value.
    // The harness's typing has no outer scope, so the name's type is
    // declared there as the declared scope would give it.
    let declared = Declared {
        binders: vec![("flag", ClickType::Program(InterfaceType::Bool))],
        c_parameters: vec![("flag", ProgramType::Bool)],
    };
    let flag = SyntaxProposition::Value(c_variable("flag"));
    let Some(SurfaceProposition::Comparison { kind, left, .. }) = Some(declared.elaborate(&flag))
    else {
        panic!("a bool value elaborates to a comparison");
    };
    assert_eq!(kind, ComparisonKind::Native);
    assert_eq!(
        left,
        SurfaceTerm::Name {
            name: "flag".into(),
            ty: LeafType::Program(ProgramType::Bool),
        }
    );
    let truth = SyntaxProposition::Value(crate::surface::bool_literal(true));
    assert_eq!(declared.elaborate(&truth), SurfaceProposition::Truth(true));
}

#[test]
fn a_declared_elaboration_refines_a_lowering_context_that_knows_less() {
    // The declarations may type what the lowering context leaves Untyped,
    // but where both type a construct they must agree.
    let x = SurfaceTerm::Name {
        name: "x".into(),
        ty: LeafType::Program(ProgramType::Int32),
    };
    let comparison = |left: SurfaceTerm, kind| SurfaceProposition::Comparison {
        kind,
        left,
        operator: ComparisonOperator::Equal,
        right: program_literal("3", ProgramType::Int32),
    };
    let typed = comparison(x.clone(), ComparisonKind::Native);
    let untyped_operand = comparison(
        SurfaceTerm::Untyped(c_variable("x")),
        ComparisonKind::Native,
    );
    let syntax = SyntaxProposition::Value(c_variable("x"));
    let untyped = SurfaceProposition::Untyped(std::borrow::Cow::Borrowed(&syntax));
    assert!(typed.refines(&untyped_operand));
    assert!(typed.refines(&untyped));
    assert!(typed.refines(&typed));
    assert!(!untyped_operand.refines(&typed));
    assert!(!typed.refines(&comparison(x, ComparisonKind::Integer)));
}

#[test]
fn generated_let_binders_refine_up_to_a_consistent_renaming() {
    // Each elaboration draws generated binders from a process-wide counter,
    // so one `let` elaborated twice binds different identities. Its body's
    // references follow the pairing its binder makes.
    use crate::kernel::{BindingName, GeneratedBinderId};
    use crate::surface::SurfaceBinder;
    let ids = [GeneratedBinderId::fresh(), GeneratedBinderId::fresh()];
    let reference = |id: GeneratedBinderId| SurfaceTerm::Program {
        expression: ProgramExpression::Variable(BindingName::Generated(id)),
    };
    let let_of = |bound: GeneratedBinderId, read: GeneratedBinderId| SurfaceTerm::NativeLet {
        name: SurfaceBinder::Generated(bound),
        click_type: None,
        value: Box::new(crate::surface::typed_surface::SurfaceLetValue::Native {
            term: program_literal("3", ProgramType::Int32),
            click_type: None,
        }),
        body: Box::new(reference(read)),
    };
    let comparison = |left: SurfaceTerm| SurfaceProposition::Comparison {
        kind: ComparisonKind::Native,
        left,
        operator: ComparisonOperator::Equal,
        right: program_literal("3", ProgramType::Int32),
    };
    let stored = comparison(let_of(ids[0], ids[0]));
    assert!(stored.refines(&comparison(let_of(ids[1], ids[1]))));
    // A body that reads another binder than the one its `let` paired.
    assert!(!stored.refines(&comparison(let_of(ids[1], ids[0]))));
}

/// `program::iterations` names the C binding even where the clause's
/// context binds a Click Integer of that spelling, such as a loop's pass
/// count: it is typed by the C declaration, as the lowering context types it
/// from the program value it binds.
#[test]
fn a_program_binding_is_typed_beside_a_click_integer_of_its_spelling() {
    let declared = Declared {
        binders: vec![],
        c_parameters: vec![("iterations", ProgramType::Int32)],
    };
    let mut context = SpecElaborationContext::default();
    context.integer_values.insert(
        "iterations",
        crate::kernel::SpecIntegerExpression::Term(crate::kernel::IntegerTerm::var(Variable(
            1_904_001,
        ))),
    );
    let left = SyntaxTerm::ProgramBinding("iterations".into());
    let right = literal("3");
    let surface = declared.run_in_context(&context, |elaborator, typing| {
        elaborator.elaborate_comparison(&left, ComparisonOperator::LessEqual, &right, typing)
    });
    assert!(
        matches!(
            &surface,
            Ok(SurfaceProposition::Comparison {
                left: SurfaceTerm::ProgramBinding { name, ty: ProgramType::Int32 },
                ..
            }) if name == "iterations"
        ),
        "{surface:?}"
    );
}

/// C pointer arithmetic uses the static type, so a local declared
/// `struct rb_node *` steps by its struct in the lowering context and in the
/// declared scope alike, whatever its value was made from: rbtree's
/// `parent = __rb_parent(pc)` makes it from an integer, and a lowering
/// context that read the value stepped by the four-byte carrier.
#[test]
fn a_c_pointer_local_steps_by_its_declared_struct_in_every_scope() {
    let owner = crate::kernel::LocalFunctionId::new(None, "erase".into());
    let parent = crate::kernel::LocalBindingId::new(owner, false, 2, Some("parent".into()));
    parent.initialize_program_type(ProgramType::Int32Pointer);
    parent.initialize_struct_name("rb_node");
    let name = crate::kernel::BindingName::Local(parent);
    let expected = Some(crate::surface::PointerElement::Struct("rb_node".into()));
    let context = SpecElaborationContext::default();
    assert_eq!(
        typing_environment::TypeScope::bound_pointer_element(&context, &name),
        expected
    );
    let declared = Declared {
        binders: vec![],
        c_parameters: vec![],
    };
    declared.run_in_context(&context, |_, typing| {
        assert_eq!(typing.bound_pointer_element(&name), expected);
    });
}

/// A pointer to a struct steps by the struct's size, read from the layouts
/// the definitions carry. With no layout for the struct, the width refuses
/// rather than stepping by the pointer's four-byte carrier.
#[test]
fn a_struct_pointer_steps_by_its_layout_or_refuses() {
    let owner = crate::kernel::LocalFunctionId::new(None, "insert".into());
    let gparent = crate::kernel::LocalBindingId::new(owner, false, 3, Some("gparent".into()));
    gparent.initialize_program_type(ProgramType::Int32Pointer);
    gparent.initialize_struct_name("rb_node");
    let pointer = ProgramExpression::Variable(crate::kernel::BindingName::Local(gparent));
    let declared = Declared {
        binders: vec![],
        c_parameters: vec![],
    };
    let context = SpecElaborationContext::default();
    declared.run_in_context(&context, |elaborator, typing| {
        assert!(
            elaborator
                .program_expression_array_element_width(&pointer, typing)
                .unwrap_err()
                .contains("rb_node"),
            "no layout for the struct refuses"
        );
        let predicates = PredicateEnvironment::new(&[]);
        let functions = ClickFunctionEnvironment::new(&[]);
        let sizes = BTreeMap::from([("rb_node".to_string(), 24)]);
        let laid_out = Elaborator {
            declarations: elaborator.declarations.clone(),
            definitions: SpecDefinitions::of_file(&predicates, &functions, &sizes),
            retained_states: None,
            capture_referenced_names: None,
            type_inference_failure: Default::default(),
        };
        assert_eq!(
            laid_out.program_expression_array_element_width(&pointer, typing),
            Ok(Some(24))
        );
        // Narrowing the definitions for a fixed-state step keeps the layouts.
        let narrowed = Elaborator {
            definitions: laid_out.definitions.without_termination(),
            ..laid_out
        };
        assert_eq!(
            narrowed.program_expression_array_element_width(&pointer, typing),
            Ok(Some(24))
        );
    });
}

#[test]
fn a_body_local_under_at_a_statement_is_typed_from_the_declaration_in_scope_there() {
    // `y` and `values` are body locals, out of scope at the contract's own
    // point; under `at(region(N).exit, ..)` a contract clause reads each at
    // the declaration the front end recorded in scope throughout statement N.
    let functions = crate::languages::c::syntax::parse_functions(
        "int32 f(void) { int32 y = 0; int32 values[1]; y = 1; values[0] = 3; return y; }",
    )
    .unwrap();
    let predicates = PredicateEnvironment::new(&[]);
    let click_functions = ClickFunctionEnvironment::new(&[]);
    let elaborator = Elaborator::of_function(
        &functions[0],
        SpecDefinitions::new(&predicates, &click_functions),
    );
    let context = SpecElaborationContext::for_function_contract();
    let at = |region, term: SyntaxTerm| SyntaxProposition::At {
        selector: ProgramPointSelector::ProgramPoint(ProgramPointRef {
            region: CodeRegionRef::Region(region),
            kind: ProgramPointKind::Exit,
        }),
        proposition: Box::new(SyntaxProposition::Comparison {
            left: term,
            operator: ComparisonOperator::Equal,
            right: literal("3"),
        }),
    };
    let layout =
        crate::surface::lowering::source_layout::SourceExecutionLayout::for_function(&functions[0])
            .unwrap();
    let statement = |text: &str| {
        (0..64)
            .find(|region| {
                layout
                    .site(*region)
                    .is_some_and(|site| site.text().trim_start().starts_with(text))
            })
            .unwrap()
    };
    let scalar = at(statement("y = 1"), c_variable("y"));
    let element = at(
        statement("values[0] = 3"),
        SyntaxTerm::Index(Box::new(c_variable("values")), Box::new(literal("0"))),
    );
    for proposition in [&scalar, &element] {
        let (surface, failure) = elaborator.elaborate_contract_clause(proposition, &context);
        assert_eq!(failure, None);
        let SurfaceProposition::At { body, .. } = surface else {
            panic!("{surface:?}");
        };
        let SurfaceProposition::Comparison {
            kind, left, right, ..
        } = *body
        else {
            panic!("{body:?}");
        };
        assert_eq!(kind, ComparisonKind::Native, "{left:?}");
        assert!(!format!("{left:?}").contains("Untyped"), "{left:?}");
        assert_eq!(right, program_literal("3", ProgramType::Int32));
    }
}
