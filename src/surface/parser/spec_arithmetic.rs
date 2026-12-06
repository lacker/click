//! How specification arithmetic on machine values is read.
//!
//! Arithmetic on machine values takes its meaning from the type its result
//! is used at. Where an Integer is expected, `+`, `-`, `*` and negation are
//! exact Integer operations and each machine operand of them is observed
//! with `to_integer`: an operand of a comparison that reads as Integer, an
//! argument for an `Integer` parameter of a pure function or theorem, the
//! value of `let s: Integer`, an `Integer` constructor field, an `Integer`
//! resource field's `fold` value, the body of a `-> Integer` function,
//! each `decreases` measure component, and every arm of a `match` and
//! branch of an `if` in one of those positions
//! (an `if`'s condition stays a proposition). Where a machine type is
//! expected the
//! operation is C's at that type, as written; at an 8- or 16-bit type it is
//! that type's own operator (decision G2), which lowering marks
//! (`SpecExpression::at_machine_type`). An untyped `let` has no
//! expected type, so one whose value does arithmetic on a machine value is
//! refused and names both annotations. An untyped `let` has its value's
//! type, and each `let` in scope is an operand of its type, so arithmetic
//! on an earlier Integer `let` is Integer arithmetic. A typed `let` gives an
//! unsuffixed literal its machine type.
//!
//! The parser decides this because the reading is a rewrite of the parsed
//! expression (the inserted `to_integer` is what lowering, expansion and
//! diagnostics see), and the expected type of each position above is known
//! from declarations the parser already indexes before it parses bodies.

use super::*;

/// What a name bound inside a specification expression, by a `let` or a
/// `match` arm, is as an arithmetic operand.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum LocalOperand {
    Integer,
    Machine,
    /// A pointer or floating-point value, which has only a C meaning.
    COnly,
    /// A field of a type parameter or a datatype: the parser does not know
    /// its type, so it is never observed.
    Unknown,
}

pub(super) type LocalOperands = BinderMap<LocalOperand>;

/// Binds `bound` in `scope` for the duration of `body`, then restores what
/// each name meant before.
fn with_locals<T>(
    scope: &mut LocalOperands,
    bound: Vec<(SurfaceBinder, LocalOperand)>,
    body: impl FnOnce(&mut LocalOperands) -> T,
) -> T {
    let previous = bound
        .into_iter()
        .map(|(name, operand)| {
            let previous = scope.insert(name.clone(), operand);
            (name, previous)
        })
        .collect::<Vec<_>>();
    let result = body(scope);
    for (name, previous) in previous.into_iter().rev() {
        match previous {
            Some(previous) => scope.insert(name, previous),
            None => scope.remove(&name),
        };
    }
    result
}

/// Only syntactic categories are needed during parsing; full signatures stay
/// in the typed AST. Copying an alias never copies its parameter list.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum SpecificationBinding {
    Function { proposition_result: bool },
    Proposition,
}

/// What the `let` names in scope at the parse position are as operands: the
/// contract or theorem lets parsed so far and the enclosing `let ... ;`
/// expressions, with the machine type of each machine one where its value
/// shows it.
#[derive(Clone, Debug, Default)]
pub(super) struct LetOperands {
    operands: LocalOperands,
    machine_types: BinderMap<InterfaceType>,
    specification_types: BinderMap<SpecificationBinding>,
    pub(super) types: BinderMap<ClickType>,
}

/// A `let` binding's previous meaning, restored when its scope ends.
pub(super) type ShadowedLet = (
    SurfaceBinder,
    Option<LocalOperand>,
    Option<InterfaceType>,
    Option<SpecificationBinding>,
    Option<ClickType>,
);

impl Parser {
    pub(super) fn specification_binding_kind(
        &self,
        name: &(impl binders::BinderKey + ?Sized),
    ) -> Option<SpecificationBinding> {
        self.let_operands.specification_types.get(name).copied()
    }

    /// What `name` is as an operand: a binding of the expression being
    /// read, then a `let` in scope.
    fn local_operand(
        &self,
        scope: &LocalOperands,
        name: &(impl binders::BinderKey + ?Sized),
    ) -> Option<LocalOperand> {
        scope
            .get(name)
            .or_else(|| self.let_operands.operands.get(name))
            .copied()
    }

    /// Records what the `let` binding `name` is as an operand, from its
    /// annotation or, without one, its value, and returns what the name
    /// meant before.
    pub(super) fn bind_let_operand(
        &mut self,
        name: impl Into<SurfaceBinder>,
        click_type: Option<&ClickType>,
        value: Option<&SyntaxTerm>,
    ) -> ShadowedLet {
        let name = name.into();
        let previous_nominal = match click_type {
            Some(ty) => self.let_operands.types.insert(name.clone(), ty.clone()),
            None => self.let_operands.types.remove(&name),
        };
        let specification_type = match click_type {
            Some(ClickType::Function { result, .. }) => Some(SpecificationBinding::Function {
                proposition_result: result.as_ref() == &ClickType::Proposition,
            }),
            Some(ClickType::Proposition) => Some(SpecificationBinding::Proposition),
            Some(_) => None,
            None => value.and_then(|value| match value {
                SyntaxTerm::Lambda { result, .. } => Some(SpecificationBinding::Function {
                    proposition_result: *result == ClickType::Proposition,
                }),
                SyntaxTerm::Proposition(_) => Some(SpecificationBinding::Proposition),
                SyntaxTerm::Call { name, .. } if self.proposition_function_names.contains(name) => {
                    Some(SpecificationBinding::Proposition)
                }
                SyntaxTerm::Apply { function, .. } => {
                    let proposition_result = match function.as_ref() {
                        SyntaxTerm::Binding(name)
                        | SyntaxTerm::ProgramBinding(name)
                        | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                            crate::kernel::BindingName::Named(name),
                        )) => matches!(
                            self.specification_binding_kind(name),
                            Some(SpecificationBinding::Function {
                                proposition_result: true
                            })
                        ),
                        _ => {
                            lambdas::application_result_type(function) == Ok(ClickType::Proposition)
                        }
                    };
                    proposition_result.then_some(SpecificationBinding::Proposition)
                }
                SyntaxTerm::Binding(name)
                | SyntaxTerm::ProgramBinding(name)
                | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    crate::kernel::BindingName::Named(name),
                )) => self.specification_binding_kind(name),
                _ => None,
            }),
        };
        let previous_specification = match specification_type {
            Some(ty) => self
                .let_operands
                .specification_types
                .insert(name.clone(), ty),
            None => self.let_operands.specification_types.remove(&name),
        };
        let (operand, machine_type) = match click_type {
            Some(ClickType::Integer) => (LocalOperand::Integer, None),
            Some(ClickType::Program(interface_type))
                if interface_type.is_pointer()
                    || matches!(
                        interface_type,
                        InterfaceType::Float32 | InterfaceType::Float64
                    ) =>
            {
                (LocalOperand::COnly, None)
            }
            Some(ClickType::Program(interface_type)) => {
                (LocalOperand::Machine, Some(*interface_type))
            }
            Some(_) => (LocalOperand::Unknown, None),
            None => match value {
                Some(value) if self.integer_operand(value) => (LocalOperand::Integer, None),
                Some(value) if self.c_only_value(value) => (LocalOperand::COnly, None),
                Some(value) => (LocalOperand::Machine, self.machine_operand_type(value)),
                None => (LocalOperand::Unknown, None),
            },
        };
        let previous_operand = self.let_operands.operands.insert(name.clone(), operand);
        let previous_type = match machine_type {
            Some(interface_type) => self
                .let_operands
                .machine_types
                .insert(name.clone(), interface_type),
            None => self.let_operands.machine_types.remove(&name),
        };
        (
            name.clone(),
            previous_operand,
            previous_type,
            previous_specification,
            previous_nominal,
        )
    }

    /// Records a contract's or theorem's `let`, in scope for the rest of
    /// the declaration.
    pub(super) fn bind_contract_let_operand(&mut self, binding: &ContractLetBinding) {
        // A declared pointer alias keeps its pointee layout. Otherwise field
        // places fall through to the width-unknown legacy field path.
        // Declaration parsing restores the enclosing struct-name scope.
        if let Some(ClickType::CObjectPointer { struct_name, .. }) = &binding.click_type {
            self.names
                .struct_params
                .insert(binding.name.clone(), struct_name.clone());
        }
        let value = match &binding.kind {
            ContractLetBindingKind::Value(value) => Some(value),
            _ => None,
        };
        self.bind_let_operand(&binding.name, binding.click_type.as_ref(), value);
    }

    /// Ends the scope of the `let` bindings `shadowed` recorded, latest first.
    pub(super) fn unbind_let_operands(&mut self, shadowed: Vec<ShadowedLet>) {
        for (name, operand, machine_type, specification_type, nominal) in shadowed.into_iter().rev()
        {
            match nominal {
                Some(ty) => {
                    self.let_operands.types.insert(name.clone(), ty);
                }
                None => {
                    self.let_operands.types.remove(&name);
                }
            }
            match specification_type {
                Some(ty) => {
                    self.let_operands
                        .specification_types
                        .insert(name.clone(), ty);
                }
                None => {
                    self.let_operands.specification_types.remove(&name);
                }
            }
            match operand {
                Some(operand) => self.let_operands.operands.insert(name.clone(), operand),
                None => self.let_operands.operands.remove(&name),
            };
            match machine_type {
                Some(interface_type) => {
                    self.let_operands.machine_types.insert(name, interface_type)
                }
                None => self.let_operands.machine_types.remove(&name),
            };
        }
    }

    /// Replaces the `let` bindings in scope, for a declaration that starts
    /// its own, and returns the enclosing ones.
    pub(super) fn take_let_operands(&mut self) -> LetOperands {
        std::mem::take(&mut self.let_operands)
    }

    pub(super) fn restore_let_operands(&mut self, previous: LetOperands) {
        self.let_operands = previous;
    }

    /// Whether `value` is a value with only a C meaning: a pointer or a
    /// floating-point value, or arithmetic on one.
    fn c_only_value(&self, value: &SyntaxTerm) -> bool {
        match value {
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramBinding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) if self.local_operand(&LocalOperands::new(), name).is_some() => {
                self.local_operand(&LocalOperands::new(), name) == Some(LocalOperand::COnly)
            }
            _ => {
                self.has_c_only_operand(value)
                    || self
                        .machine_operand_type(value)
                        .is_some_and(|interface_type| {
                            interface_type.is_pointer()
                                || matches!(
                                    interface_type,
                                    InterfaceType::Float32 | InterfaceType::Float64
                                )
                        })
            }
        }
    }

    /// A comparison as the file's specification arithmetic reads it. A
    /// comparison that does arithmetic, at the top of an operand or in an
    /// arm of a match there, or that compares an Integer with a machine value,
    /// compares exact Integers: each machine operand of its arithmetic is
    /// observed with `to_integer`, so `x + 1 > x` reads
    /// `to_integer(x) + 1 > to_integer(x)`. A population count is a
    /// quantity, so a comparison with a `count(...)` operand compares
    /// Integers too. A comparison with a pointer operand keeps its C
    /// meaning.
    pub(super) fn reads_as_integer_comparison(
        &self,
        left: &SyntaxTerm,
        operator: ComparisonOperator,
        right: &SyntaxTerm,
    ) -> bool {
        if !self.integer_arithmetic || operator == ComparisonOperator::In {
            return false;
        }
        let left_integer = self.integer_operand(left);
        let right_integer = self.integer_operand(right);
        let mixed = left_integer != right_integer;
        let arithmetic = has_arithmetic_spine(left) || has_arithmetic_spine(right);
        let counted = has_count_operand(left) || has_count_operand(right);
        !(left_integer && right_integer)
            && (mixed || arithmetic || counted)
            && !self.has_c_only_operand(left)
            && !self.has_c_only_operand(right)
    }

    pub(super) fn specification_comparison(
        &self,
        left: SyntaxTerm,
        operator: ComparisonOperator,
        right: SyntaxTerm,
    ) -> SyntaxProposition {
        if self.reads_as_integer_comparison(&left, operator, &right) {
            return SyntaxProposition::Comparison {
                left: self.observe_machine_operands(left),
                operator,
                right: self.observe_machine_operands(right),
            };
        }
        SyntaxProposition::Comparison {
            left,
            operator,
            right,
        }
    }

    /// `expression` read where an Integer is expected: its arithmetic, if
    /// it does any on values with an Integer observation, is exact.
    pub(super) fn at_integer_position(&self, expression: SyntaxTerm) -> SyntaxTerm {
        if self.integer_arithmetic
            && has_arithmetic_spine(&expression)
            && !self.has_c_only_operand(&expression)
        {
            self.observe_machine_operands(expression)
        } else {
            expression
        }
    }

    /// Refuses an untyped `let name = value;` whose value does `+`, `-`, `*`
    /// or negation on a machine value: with no expected type the operation
    /// has no meaning, so the binding must name one.
    pub(super) fn refuse_untyped_machine_arithmetic(
        &self,
        name: &str,
        value: &SyntaxTerm,
    ) -> Result<(), ClickError> {
        if !self.integer_arithmetic
            || !has_arithmetic_spine(value)
            || self.has_c_only_operand(value)
        {
            return Ok(());
        }
        let Some(operand) = self.machine_spine_operand(value, &mut LocalOperands::new()) else {
            return Ok(());
        };
        let machine = self
            .machine_operand_type(operand)
            .map(|interface_type| self.machine_type_spelling(interface_type))
            .unwrap_or_else(|| "<machine type>".to_string());
        Err(self.error(format!(
            "untyped `let {name}` does arithmetic on a machine value; arithmetic takes its \
             meaning from the type its result is used at, so write `let {name}: Integer = ...;` \
             for the exact value or `let {name}: {machine} = ...;` for the C operation"
        )))
    }

    /// Refuses `let name: T = value;` at an 8- or 16-bit `T` whose value
    /// does arithmetic on an operand of another machine type. Arithmetic at
    /// `T` is `T`'s own operator (decision G2), which needs operands of `T`;
    /// a conversion that can change a value is written. Unsuffixed literals
    /// take `T`, and an operand whose type its spelling does not show is
    /// left to the type checker. One visit per spine node.
    pub(super) fn refuse_mixed_narrow_arithmetic(
        &self,
        name: &str,
        interface_type: InterfaceType,
        value: &SyntaxTerm,
    ) -> Result<(), ClickError> {
        if !matches!(
            interface_type,
            InterfaceType::Int8
                | InterfaceType::UInt8
                | InterfaceType::Int16
                | InterfaceType::UInt16
        ) || !is_narrow_arithmetic(value)
        {
            return Ok(());
        }
        let mut pending = vec![value];
        while let Some(expression) = pending.pop() {
            match expression {
                SyntaxTerm::Add(left, right)
                | SyntaxTerm::Subtract(left, right)
                | SyntaxTerm::Multiply(left, right)
                | SyntaxTerm::BitwiseAnd(left, right)
                | SyntaxTerm::BitwiseOr(left, right)
                | SyntaxTerm::BitwiseXor(left, right) => {
                    pending.push(right);
                    pending.push(left);
                }
                SyntaxTerm::BitwiseNot(operand) => pending.push(operand),
                SyntaxTerm::IntegerLiteral(_) => {}
                leaf => {
                    if let Some(actual) = self.machine_operand_type(leaf)
                        && actual != interface_type
                    {
                        return Err(self
                            .error(mixed_narrow_arithmetic_message(
                                &format!(
                                    "`let {name}: {}`",
                                    self.machine_type_spelling(interface_type)
                                ),
                                &self.machine_type_spelling(interface_type),
                                &crate::surface::diagnostics::describe_contract_expression(leaf),
                                &self.machine_type_spelling(actual),
                            ))
                            .with_kind(ClickErrorKind::Type));
                    }
                }
            }
        }
        Ok(())
    }

    /// `interface_type` as the sidecar's language spells it.
    fn machine_type_spelling(&self, interface_type: InterfaceType) -> String {
        let name = describe_interface_type(interface_type);
        if !self.verifies_rust() {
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
            other => other,
        }
        .to_string()
    }

    /// The value of `let name: interface_type = value;`: an unsuffixed literal, or
    /// the negation of one, takes the declared machine type, and one
    /// outside its range is refused.
    pub(super) fn typed_let_literal(
        &self,
        name: &str,
        interface_type: InterfaceType,
        value: SyntaxTerm,
    ) -> Result<SyntaxTerm, ClickError> {
        let (digits, negative) = match &value {
            SyntaxTerm::IntegerLiteral(digits) => (digits, false),
            SyntaxTerm::Negate(inner) => match inner.as_ref() {
                SyntaxTerm::IntegerLiteral(digits) => (digits, true),
                _ => return Ok(value),
            },
            _ => return Ok(value),
        };
        let Some(suffix) = rust_literals::IntegerSuffix::of_c_type(interface_type) else {
            return Ok(value);
        };
        let literal = rust_literals::IntegerLiteral {
            digits: digits.clone(),
            suffix: Some(suffix),
        };
        match literal.checked_constant(negative) {
            Ok(fixed) => Ok(SyntaxTerm::ProgramExpression(
                crate::kernel::program_expression::checked_integer_literal(fixed),
            )),
            Err(_) => {
                let (least, greatest) = suffix.range();
                let spelling = self.machine_type_spelling(interface_type);
                Err(self.error(format!(
                    "`let {name}: {spelling}` cannot hold {}{digits}; a `{spelling}` lies in \
                     {least}..={greatest}",
                    if negative { "-" } else { "" }
                )))
            }
        }
    }

    /// Whether `expression` is already an exact Integer: an Integer
    /// binding, a `to_integer` observation, or arithmetic over them.
    pub(super) fn integer_operand(&self, expression: &SyntaxTerm) -> bool {
        self.integer_operand_in_scope(expression, &mut LocalOperands::new())
    }

    fn integer_operand_in_scope(&self, expression: &SyntaxTerm, scope: &mut LocalOperands) -> bool {
        if let Some(id) = expression.generated_binder() {
            return self.local_operand(scope, &id) == Some(LocalOperand::Integer);
        }

        match expression {
            SyntaxTerm::IntegerContext(_) => true,

            SyntaxTerm::Add(left, right)
            | SyntaxTerm::Subtract(left, right)
            | SyntaxTerm::Multiply(left, right) => {
                self.integer_operand_in_scope(left, scope)
                    || self.integer_operand_in_scope(right, scope)
            }
            SyntaxTerm::Negate(inner)
            | SyntaxTerm::Old(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => self.integer_operand_in_scope(inner, scope),
            SyntaxTerm::Let {
                name,
                click_type,
                value,
                body,
            } => {
                let integer = match click_type {
                    Some(ClickType::Integer) => true,
                    Some(_) => false,
                    None => self.integer_operand_in_scope(value, scope),
                };
                let operand = if integer {
                    LocalOperand::Integer
                } else {
                    LocalOperand::Machine
                };
                with_locals(scope, vec![(name.clone(), operand)], |scope| {
                    self.integer_operand_in_scope(body, scope)
                })
            }
            // A match or a conditional is an Integer when a value it can
            // produce is one.
            SyntaxTerm::If {
                then_branch,
                else_branch,
                ..
            } => {
                self.integer_operand_in_scope(then_branch, scope)
                    || self.integer_operand_in_scope(else_branch, scope)
            }
            SyntaxTerm::AlgebraicMatch { arms, .. } => arms.iter().any(|arm| {
                with_locals(scope, self.arm_operands(arm), |scope| {
                    self.integer_operand_in_scope(&arm.body, scope)
                })
            }),
            // `program::name` is the program's binding, never a Click Integer.
            SyntaxTerm::ProgramBinding(_) => false,
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => match self.local_operand(scope, name) {
                Some(operand) => operand == LocalOperand::Integer,
                None => self.integer_leaf(expression),
            },
            leaf => self.integer_leaf(leaf),
        }
    }

    fn integer_leaf(&self, expression: &SyntaxTerm) -> bool {
        match expression {
            SyntaxTerm::Call { name, .. } => {
                name == "to_integer"
                    || crate::surface::integer_truncation::is_integer_truncation(name)
                    || self.integer_function_names.contains(name)
            }
            SyntaxTerm::ProgramBinding(_) => false,
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => {
                self.names.contains_any(NameKind::INTEGERS, name)
                    || crate::surface::is_loop_iterations_spelling(name)
                    || matches!(
                        self.names.arm_binding_types.get(name),
                        Some(AlgebraicFieldType::Integer)
                    )
            }
            // A fold is an Integer when a value it can produce is one.
            SyntaxTerm::RangeFold { initial, body, .. } => {
                self.integer_operand(initial) || self.integer_operand(body)
            }
            _ => false,
        }
    }

    /// What each binding of a `match` arm is as an operand, from its
    /// constructor's declared field types.
    fn arm_operands(&self, arm: &AlgebraicMatchArm) -> Vec<(SurfaceBinder, LocalOperand)> {
        let fields = self
            .algebraic_variant_fields
            .get(&(arm.type_name.clone(), arm.variant.clone()))
            .filter(|fields| fields.len() == arm.bindings.len());
        arm.bindings
            .iter()
            .enumerate()
            .map(|(index, binding)| {
                let operand = match fields.map(|fields| &fields[index]) {
                    Some(AlgebraicFieldType::Integer) => LocalOperand::Integer,
                    Some(AlgebraicFieldType::C { interface_type, .. })
                        if interface_type.is_pointer()
                            || matches!(
                                interface_type,
                                InterfaceType::Float32 | InterfaceType::Float64
                            ) =>
                    {
                        LocalOperand::COnly
                    }
                    Some(AlgebraicFieldType::C { .. }) => LocalOperand::Machine,
                    _ => LocalOperand::Unknown,
                };
                (binding.clone(), operand)
            })
            .collect()
    }

    /// Whether an arithmetic operand of `expression` has only a C meaning:
    /// a pointer parameter, an `address(p)` of a pointer, or a floating-point
    /// value, which has no Integer observation.
    pub(super) fn has_c_only_operand(&self, expression: &SyntaxTerm) -> bool {
        self.has_c_only_operand_in_scope(expression, &mut LocalOperands::new())
    }

    fn has_c_only_operand_in_scope(
        &self,
        expression: &SyntaxTerm,
        scope: &mut LocalOperands,
    ) -> bool {
        match expression {
            SyntaxTerm::Add(left, right)
            | SyntaxTerm::Subtract(left, right)
            | SyntaxTerm::Multiply(left, right) => {
                self.has_c_only_operand_in_scope(left, scope)
                    || self.has_c_only_operand_in_scope(right, scope)
            }
            SyntaxTerm::Negate(inner)
            | SyntaxTerm::Old(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => self.has_c_only_operand_in_scope(inner, scope),
            SyntaxTerm::If {
                then_branch,
                else_branch,
                ..
            } => {
                self.has_c_only_operand_in_scope(then_branch, scope)
                    || self.has_c_only_operand_in_scope(else_branch, scope)
            }
            SyntaxTerm::AlgebraicMatch { arms, .. } => arms.iter().any(|arm| {
                with_locals(scope, self.arm_operands(arm), |scope| {
                    self.has_c_only_operand_in_scope(&arm.body, scope)
                })
            }),
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramBinding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) if self.local_operand(scope, name).is_some() => {
                self.local_operand(scope, name) == Some(LocalOperand::COnly)
            }
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramBinding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) if matches!(
                self.names.arm_binding_types.get(name),
                Some(AlgebraicFieldType::C { interface_type, .. }) if interface_type.is_pointer()
            ) =>
            {
                true
            }
            // A call of a pure function that returns a pointer.
            SyntaxTerm::Call { name, .. }
                if self.pointer_result_functions.contains(name)
                    || names::library_pointer_result_functions().contains(name) =>
            {
                true
            }
            // A method that is a library function returning a pointer,
            // `s.as_ptr()`.
            SyntaxTerm::MethodCall { method, .. }
                if names::library_pointer_result_methods().contains(method.as_str()) =>
            {
                true
            }
            // A Rust slice's data pointer, `s.as_ptr()`
            // (`design/rust-slice-values.md`, step 3b).
            SyntaxTerm::ProgramExpression(ProgramExpression::SliceData(_)) => true,
            // An address, `&r->arr[0]`, or a cast to a pointer or float type.
            SyntaxTerm::ProgramExpression(
                ProgramExpression::AddressOf(_) | ProgramExpression::CheckedObjectAddress(_),
            )
            | SyntaxTerm::CUnary {
                lowered:
                    ProgramExpression::AddressOf(_) | ProgramExpression::CheckedObjectAddress(_),
                ..
            } => true,
            SyntaxTerm::ProgramExpression(ProgramExpression::Cast { target_type, .. })
            | SyntaxTerm::CUnary {
                lowered: ProgramExpression::Cast { target_type, .. },
                ..
            } if target_type.is_pointer()
                || matches!(target_type, ProgramType::Float32 | ProgramType::Float64) =>
            {
                true
            }
            SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) => {
                matches!(
                    value.program_type(),
                    ProgramType::Float32 | ProgramType::Float64
                )
            }
            // An element read through a pointer to pointers or floats, `o[0]`
            // for `uint8 **o`, under `old` too.
            SyntaxTerm::Index(base, _) => self
                .machine_operand_type(base)
                .and_then(|base| base.to_kernel_type().pointee_type())
                .is_some_and(|element| {
                    element.is_pointer()
                        || matches!(element, ProgramType::Float32 | ProgramType::Float64)
                }),
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramBinding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => {
                let c_only = |interface_type: &InterfaceType| {
                    interface_type.is_pointer()
                        || matches!(
                            interface_type,
                            InterfaceType::Float32 | InterfaceType::Float64
                        )
                };
                self.theorem_pointer_params.contains(name)
                    || self.current_local_pointers.contains(name)
                    || self
                        .names
                        .program_parameter_types
                        .get(name)
                        .or_else(|| self.spec_parameter_types.get(name))
                        .is_some_and(c_only)
                    || (name == "result"
                        && !self.names.program_parameter_types.contains_key(name)
                        && self
                            .current_result_interface_type
                            .as_ref()
                            .is_some_and(c_only))
            }
            SyntaxTerm::ProgramExpression(ProgramExpression::TypedLoad { value_type, .. })
            | SyntaxTerm::MemoryLoad { value_type, .. }
            | SyntaxTerm::CUnary {
                lowered: ProgramExpression::TypedLoad { value_type, .. },
                ..
            }
            | SyntaxTerm::Field {
                lowered: ProgramExpression::TypedLoad { value_type, .. },
                ..
            } => {
                value_type.is_pointer()
                    || matches!(value_type, ProgramType::Float32 | ProgramType::Float64)
            }
            SyntaxTerm::ProgramExpression(cast @ ProgramExpression::Cast { .. })
            | SyntaxTerm::CUnary {
                lowered: cast @ ProgramExpression::Cast { .. },
                ..
            } => self.address_casts.contains(cast),
            _ => false,
        }
    }

    /// `expression` with each machine operand of its arithmetic observed
    /// with `to_integer`, in every arm of a match and branch of a conditional
    /// it produces. Unsuffixed literals take the Integer type from context,
    /// and Integer operands are left as they are.
    pub(super) fn observe_machine_operands(&self, expression: SyntaxTerm) -> SyntaxTerm {
        self.observe_machine_operands_in_scope(expression, &mut LocalOperands::new())
    }

    fn observe_machine_operands_in_scope(
        &self,
        expression: SyntaxTerm,
        scope: &mut LocalOperands,
    ) -> SyntaxTerm {
        let observe = |expression: Box<SyntaxTerm>, scope: &mut LocalOperands| {
            Box::new(self.observe_machine_operands_in_scope(*expression, scope))
        };
        match expression {
            SyntaxTerm::Add(left, right) => {
                SyntaxTerm::Add(observe(left, scope), observe(right, scope))
            }
            SyntaxTerm::Subtract(left, right) => {
                SyntaxTerm::Subtract(observe(left, scope), observe(right, scope))
            }
            SyntaxTerm::Multiply(left, right) => {
                SyntaxTerm::Multiply(observe(left, scope), observe(right, scope))
            }
            SyntaxTerm::Negate(inner) => SyntaxTerm::Negate(observe(inner, scope)),
            SyntaxTerm::Old(inner) if has_arithmetic_spine(&inner) => {
                SyntaxTerm::Old(observe(inner, scope))
            }
            SyntaxTerm::At {
                selector,
                expression,
            } if has_arithmetic_spine(&expression)
                || self.integer_operand_in_scope(&expression, scope) =>
            {
                SyntaxTerm::At {
                    selector,
                    expression: observe(expression, scope),
                }
            }
            // Each branch is in the position the conditional is in; the
            // condition is a proposition, read as it was parsed.
            SyntaxTerm::If {
                condition,
                then_branch,
                else_branch,
            } => SyntaxTerm::If {
                condition,
                then_branch: observe(then_branch, scope),
                else_branch: observe(else_branch, scope),
            },
            // Each arm is in the position the match is in.
            SyntaxTerm::AlgebraicMatch { scrutinee, arms } => SyntaxTerm::AlgebraicMatch {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|arm| {
                        let bound = self.arm_operands(&arm);
                        let AlgebraicMatchArm {
                            type_name,
                            variant,
                            bindings,
                            body,
                        } = arm;
                        let body = with_locals(scope, bound, |scope| {
                            self.observe_machine_operands_in_scope(body, scope)
                        });
                        AlgebraicMatchArm {
                            type_name,
                            variant,
                            bindings,
                            body,
                        }
                    })
                    .collect(),
            },
            SyntaxTerm::IntegerLiteral(value) => SyntaxTerm::IntegerLiteral(value),
            SyntaxTerm::Binding(ref name)
            | SyntaxTerm::ProgramBinding(ref name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(ref name),
            )) if self.local_operand(scope, name) == Some(LocalOperand::Unknown) => expression,
            // An Integer operand, including one under `old` or `at`, is
            // already exact.
            leaf if self.integer_operand_in_scope(&leaf, scope) => leaf,
            leaf => SyntaxTerm::Call {
                name: "to_integer".to_string(),
                arguments: vec![leaf],
            },
        }
    }

    /// The first operand of `expression`'s arithmetic, through its
    /// branches, that is a machine value.
    fn machine_spine_operand<'a>(
        &self,
        expression: &'a SyntaxTerm,
        scope: &mut LocalOperands,
    ) -> Option<&'a SyntaxTerm> {
        match expression {
            SyntaxTerm::Add(left, right)
            | SyntaxTerm::Subtract(left, right)
            | SyntaxTerm::Multiply(left, right) => self
                .machine_spine_operand(left, scope)
                .or_else(|| self.machine_spine_operand(right, scope)),
            SyntaxTerm::Negate(inner) => self.machine_spine_operand(inner, scope),
            SyntaxTerm::Old(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } if has_arithmetic_spine(inner) => self.machine_spine_operand(inner, scope),
            SyntaxTerm::If {
                then_branch,
                else_branch,
                ..
            } => self
                .machine_spine_operand(then_branch, scope)
                .or_else(|| self.machine_spine_operand(else_branch, scope)),
            SyntaxTerm::AlgebraicMatch { arms, .. } => arms.iter().find_map(|arm| {
                with_locals(scope, self.arm_operands(arm), |scope| {
                    self.machine_spine_operand(&arm.body, scope)
                })
            }),
            SyntaxTerm::IntegerLiteral(_) => None,
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramBinding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) if self.local_operand(scope, name).is_some() => (self.local_operand(scope, name)
                == Some(LocalOperand::Machine))
            .then_some(expression),
            leaf if self.integer_operand_in_scope(leaf, scope)
                || self.has_c_only_operand_in_scope(leaf, scope) =>
            {
                None
            }
            leaf => Some(leaf),
        }
    }

    /// The machine type of an arithmetic operand, where its spelling shows
    /// it: a parameter, `result`, a suffixed constant, a load or a cast.
    fn machine_operand_type(&self, operand: &SyntaxTerm) -> Option<InterfaceType> {
        if let Some(id) = operand.generated_binder() {
            return self.let_operands.machine_types.get(&id).copied();
        }

        match operand {
            SyntaxTerm::Old(inner)
            | SyntaxTerm::Exact(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => self.machine_operand_type(inner),
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramBinding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => self
                .names
                .program_parameter_types
                .get(name)
                .or_else(|| self.spec_parameter_types.get(name))
                .or_else(|| self.let_operands.machine_types.get(name))
                .copied()
                .or_else(|| {
                    (name == "result")
                        .then_some(self.current_result_interface_type)
                        .flatten()
                }),
            SyntaxTerm::ProgramExpression(lowered) | SyntaxTerm::CUnary { lowered, .. } => {
                match lowered {
                    ProgramExpression::Variable(name) if name.named().is_none() => name
                        .program_type()
                        .map(crate::surface::generics::interface_type_from_program_type),
                    ProgramExpression::Value(value) => {
                        Some(crate::surface::generics::interface_type_from_program_type(
                            value.program_type(),
                        ))
                    }
                    // A Rust slice's length is a `usize`.
                    ProgramExpression::SliceLength(_) => Some(InterfaceType::UInt64(
                        crate::languages::c::syntax::LongRank::Long,
                    )),
                    ProgramExpression::TypedLoad { value_type, .. }
                    | ProgramExpression::Cast {
                        target_type: value_type,
                        ..
                    } => Some(crate::surface::generics::interface_type_from_program_type(
                        *value_type,
                    )),
                    _ => None,
                }
            }
            SyntaxTerm::Field {
                lowered: ProgramExpression::TypedLoad { value_type, .. },
                ..
            }
            | SyntaxTerm::MemoryLoad { value_type, .. } => Some(
                crate::surface::generics::interface_type_from_program_type(*value_type),
            ),
            _ => None,
        }
    }
}

/// Whether `expression` is `+ - * & | ^ ~` at its root, the arithmetic a
/// narrow position makes its type's own (decision G2).
pub(in crate::surface) fn is_narrow_arithmetic(expression: &SyntaxTerm) -> bool {
    matches!(
        expression,
        SyntaxTerm::Add(..)
            | SyntaxTerm::Subtract(..)
            | SyntaxTerm::Multiply(..)
            | SyntaxTerm::BitwiseAnd(..)
            | SyntaxTerm::BitwiseOr(..)
            | SyntaxTerm::BitwiseXor(..)
            | SyntaxTerm::BitwiseNot(..)
    )
}

/// The refusal of arithmetic at the 8- or 16-bit `expected` type over an
/// operand `operand` of type `actual` (decision G2), with the explicit
/// conversion it names.
pub(in crate::surface) fn mixed_narrow_arithmetic_message(
    position: &str,
    expected: &str,
    operand: &str,
    actual: &str,
) -> String {
    format!(
        "{position} does arithmetic at {expected}, which is {expected}'s own operator and \
         needs {expected} operands, but `{operand}` is {actual}; write the conversion \
         explicitly, as in `{operand} as {expected}`, or compute at a wider type and \
         convert the result"
    )
}

/// Whether `expression` or an operand of its arithmetic is a population
/// count, looking through `old`.
pub(super) fn has_count_operand(expression: &SyntaxTerm) -> bool {
    match expression {
        SyntaxTerm::ResourceCount(_) => true,
        SyntaxTerm::Add(left, right)
        | SyntaxTerm::Subtract(left, right)
        | SyntaxTerm::Multiply(left, right) => has_count_operand(left) || has_count_operand(right),
        SyntaxTerm::Negate(inner) | SyntaxTerm::Old(inner) => has_count_operand(inner),
        _ => false,
    }
}

/// Whether `expression` does `+`, `-`, `*` or negation at its top, looking
/// through `old`, `at`, the arms of a match and the branches of a
/// conditional, each of which is in the position the whole is in.
pub(in crate::surface) fn has_arithmetic_spine(expression: &SyntaxTerm) -> bool {
    match expression {
        SyntaxTerm::Add(..) | SyntaxTerm::Subtract(..) | SyntaxTerm::Multiply(..) => true,
        // A negative literal, `-128`, is a constant, not arithmetic.
        SyntaxTerm::Negate(inner) => !matches!(inner.as_ref(), SyntaxTerm::IntegerLiteral(_)),
        SyntaxTerm::Old(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } => has_arithmetic_spine(inner),
        SyntaxTerm::If {
            then_branch,
            else_branch,
            ..
        } => has_arithmetic_spine(then_branch) || has_arithmetic_spine(else_branch),
        SyntaxTerm::AlgebraicMatch { arms, .. } => {
            arms.iter().any(|arm| has_arithmetic_spine(&arm.body))
        }
        _ => false,
    }
}

/// The positions of a declaration's written `name: Integer` parameters,
/// for the parameter list that opens at or after `start`, when it has any.
/// Reads tokens only.
pub(in crate::surface) fn written_integer_parameters(
    tokens: &[Token],
    start: usize,
) -> Option<Vec<usize>> {
    let open = start
        + tokens
            .get(start..)?
            .iter()
            .position(|token| *token == Token::LParen)?;
    let mut depth = 0usize;
    let mut index_in_list = 0usize;
    let mut parameter_start = Some(open + 1);
    let mut integers = Vec::new();
    for index in open + 1..tokens.len() {
        let token = &tokens[index];
        if parameter_start == Some(index) && *token != Token::RParen {
            if matches!(token, Token::Ident(_))
                && tokens.get(index + 1) == Some(&Token::Colon)
                && matches!(tokens.get(index + 2), Some(Token::Ident(name)) if name == "Integer")
                && matches!(tokens.get(index + 3), Some(Token::Comma | Token::RParen))
            {
                integers.push(index_in_list);
            }
            index_in_list += 1;
        }
        match token {
            Token::LParen | Token::LBracket | Token::LessThan => depth += 1,
            Token::RParen if depth == 0 => break,
            Token::RParen | Token::RBracket | Token::GreaterThan => depth = depth.saturating_sub(1),
            // `List<Box<T>>` closes two argument lists.
            Token::ShiftRight => depth = depth.saturating_sub(2),
            Token::Comma if depth == 0 => parameter_start = Some(index + 1),
            _ => {}
        }
    }
    (!integers.is_empty()).then_some(integers)
}

impl Parser {
    /// The positions of the `Integer` parameters of the pure function or
    /// theorem `name`: one this module declares or imports, a library one,
    /// or a built-in Integer function.
    fn integer_parameters_of(&self, name: &str) -> Option<&[usize]> {
        if crate::surface::integer_truncation::is_integer_truncation(name) {
            return Some(&[0, 1]);
        }
        self.integer_parameter_positions
            .get(name)
            .or_else(|| names::library_integer_parameters().get(name))
            .map(Vec::as_slice)
    }

    /// The written arguments of a call to `name`, each one passed for an
    /// `Integer` parameter read at an Integer position.
    pub(super) fn observe_integer_arguments(
        &self,
        name: &str,
        mut arguments: Vec<SyntaxTerm>,
    ) -> Vec<SyntaxTerm> {
        let Some(positions) = self.integer_parameters_of(name) else {
            return arguments;
        };
        for &position in positions {
            if let Some(argument) = arguments.get_mut(position) {
                let written = std::mem::replace(argument, SyntaxTerm::ResourceWildcard);
                *argument = self.at_integer_position(written);
            }
        }
        arguments
    }

    /// The arguments of a datatype constructor, each one for an `Integer`
    /// field read at an Integer position.
    pub(super) fn observe_integer_fields(
        &self,
        type_name: &str,
        variant: &str,
        mut arguments: Vec<SyntaxTerm>,
    ) -> Vec<SyntaxTerm> {
        let Some(fields) = self
            .algebraic_variant_fields
            .get(&(type_name.to_string(), variant.to_string()))
        else {
            return arguments;
        };
        for (argument, field) in arguments.iter_mut().zip(fields) {
            if *field == AlgebraicFieldType::Integer {
                let written = std::mem::replace(argument, SyntaxTerm::ResourceWildcard);
                *argument = self.at_integer_position(written);
            }
        }
        arguments
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn integer_parameters(source: &str) -> Option<Vec<usize>> {
        let (tokens, _) = tokenizer::tokenize(source, None).expect("tokenize");
        written_integer_parameters(&tokens, 0)
    }

    #[test]
    fn a_typed_let_literal_out_of_range_names_the_rust_type() {
        let source = "verifying \"a.rs\";\n\
                      theorem t() {\n\
                      let b: u8 = 256;\n\
                      ensures to_integer(b) == 0;\n\
                      }\n";
        let error = parse(source).expect_err("256 is not a u8").to_string();
        assert!(
            error.contains("`let b: u8` cannot hold 256; a `u8` lies in 0..=255"),
            "{error}"
        );
    }

    #[test]
    fn written_integer_parameters_count_top_level_parameters_only() {
        assert_eq!(
            integer_parameters("function f(a: int32, n: Integer) -> Integer"),
            Some(vec![1])
        );
        // Commas and `>>` inside a parameter's type arguments do not start a
        // parameter.
        assert_eq!(
            integer_parameters("theorem t(xs: Map<Box<T>, List<U>>, n: Integer, m: Integer)"),
            Some(vec![1, 2])
        );
        assert_eq!(integer_parameters("function g(x: int32) -> Integer"), None);
        assert_eq!(
            integer_parameters("function h(xs: List<Integer>) -> Integer"),
            None
        );
    }
}
