//! Smart closure through a definedness-guarded comparison.
//!
//! Lowering a partial C expression such as `old(st.live) + result` at a call
//! or a return keeps its no-overflow condition as the antecedent of the
//! equality it states: `defined(old(st.live) + result) implies st.live ==
//! old(st.live) + result`. The kernel does not harvest such a consequent on
//! its own; explicit implication application does once the guard is an
//! available fact. This closer selects the guarded comparisons whose consequent shares
//! an operand with the goal, proves each guard with an ordinary nested
//! `close()` (the bounded overflow-interval reasoning decides it from the
//! operands' bounds), applies the implication, and continues the closure.
//! Expansion therefore renders the discharge as `have defined(..) by { .. }`
//! followed by `apply(fact)`. An implication under an ordinary condition is
//! not selected here: its antecedent is never proved by a nested search. The
//! direct logical closure applies one only when its antecedent is already
//! exactly available (`try_discharged_consequent_closure`).

use super::*;
use crate::kernel::MachineBinaryOp;
use crate::kernel::{
    BooleanOperandView, CompareRelation, MachineIntegerType, MachineOperandView, OverflowOperation,
};
use std::cell::Cell;

/// At most this many guarded comparisons are tried for one goal.
const MAX_GUARDED_CANDIDATES: usize = 6;

/// Nested guarded extractions (a guard, or the goal left after one
/// extraction, that itself needs another guarded equality) stop at this
/// depth, so the search stays bounded by the candidates tried per level.
const MAX_GUARDED_DEPTH: usize = 3;

thread_local! {
    static GUARDED_CONSEQUENT_DEPTH: Cell<usize> = const { Cell::new(0) };
}

struct GuardedConsequentScope;

impl GuardedConsequentScope {
    fn enter() -> Option<Self> {
        GUARDED_CONSEQUENT_DEPTH.with(|depth| {
            (depth.get() < MAX_GUARDED_DEPTH).then(|| {
                depth.set(depth.get() + 1);
                GuardedConsequentScope
            })
        })
    }
}

impl Drop for GuardedConsequentScope {
    fn drop(&mut self) {
        GUARDED_CONSEQUENT_DEPTH.with(|depth| depth.set(depth.get().saturating_sub(1)));
    }
}

impl<'a> Proof<'a> {
    /// Raise the guard and the consequent of one selected guarded equality
    /// so each lowers back to exactly its kernel form. Terms read from the
    /// model fields the goal names are raised through those fields at the
    /// current state, the function entry, or a recorded state; other terms
    /// take the ordinary bounded synthesis. A candidate that does not lower
    /// back to its kernel form is not offered.
    fn guarded_implication_surfaces(
        &self,
        guard: &Proposition,
        consequent: &Proposition,
    ) -> Option<(SyntaxProposition, SyntaxProposition)> {
        let (surface_guard, surface_consequent) = self.with_guarded_term_raiser(|raiser| {
            Some((raiser.guard(guard)?, raiser.comparison(consequent)?))
        })?;
        let surface_consequent =
            super::smart_closures::observed_native_arithmetic(consequent, &surface_consequent);
        (self.surface_lowers_to(&surface_guard, guard)
            && self.surface_lowers_to(&surface_consequent, consequent))
        .then_some((surface_guard, surface_consequent))
    }

    /// Raise one order or equality comparison from the current state's
    /// names, accepted only when the Surface form lowers back to `kernel`. Solve
    /// uses it for a selected bound that has no recorded Surface form of its
    /// own: a leaf conjunct of a written fact, whose recorded Surface form is the
    /// whole conjunction, or a branch condition's negation.
    pub(super) fn raised_comparison_surface(
        &self,
        kernel: &Proposition,
    ) -> Option<SyntaxProposition> {
        let surface = self.with_guarded_term_raiser(|raiser| raiser.comparison(kernel))?;
        self.surface_lowers_to(&surface, kernel).then_some(surface)
    }

    fn surface_lowers_to(&self, surface: &SyntaxProposition, kernel: &Proposition) -> bool {
        self.lower_surface_proposition(surface, "guarded solve premise")
            .is_ok_and(|lowered| {
                lowered == *kernel
                    || condition_polarity_equivalent(&lowered, kernel)
                    || super::smart_closures::propositions_match_after_canonical_loads(
                        &lowered, kernel,
                    )
            })
    }

    fn with_guarded_term_raiser<R>(
        &self,
        raise: impl FnOnce(&GuardedTermRaiser) -> Option<R>,
    ) -> Option<R> {
        let view = self
            .outcome_fixed_state_view()
            .or_else(|| self.execution_fixed_state_view())?;
        let mut accesses = Vec::new();
        if let Some(surface_goal) = self.surface_goal() {
            collect_goal_field_accesses(surface_goal, &mut accesses);
        }
        let bound = self
            .proposition_obligation()
            .map(|goal| {
                goal.surface_bindings
                    .iter()
                    .filter_map(|(name, binding)| match binding {
                        SyntaxTerm::ProgramExpression(ProgramExpression::Value(value))
                            if let Some((format, word)) = value.value().written_machine()
                                && format.format().bits() <= 64
                                && let Some(variable) = word.written_input_view().variable() =>
                        {
                            Some((*variable, name.clone()))
                        }
                        _ => None,
                    })
                    .collect::<BTreeMap<_, _>>()
            })
            .unwrap_or_default();
        raise(&GuardedTermRaiser {
            view: &view,
            accesses: &accesses,
            retained_states: view.fixed_state.recorded_states.recent(MAX_RAISING_STATES),
            bound,
        })
    }
}

type BinaryExpression = fn(Box<SyntaxTerm>, Box<SyntaxTerm>) -> SyntaxTerm;

/// The operands and the written operator of a no-overflow condition.
fn overflow_operands(
    condition: BooleanOperandView<'_>,
) -> Option<([MachineOperandView<'_>; 2], BinaryExpression)> {
    let (MachineIntegerType::Int32 | MachineIntegerType::Int64, operation, operands) =
        condition.overflow()?
    else {
        return None;
    };
    let construct: BinaryExpression = match operation {
        OverflowOperation::Add => SyntaxTerm::Add,
        OverflowOperation::Subtract => SyntaxTerm::Subtract,
        OverflowOperation::Multiply => SyntaxTerm::Multiply,
        _ => return None,
    };
    Some((operands, construct))
}

/// The recorded states consulted for an earlier model-field value.
const MAX_RAISING_STATES: usize = 16;

/// The distinct model-field accesses written in a goal.
fn collect_goal_field_accesses(
    proposition: &SyntaxProposition,
    accesses: &mut Vec<ResourceFieldAccess>,
) {
    let mut pending_propositions = vec![proposition];
    let mut pending_expressions = Vec::new();
    while let Some(proposition) = pending_propositions.pop() {
        match proposition {
            SyntaxProposition::Comparison { left, right, .. } => {
                pending_expressions.push(left);
                pending_expressions.push(right);
            }
            SyntaxProposition::Defined { expression }
            | SyntaxProposition::IsA {
                pointer: expression,
                ..
            } => pending_expressions.push(expression),
            SyntaxProposition::And(left, right)
            | SyntaxProposition::Or(left, right)
            | SyntaxProposition::Implies(left, right) => {
                pending_propositions.push(left);
                pending_propositions.push(right);
            }
            SyntaxProposition::Not(inner) => pending_propositions.push(inner),
            _ => {}
        }
    }
    while let Some(expression) = pending_expressions.pop() {
        match expression {
            SyntaxTerm::ResourceField(access) => {
                if !accesses.contains(access) {
                    accesses.push(access.clone());
                }
            }
            SyntaxTerm::Add(left, right)
            | SyntaxTerm::Subtract(left, right)
            | SyntaxTerm::Multiply(left, right) => {
                pending_expressions.push(left);
                pending_expressions.push(right);
            }
            SyntaxTerm::IntegerContext(inner)
            | SyntaxTerm::Negate(inner)
            | SyntaxTerm::Old(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => pending_expressions.push(inner),
            // An exact observation names the field it observes.
            SyntaxTerm::Call { name, arguments } if name == "to_integer" => {
                pending_expressions.extend(arguments);
            }
            _ => {}
        }
    }
}

struct GuardedTermRaiser<'v, 'p> {
    view: &'v FixedStateOperationView<'p>,
    accesses: &'v [ResourceFieldAccess],
    retained_states: Vec<(&'p ProgramPointSelector, &'p ExecutionState)>,
    /// Binders an enclosing `intro` named, by their kernel variables.
    bound: BTreeMap<Variable, SurfaceBinder>,
}

impl GuardedTermRaiser<'_, '_> {
    fn guard(&self, guard: &Proposition) -> Option<SyntaxProposition> {
        // Complete ordinary range guards name the same operation as the
        // former private overflow query. Keep model-field state names on
        // its operands; the caller checks the full domain's round trip.
        let query = crate::kernel::machine_integer::definedness::interval_query_form(guard);
        let guard = query.as_ref().unwrap_or(guard);
        match guard {
            Proposition::And(left, right) => Some(SyntaxProposition::And(
                Box::new(self.guard(left)?),
                Box::new(self.guard(right)?),
            )),
            Proposition::ConditionIs(condition, false)
                if let Some(([left, right], construct)) =
                    overflow_operands(condition.producer_view()) =>
            {
                Some(SyntaxProposition::Defined {
                    expression: construct(
                        Box::new(self.operand(left)?),
                        Box::new(self.operand(right)?),
                    ),
                })
            }
            _ => self.comparison(guard),
        }
    }

    /// An int32 or int64 comparison, in either polarity.
    fn comparison(&self, proposition: &Proposition) -> Option<SyntaxProposition> {
        let Proposition::ConditionIs(condition, value) = proposition else {
            return None;
        };
        // The ordinary synthesis raises a comparison over current names and
        // the enclosing binders whole; the pieces below cover what it cannot
        // name (an earlier model field, a local out of scope).
        if !self.bound.is_empty()
            && let Some(whole) = synthesize_surface_proposition_with_bound_variable_names(
                proposition,
                self.view.parameter_binding,
                self.view.fixed_state.state,
                &self.bound,
            )
        {
            return Some(whole);
        }
        let view = crate::kernel::machine_integer::comparison::structural_machine_comparison_view(
            condition.producer_view(),
        )?;
        if !matches!(
            view.format,
            MachineIntegerType::Int32 | MachineIntegerType::Int64
        ) && !(matches!(
            view.format,
            MachineIntegerType::UInt32 | MachineIntegerType::UInt64
        ) && view.relation == CompareRelation::Equal)
        {
            return None;
        }
        let operator = match view.relation {
            CompareRelation::Equal => ComparisonOperator::Equal,
            CompareRelation::LessThan => ComparisonOperator::LessThan,
            CompareRelation::LessEqual => ComparisonOperator::LessEqual,
            CompareRelation::GreaterThan => ComparisonOperator::GreaterThan,
            CompareRelation::GreaterEqual => ComparisonOperator::GreaterEqual,
        };
        let operator = if *value != view.negated {
            operator
        } else {
            match operator {
                ComparisonOperator::Equal => ComparisonOperator::NotEqual,
                ComparisonOperator::LessThan => ComparisonOperator::GreaterEqual,
                ComparisonOperator::LessEqual => ComparisonOperator::GreaterThan,
                ComparisonOperator::GreaterThan => ComparisonOperator::LessEqual,
                ComparisonOperator::GreaterEqual => ComparisonOperator::LessThan,
                ComparisonOperator::NotEqual | ComparisonOperator::In => return None,
            }
        };
        Some(SyntaxProposition::Comparison {
            left: self.operand(view.operands[0].operand_view())?,
            operator,
            right: self.operand(view.operands[1].operand_view())?,
        })
    }

    fn operand(&self, value: crate::kernel::MachineOperandView<'_>) -> Option<SyntaxTerm> {
        use crate::kernel::MachineOperandView as V;
        if let Some(variable) = value.variable()
            && let Some(name) = self.bound.get(variable)
        {
            return Some(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                name.clone().into(),
            )));
        }
        if let Some(field) = self.field_surface(value) {
            return Some(field);
        }
        if let Some((MachineIntegerType::Int32 | MachineIntegerType::Int64, op, [a, b])) =
            value.binary()
        {
            let construct: Option<BinaryExpression> = match op {
                MachineBinaryOp::Add => Some(SyntaxTerm::Add),
                MachineBinaryOp::Subtract => Some(SyntaxTerm::Subtract),
                MachineBinaryOp::Multiply => Some(SyntaxTerm::Multiply),
                _ => None,
            };
            if let Some(construct) = construct
                && let (Some(a), Some(b)) = (self.operand(a), self.operand(b))
            {
                return Some(construct(Box::new(a), Box::new(b)));
            }
        }
        let raise_at = |state: &ExecutionState| match value {
            V::Old(word) => {
                synthesize_surface_machine_expression(word, self.view.parameter_binding, state)
            }
            V::Shared(root) => super::surface_synthesis::raise_kernel_term(
                root,
                self.view.parameter_binding,
                state,
                &self.bound,
            ),
        };
        raise_at(self.view.fixed_state.state).or_else(|| {
            self.preferred_states().find_map(|(selector, state)| {
                Some(SyntaxTerm::At {
                    selector: (*selector).clone(),
                    expression: Box::new(raise_at(state)?),
                })
            })
        })
    }

    fn field_matches(
        state: &ExecutionState,
        access: &ResourceFieldAccess,
        operand: crate::kernel::MachineOperandView<'_>,
    ) -> bool {
        let Some((instance, index)) = state.projected_resource_field(
            access.identity,
            &access.children,
            access.field_index,
            access.projected_name().as_deref(),
        ) else {
            return false;
        };
        let fields = instance.fields();
        if let Some(value) = fields.retained_program(index) {
            let Some((format, held)) = value.written_machine() else {
                return false;
            };
            if format.format().bits() > 64 {
                return false;
            }
            // An execution field holding a call exposes its selected argument
            // carriers. A call nested in a predicate has structural spelling.
            if let Some(root) = value.shared()
                && matches!(root.node(), crate::kernel::KernelTermNode::Call { .. })
            {
                return root.machine_conversion_leaf().is_some_and(|word| {
                    operand.same_predicate_operand(crate::kernel::MachineOperandView::Old(word))
                });
            }
            return operand.same_predicate_operand(held);
        }
        let Some(crate::kernel::ResourceFieldValue::Program(value)) = fields.get(index) else {
            return false;
        };
        value
            .written_integer_operand()
            .is_some_and(|(format, held)| {
                format.format().bits() <= 64 && operand.same_predicate_operand(held)
            })
    }

    /// A model field the goal names, read at the current state, at function
    /// entry, or at the newest recorded state that holds this value.
    fn field_surface(&self, term: crate::kernel::MachineOperandView<'_>) -> Option<SyntaxTerm> {
        let named =
            |access: &ResourceFieldAccess| Box::new(SyntaxTerm::ResourceField(access.clone()));
        for access in self.accesses {
            if Self::field_matches(self.view.fixed_state.state, access, term) {
                return Some(*named(access));
            }
        }
        for access in self.accesses {
            if Self::field_matches(self.view.fixed_state.pre_state, access, term) {
                return Some(SyntaxTerm::Old(named(access)));
            }
        }
        for (selector, state) in self.preferred_states() {
            for access in self.accesses {
                if Self::field_matches(state, access, term) {
                    return Some(SyntaxTerm::At {
                        selector: (*selector).clone(),
                        expression: named(access),
                    });
                }
            }
        }
        None
    }

    /// Named marks first: they are the author's own stable Surface form.
    fn preferred_states(&self) -> impl Iterator<Item = &(&ProgramPointSelector, &ExecutionState)> {
        self.retained_states
            .iter()
            .filter(|(selector, _)| matches!(selector, ProgramPointSelector::Mark(_)))
            .chain(
                self.retained_states
                    .iter()
                    .filter(|(selector, _)| !matches!(selector, ProgramPointSelector::Mark(_))),
            )
    }
}

mod search;
